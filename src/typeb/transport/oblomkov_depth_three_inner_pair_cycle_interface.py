"""Round 263: inner-pair aggregation and the depth-three cycle interface.

Write a depth-three nested image as R0S0Y0X1C1A1B.  Fixing the inner
numerical pair (a,b), rather than the full chain (j,a,b), aggregates the
outer mark j.  The source polynomial on this layer is x^b times the actual
depth-two polynomial with central component count a-1; round 261 proves the
latter replacement for every order.  It also has an explicit G-q-integer
closed form.  Consequently the fixed-inner-pair defect is exactly the sum of
x^(U(z)+b)(1-x^(-r_b(z))) over the corresponding depth-two external contexts.
This is a proved arbitrary-order interface, not a proof that the defect is
zero.  Finite zero-defect layers are regression evidence only.  No saved
target or solver manufactures a formula.
"""
from __future__ import annotations

import argparse
import collections
from functools import lru_cache
import hashlib
import json
from pathlib import Path
import sys

from .oblomkov_depth_one_component_triangle import (
    canonical_bytes,
    components,
    depth,
    dyck_components,
    dyck_words,
    layer_distributions,
    sparse,
    statistics,
    update_digest,
    words,
)
from .oblomkov_depth_two_rotation_cut_recursion import (
    VerificationError,
    ell_component_polynomial,
    require,
)
from .oblomkov_raney_cycle_transport_defect import (
    raney_decomposition,
    residual_components,
)
from .oblomkov_depth_two_full_mark_simplex_shear import (
    central_cycle,
    nested_cycle,
    nested_inverse,
    source_chain_polynomial,
)

ROOT = Path(__file__).resolve().parents[3]
DEFAULT_WITNESS = ROOT / "见证" / "运输" / "oblomkov-depth-three-inner-pair-cycle-interface.json"
ROUND = 263
SECTION = 269
CENSUS_ORDERS = tuple(range(1, 10))


def counter(rows=()) -> collections.Counter:
    answer = collections.Counter()
    for exponent, coefficient in rows:
        answer[exponent] += coefficient
    return collections.Counter({key: value for key, value in answer.items() if value})


def shifted(values: collections.Counter, amount: int) -> collections.Counter:
    require(type(amount) is int, amount)
    return counter((exponent + amount, coefficient)
                   for exponent, coefficient in values.items())


def combined(*terms: collections.Counter) -> collections.Counter:
    answer = collections.Counter()
    for term in terms:
        answer.update(term)
    return counter(answer.items())


def difference(left: collections.Counter, right: collections.Counter) -> collections.Counter:
    answer = counter(left.items())
    answer.subtract(right)
    return counter(answer.items())


def split_third_mark(P: str, b: int) -> tuple[str, str, str]:
    """P=X(1C0)Y with c(X)=b-1."""
    factors = dyck_components(P)
    require(type(b) is int and 1 <= b <= len(factors), (P, b))
    X = "".join(factors[:b - 1])
    C = factors[b - 1][1:-1]
    Y = "".join(factors[b:])
    return X, C, Y


@lru_cache(maxsize=None)
def depth_three_normal_form(word: str, j: int, a: int, b: int) -> dict:
    """Direct block form of Psi^(3)(D,(j,a,b)) and its exact local residual."""
    factors = dyck_components(word)
    require(type(j) is int and type(a) is int and type(b) is int and
            1 <= b < a < j <= len(factors), (word, j, a, b))
    X = "".join(factors[:b - 1])
    C = factors[b - 1][1:-1]
    Y = "".join(factors[b:a - 1])
    A = factors[a - 1][1:-1]
    S = "".join(factors[a:j - 1])
    B = factors[j - 1][1:-1]
    R = "".join(factors[j:])
    P = X + "1" + C + "0" + Y
    z2 = R + "0" + S + "0" + P + "1" + A + "1" + B
    z3 = R + "0" + S + "0" + Y + "0" + X + "1" + C + "1" + A + "1" + B
    require(z2 == nested_cycle(word, (j, a)), (word, j, a, b, z2))
    require(z3 == nested_cycle(word, (j, a, b)), (word, j, a, b, z3))
    require(z3 == central_cycle(z2, b), (word, j, a, b, z3))
    require(nested_inverse(z3) == (word, (j, a, b)), (word, j, a, b, z3))
    require(components(X) == b - 1 and components(Y) == a - b - 1 and
            components(P) == a - 1 and j == a + components(S) + 1,
            (word, j, a, b, X, Y, P, S))
    raney = raney_decomposition(z2)
    require(raney == (R, S, P, A, B), (word, j, a, b, raney))
    require(split_third_mark(P, b) == (X, C, Y), (word, j, a, b))
    local = residual_components(raney, b - 1)
    U2 = statistics(z2)["U"]
    U3 = statistics(z3)["U"]
    require(local["target"] == z3 and local["residual"] == U2 + b - U3,
            (word, j, a, b, local["residual"], U2, U3))
    return {
        "D": word, "chain": (j, a, b), "z2": z2, "z3": z3,
        "R": R, "S": S, "P": P, "X": X, "C": C, "Y": Y, "A": A, "B": B,
        "U_D": statistics(word)["U"], "U2": U2, "U3": U3,
        "source_x": statistics(word)["U"] + j + a + b,
        "depth_two_shift_x": U2 + b, "residual": local["residual"],
        "left_crossing": local["left_crossing"],
        "right_crossing": local["right_crossing"],
        "central_penalty": local["central_penalty"],
    }


def inner_pair_source_direct(m: int, a: int, b: int) -> collections.Counter:
    """sum_(D,j) x^(U(D)+j+a+b), with j>a and c(D)>=j."""
    require(type(m) is int and type(a) is int and type(b) is int and
            m >= 0 and 1 <= b < a, (m, a, b))
    answer = collections.Counter()
    for D in dyck_words(m):
        UD = statistics(D)["U"]
        for j in range(a + 1, components(D) + 1):
            answer[UD + j + a + b] += 1
    return counter(answer.items())


def inner_pair_source_closed_form(m: int, a: int, b: int) -> collections.Counter:
    """x^(binom(m,2)+2a+1+b) sum_(C>a) G_(m,C)(x^-1)[C-a]_x."""
    require(type(m) is int and type(a) is int and type(b) is int and
            m >= 0 and 1 <= b < a, (m, a, b))
    answer = collections.Counter()
    shift = m * (m - 1) // 2 + 2 * a + 1 + b
    for C in range(a + 1, m + 1):
        for defect, coefficient in ell_component_polynomial(m, C):
            for t in range(C - a):
                answer[shift - defect + t] += coefficient
    return counter(answer.items())


def residual_interface_polynomial(z2: str, b: int) -> collections.Counter:
    """x^(U(z2)+b)(1-x^(-r_b(z2))) for one external context."""
    require(depth(z2) == 2, z2)
    P = raney_decomposition(z2)[2]
    require(type(b) is int and 1 <= b <= components(P), (z2, b))
    z3 = central_cycle(z2, b)
    U2 = statistics(z2)["U"]
    U3 = statistics(z3)["U"]
    return counter(((U2 + b, 1), (U3, -1)))


@lru_cache(maxsize=None)
def order_replay(m: int) -> dict:
    require(type(m) is int and m in CENSUS_ORDERS, m)
    groups = collections.defaultdict(lambda: {
        "source": collections.Counter(), "shifted": collections.Counter(),
        "closed": collections.Counter(), "actual": collections.Counter(),
        "interface": collections.Counter(), "residuals": collections.Counter(),
        "records": 0,
    })
    images2, images3 = set(), set()
    normal_digest = hashlib.sha256()
    depth_two_records = 0
    for D in dyck_words(m):
        for j in range(2, components(D) + 1):
            for a in range(1, j):
                z2 = nested_cycle(D, (j, a))
                require(z2 not in images2 and depth(z2) == 2, (m, D, j, a, z2))
                images2.add(z2)
                depth_two_records += 1
                P = raney_decomposition(z2)[2]
                require(components(P) == a - 1, (m, D, j, a, P))
                for b in range(1, a):
                    row = depth_three_normal_form(D, j, a, b)
                    z3 = row["z3"]
                    require(z3 not in images3 and depth(z3) == 3,
                            (m, D, j, a, b, z3))
                    images3.add(z3)
                    group = groups[(a, b)]
                    group["source"][row["source_x"]] += 1
                    group["shifted"][row["depth_two_shift_x"]] += 1
                    group["actual"][row["U3"]] += 1
                    group["interface"].update(residual_interface_polynomial(z2, b))
                    group["residuals"][row["residual"]] += 1
                    group["records"] += 1
                    update_digest(normal_digest, {
                        "D": D, "chain": [j, a, b], "z2": z2, "z3": z3,
                        "R": row["R"], "S": row["S"], "X": row["X"],
                        "C": row["C"], "Y": row["Y"], "A": row["A"], "B": row["B"],
                        "source_x": row["source_x"],
                        "depth_two_shift_x": row["depth_two_shift_x"],
                        "actual_x": row["U3"], "residual": row["residual"],
                        "left_crossing": row["left_crossing"],
                        "right_crossing": row["right_crossing"],
                        "central_penalty": row["central_penalty"],
                    })
    require(images2 == {z for z in words(m) if depth(z) == 2},
            (m, "depth-two coverage"))
    require(images3 == {z for z in words(m) if depth(z) == 3},
            (m, "depth-three coverage"))
    rows = []
    global_source, global_actual, global_interface = (collections.Counter() for _ in range(3))
    finite_zero_cells = 0
    for (a, b) in sorted(groups):
        group = groups[(a, b)]
        for key in ("source", "shifted", "actual", "interface", "residuals"):
            group[key] = counter(group[key].items())
        group["closed"] = inner_pair_source_closed_form(m, a, b)
        require(group["source"] == inner_pair_source_direct(m, a, b),
                (m, a, b, "direct inner-pair source"))
        require(group["source"] == group["shifted"],
                (m, a, b, "depth-two actual shift replacement"))
        require(group["source"] == group["closed"],
                (m, a, b, "G-q-integer closed form"))
        defect = difference(group["source"], group["actual"])
        require(group["interface"] == defect,
                (m, a, b, "exact residual interface"))
        finite_zero_cells += int(not defect)
        # This zero-defect comparison is finite regression, not proof scope.
        require(not defect, (m, a, b, "finite inner-pair transport regression", sparse(defect)))
        rows.append({
            "a": a, "b": b, "records": group["records"],
            "source_direct_x": sparse(group["source"]),
            "depth_two_actual_shifted_x": sparse(group["shifted"]),
            "source_G_closed_x": sparse(group["closed"]),
            "actual_depth_three_x": sparse(group["actual"]),
            "source_minus_depth_two_shift_x": sparse(difference(group["source"], group["shifted"])),
            "source_minus_G_closed_x": sparse(difference(group["source"], group["closed"])),
            "source_minus_actual_x": sparse(defect),
            "residual_interface_x": sparse(group["interface"]),
            "residual_histogram": sparse(group["residuals"]),
            "finite_inner_pair_transport_closed": not defect,
        })
        global_source.update(group["source"])
        global_actual.update(group["actual"])
        global_interface.update(group["interface"])
    global_source = counter(global_source.items())
    global_actual = counter(global_actual.items())
    global_interface = counter(global_interface.items())
    gaussian_source = source_chain_polynomial(m, 3)
    layers = layer_distributions(m)
    Q3 = layers[3] if len(layers) > 3 else collections.Counter()
    require(global_source == gaussian_source, (m, "global Gaussian source sum"))
    require(global_actual == Q3, (m, "global actual depth-three sum"))
    require(global_interface == difference(global_source, Q3),
            (m, "global residual decomposition"))
    # Finite global regression only; the arbitrary-order assertion is the interface.
    require(global_source == Q3, (m, "finite global depth-three transport regression"))
    return {
        "m": m, "depth_two_records": depth_two_records,
        "depth_three_records": len(images3), "inner_pair_cells": len(rows),
        "finite_zero_inner_pair_cells": finite_zero_cells,
        "normal_form_and_residual_sha256": normal_digest.hexdigest(),
        "inner_pair_rows": rows,
        "T3_direct_x": sparse(global_source),
        "T3_Gaussian_x": sparse(gaussian_source), "Q3_x": sparse(Q3),
        "global_residual_interface_x": sparse(global_interface),
        "global_source_minus_actual_finite_x": sparse(difference(global_source, Q3)),
        "depth_two_coverage_verified": True, "depth_three_coverage_verified": True,
        "finite_zero_defects_are_not_arbitrary_order_proof": True,
    }


def cross_chain_cancellation() -> dict:
    """The smallest fixed-inner-pair cancellation, separated by outer j."""
    by_j = collections.defaultdict(lambda: [collections.Counter(), collections.Counter(), []])
    for D in dyck_words(4):
        for j in (3, 4):
            if components(D) < j:
                continue
            row = depth_three_normal_form(D, j, 2, 1)
            by_j[j][0][row["source_x"]] += 1
            by_j[j][1][row["U3"]] += 1
            by_j[j][2].append({
                "D": D, "j": j, "z2": row["z2"], "z3": row["z3"],
                "source_x": row["source_x"], "actual_x": row["U3"],
                "residual": row["residual"],
            })
    rows = []
    total_source, total_actual = collections.Counter(), collections.Counter()
    for j in sorted(by_j):
        source, actual, records = by_j[j]
        source, actual = counter(source.items()), counter(actual.items())
        defect = difference(source, actual)
        rows.append({"j": j, "source_x": sparse(source), "actual_x": sparse(actual),
                     "source_minus_actual_x": sparse(defect), "records": records})
        total_source.update(source)
        total_actual.update(actual)
    total_source, total_actual = counter(total_source.items()), counter(total_actual.items())
    require(rows[0]["source_minus_actual_x"] == [[12, 1], [13, -1]], rows[0])
    require(rows[1]["source_minus_actual_x"] == [[12, -1], [13, 1]], rows[1])
    require(total_source == total_actual == counter(((9, 1), (10, 1), (11, 1), (12, 1), (13, 1))),
            (sparse(total_source), sparse(total_actual)))
    partners = []
    for D, j in (("11001010", 3), ("10101010", 4)):
        row = depth_three_normal_form(D, j, 2, 1)
        partners.append({"D": D, "j": j, "z2": row["z2"], "z3": row["z3"],
                         "source_chain_x": row["source_x"],
                         "interface_source_x": row["depth_two_shift_x"],
                         "actual_x": row["U3"], "residual": row["residual"]})
    require([(row["interface_source_x"], row["actual_x"]) for row in partners] ==
            [(12, 13), (13, 12)], partners)
    return {
        "m": 4, "a": 2, "b": 1, "outer_j_rows": rows,
        "aggregate_source_x": sparse(total_source),
        "aggregate_actual_x": sparse(total_actual),
        "aggregate_source_minus_actual_x": sparse(difference(total_source, total_actual)),
        "cross_chain_partners": partners,
        "fixed_inner_pair_zero_defect_proved_by_this_example": False,
        "global_depth_three_transport_proved_by_this_example": False,
    }


def build_analysis() -> dict:
    orders = [order_replay(m) for m in CENSUS_ORDERS]
    cancellation = cross_chain_cancellation()
    totals = {
        key: sum(order[key] for order in orders)
        for key in ("depth_two_records", "depth_three_records", "inner_pair_cells",
                    "finite_zero_inner_pair_cells")
    }
    require(totals == {
        "depth_two_records": 18277, "depth_three_records": 13378,
        "inner_pair_cells": 84, "finite_zero_inner_pair_cells": 84,
    }, totals)
    return {
        "round": ROUND, "documentation_section": SECTION,
        "construction": "fixed-inner-pair aggregation, explicit depth-three Raney blocks, and the depth-two external-cycle residual interface",
        "proof_scope": {
            "normal_form": "D=X(1C0)Y(1A0)S(1B0)R maps to R0S0Y0X1C1A1B, with j=a+c(S)+1",
            "inner_pair_source": "T3_(m,a,b)=x^b sum_(j>a)V_(m,j,a) for every order by round 261",
            "source_closed_form": "T3_(m,a,b)=x^(binom(m,2)+2a+1+b)sum_(C>a)G_(m,C)(x^-1)[C-a]_x",
            "actual_interface": "V3_(m,a,b)=sum_(c(P)=a-1)x^(U(z)+b-r_b(z))",
            "defect_interface": "T3_(m,a,b)-V3_(m,a,b)=sum_(c(P)=a-1)x^(U(z)+b)(1-x^(-r_b(z)))",
            "global_defect": "sum over a,b of the displayed inner-pair interfaces is exactly T_(m,3)-Q_(m,3)",
            "not_proved": "vanishing of any fixed-inner-pair interface for arbitrary m, and hence T_(m,3)=Q_(m,3), remains unproved",
        },
        "order_replay": {"orders": list(CENSUS_ORDERS), "rows": orders, "totals": totals},
        "cross_chain_cancellation": cancellation,
        "summary": {
            **totals,
            "residual_formula_checks": totals["depth_three_records"],
            "normal_form_checks": totals["depth_three_records"],
            "G_closed_form_checks": totals["inner_pair_cells"],
            "depth_three_normal_form_all_orders_proved": True,
            "inner_pair_source_aggregation_all_orders_proved": True,
            "inner_pair_source_G_closed_form_all_orders_proved": True,
            "depth_two_actual_shift_replacement_all_orders_proved": True,
            "inner_pair_residual_interface_all_orders_proved": True,
            "global_residual_decomposition_all_orders_proved": True,
            "fixed_inner_pair_transport_all_orders_proved": False,
            "depth_three_source_transport_all_orders_proved": False,
            "candidate234A_depth_two_proved": False,
            "candidate234B_depth_two_proved": False,
            "candidate234_general_depth_proved": False,
            "arbitrary_k_kernel_formula_proved": False,
            "target_four_branch_recursion_proved": False,
            "general_marginal_proved": False,
            "natural_area_partner_found": False,
            "original_problem_solved": False,
            "finite_inner_pair_zero_defects_are_not_proof": True,
            "third_party_pdf_or_full_text_saved": False,
            "package_created": False, "branch01_touched": False,
            "main_merged": False, "uploaded": False, "next_round_started": False,
        },
    }


def verify_witness(path: Path = DEFAULT_WITNESS) -> dict:
    raw = path.read_bytes()
    saved = json.loads(raw)
    require(raw == canonical_bytes(saved), (str(path), "noncanonical JSON"))
    require(saved == build_analysis(), (str(path), "fresh construction mismatch"))
    return {"verified": True, "round": ROUND, "documentation_section": SECTION,
            "bytes": len(raw), "sha256": hashlib.sha256(raw).hexdigest()}


def write_new(analysis: dict, path: Path = DEFAULT_WITNESS) -> dict:
    require(not path.exists(), (str(path), "refuse to overwrite an existing witness"))
    raw = canonical_bytes(analysis)
    require(json.loads(raw) == analysis, "JSON round trip")
    path.write_bytes(raw)
    require(path.read_bytes() == raw, (str(path), "write mismatch"))
    return {"written": True, "path": str(path), "bytes": len(raw),
            "sha256": hashlib.sha256(raw).hexdigest()}


def main() -> None:
    parser = argparse.ArgumentParser()
    parser.add_argument("--verify", action="store_true")
    parser.add_argument("--write-new", action="store_true")
    args = parser.parse_args()
    require(not (args.verify and args.write_new), "choose at most one action")
    if args.verify:
        result = verify_witness()
        print(json.dumps(result, ensure_ascii=False, sort_keys=True))
        return
    analysis = build_analysis()
    if args.write_new:
        result = write_new(analysis)
        print(json.dumps(result, ensure_ascii=False, sort_keys=True))
        return
    sys.stdout.buffer.write(canonical_bytes(analysis))


if __name__ == "__main__":
    main()
