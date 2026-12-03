#!/usr/bin/env python3
"""Round 109: exact residual-flow compensation and arbitrary-order freedom.

Under C002, symmetry, and a full-target lift, the area-four boundary coefficient
only imposes p4(n-3)=X_(n-1)+Y_n.  It does not impose Y_n=0.  Two explicit
formal polynomial flows satisfy the target counts, complete corner, residual
support, parity, and full-target lift for every order.  They differ at order
three, have Y_4=0 versus Y_4=1, and coincide from order four onward.  Thus the
pure residual flow is an additional saturation rule, not a consequence of the
lift.  The construction also proves that this pure rule is formally consistent.

A separate post-hoc saved-target audit motivates a stronger one-new-target rule.
It predicts the second-lowest area-four residual coefficient 17 at order ten and
the lowest coefficient 18 at order eleven.  The default build reads no saved
target and uses no solver.  No path-level statistic or natural partner is made.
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
DEFAULT_WITNESS = ROOT / "见证" / "行运动" / "面积四残余流自由度.json"
TARGET_DATA = ROOT / "data" / "polynomials.json"


class VerificationError(ValueError):
    """A compensation, formal-flow, capacity, prediction, or audit check failed."""


def require(condition: bool, message: object) -> None:
    if not condition:
        raise VerificationError(message)


def validate_order(n: int) -> None:
    require(type(n) is int and n >= 1, n)


@lru_cache(maxsize=None)
def p3(size: int) -> int:
    require(type(size) is int, size)
    if size < 0:
        return 0
    value = 0
    for threes in range(size // 3 + 1):
        value += (size - 3 * threes) // 2 + 1
    if size <= 30:
        direct = [0] * (size + 1)
        direct[0] = 1
        for part in (1, 2, 3):
            for total in range(part, size + 1):
                direct[total] += direct[total - part]
        require(value == direct[size], (size, value, direct[size]))
    return value


@lru_cache(maxsize=None)
def p4(size: int) -> int:
    require(type(size) is int, size)
    if size < 0:
        return 0
    value = sum(p3(size - 4 * fours) for fours in range(size // 4 + 1))
    if size <= 30:
        direct = [0] * (size + 1)
        direct[0] = 1
        for part in (1, 2, 3, 4):
            for total in range(part, size + 1):
                direct[total] += direct[total - part]
        require(value == direct[size], (size, value, direct[size]))
    return value


@lru_cache(maxsize=None)
def F4(bound: int) -> int:
    require(type(bound) is int, bound)
    return sum(p4(size) for size in range(bound + 1)) if bound >= 0 else 0


def target_count(n: int) -> int:
    validate_order(n)
    return 0 if n == 1 else 1 + (n - 1) * (n - 2) + math.comb(n, 4)


def nonrecursive_capacity(n: int) -> int:
    validate_order(n)
    require(n >= 2, n)
    return 1 if n == 2 else 2 * n - 4 + math.comb(n - 1, 3)


def residual_count(n: int) -> int:
    validate_order(n)
    return target_count(n) - F4(n - 3)


def boundary_surplus(n: int) -> int:
    validate_order(n)
    require(n >= 3, n)
    return nonrecursive_capacity(n) - p4(n - 3)


def minimal_exponent(n: int) -> int:
    validate_order(n)
    return n * n - 2 * n


def boundary_exponent(n: int) -> int:
    validate_order(n)
    require(n >= 3, n)
    return minimal_exponent(n) + 2


def bottom_exponent(n: int) -> int:
    """Least nonnegative exponent with the required area-four parity."""
    validate_order(n)
    return minimal_exponent(n) % 2


def clean(poly: Counter[int]) -> Counter[int]:
    return Counter({exponent: value for exponent, value in poly.items() if value})


def shift(poly: Counter[int], amount: int) -> Counter[int]:
    return Counter({exponent + amount: value for exponent, value in poly.items()})


def corner(n: int) -> Counter[int]:
    validate_order(n)
    require(n >= 2, n)
    return Counter({n * n - 4 - 2 * size: p4(size)
                    for size in range(n - 2)})


def capacity_headroom(n: int) -> int:
    """A_n-p4(n-2), used for nonnegative bottom cohorts."""
    validate_order(n)
    require(n >= 3, n)
    return nonrecursive_capacity(n) - p4(n - 2)


def capacity_headroom_certificate(n: int) -> dict:
    validate_order(n)
    require(n >= 3, n)
    A = nonrecursive_capacity(n)
    upper = math.comb(n + 7, 3)
    require(24 * p4(n - 2) <= upper, (n, "strictification upper bound"))
    polynomial = 23 * n ** 3 - 162 * n ** 2 + 445 * n - 930
    if n <= 14:
        require(capacity_headroom(n) >= 0, (n, "finite capacity base"))
        method = "direct orders 3 through 14"
    else:
        require(polynomial == 144 * A - 6 * upper >= 0,
                (n, polynomial, "capacity polynomial"))
        if n == 15:
            require(polynomial == 46920, polynomial)
        method = "positive shifted polynomial for n>=15; direct bases 3 through 14"
    require(capacity_headroom(n) >= 0, (n, "capacity headroom"))
    return {
        "n": n, "nonrecursive_capacity_A": A, "p4_n_minus_2": p4(n - 2),
        "headroom_A_minus_p4": capacity_headroom(n),
        "strictification_inequality": "24*p4(n-2)<=binomial(n+7,3)",
        "polynomial_144A_minus_6_binomial": polynomial,
        "shifted_polynomial_at_n_equals_m_plus_15":
            "23*m^3+873*m^2+11110*m+46920>=0",
        "proof_method": method,
    }


def p3_quadratic_lower_bound(size: int) -> int:
    """Numerator in p3(size)>=size^2/12, returned without division."""
    require(type(size) is int and size >= 0, size)
    require(12 * p3(size) >= size * size, (size, p3(size)))
    return size * size


def _state(n: int, P: Counter[int], H: Counter[int], E: Counter[int],
           U: Counter[int], T: Counter[int], *, y: int, W: int, z: int,
           K: int) -> dict:
    m = minimal_exponent(n)
    state = {"P": P, "H": H, "E": E, "U": U, "T": T,
             "X": E[m], "Y": y, "W": W, "Z": z, "K": K,
             "bottom": bottom_exponent(n)}
    return state


def flow_history(max_n: int = 139, *, redirected: bool = False) -> dict[int, dict]:
    """Build a formal full-target lift; only order three is redirected."""
    validate_order(max_n)
    require(2 <= max_n <= 139, max_n)
    E2 = Counter({0: 1})
    history: dict[int, dict] = {
        2: {"P": Counter(E2), "H": Counter(), "E": E2, "U": Counter(),
            "T": Counter(), "X": 1, "Y": None, "W": None, "Z": None,
            "K": None, "bottom": 0}
    }
    for n in range(3, max_n + 1):
        previous = history[n - 1]
        previous_m = minimal_exponent(n - 1)
        m = minimal_exponent(n)
        b = boundary_exponent(n)
        amount = 2 * n - 1
        x_previous = previous["E"][previous_m]
        y = p4(n - 3) - x_previous
        require(y >= 0, (n, redirected, y, "boundary compensation negativity"))
        T = shift(previous["E"], amount)
        T[b] -= x_previous
        T = clean(T)
        W = T[m]
        K = boundary_surplus(n) + x_previous
        z = 0 if redirected and n == 3 else p4(n - 2) - W
        require(z >= 0, (n, redirected, W, p4(n - 2), "new minimum negativity"))
        require(0 <= z <= K, (n, redirected, z, K, "bottom cohort negativity"))
        V = clean(Counter({m: z, bottom_exponent(n): K - z}))
        U = clean(Counter({b: y}) + V)
        E = clean(T + V)
        H = corner(n)
        P = clean(H + E)
        require(sum(H.values()) == F4(n - 3), (n, "corner total"))
        require(sum(E.values()) == residual_count(n), (n, "residual total"))
        require(sum(U.values()) == nonrecursive_capacity(n), (n, "nonrecursive total"))
        require(sum(P.values()) == target_count(n), (n, "target total"))
        require(P == clean(shift(previous["P"], amount) + U),
                (n, redirected, "full-target lift"))
        require(E == clean(shift(previous["E"], amount) + U -
                           Counter({b: p4(n - 3)})), (n, "residual lift"))
        require(p4(n - 3) == x_previous + y, (n, "boundary compensation"))
        require(E[m] == W + z, (n, "minimum decomposition"))
        require(all(exponent >= 0 and exponent <= m and (exponent - m) % 2 == 0
                    for exponent in E), (n, "residual support or parity"))
        require(all(exponent == b or (0 <= exponent <= m and (exponent - m) % 2 == 0)
                    for exponent in U), (n, "nonrecursive support"))
        if not redirected:
            require(y == 0 and E[m] == p4(n - 2), (n, "pure saturation"))
        if redirected and n >= 4:
            require(E[m] == p4(n - 2), (n, "redirected resaturation"))
        history[n] = _state(n, P, H, E, U, T, y=y, W=W, z=z, K=K)
    return history


def cohort_bound_certificate(n: int, history: dict[int, dict] | None = None) -> dict:
    """Bound the second-lowest coefficient by at most two old bottom cohorts."""
    validate_order(n)
    require(n >= 5, n)
    K = math.isqrt(2 * n + 3)
    A = nonrecursive_capacity(K)
    W = (history or flow_history(n))[n]["W"]
    six_A_minus_cube = 6 * A - K ** 3
    require(six_A_minus_cube == -6 * K ** 2 + 23 * K - 30 <= 0,
            (n, K, six_A_minus_cube, "cubic capacity bound"))
    require(W <= 2 * A <= K ** 3 // 3 + (1 if K ** 3 % 3 else 0),
            (n, W, A, K, "finite cohort bound"))
    require(W <= p4(n - 2), (n, W, p4(n - 2), "finite pure-flow positivity"))
    return {
        "n": n, "W_n": W, "p4_n_minus_2": p4(n - 2),
        "K_floor_sqrt_2n_plus_3": K, "A_K": A,
        "six_A_K_minus_K_cubed": six_A_minus_cube,
        "cohort_birth_equation": "k^2=2n+2+epsilon_k, epsilon_k in {0,1}",
        "at_most_two_birth_orders": True,
        "W_bound": "W_n<=2*A(K)<=K^3/3",
        "direct_finite_nonnegative_Z": p4(n - 2) - W,
        "proof_scope": "direct replay for 5<=n<=139; analytic polynomial for n>=140",
    }


def analytic_tail_certificate(n: int = 140) -> dict:
    """Integer polynomial proof of W_n<=p4(n-2) for every n>=140."""
    validate_order(n)
    require(n >= 140, n)
    K = math.isqrt(2 * n + 3)
    polynomial = (n - 2) ** 4 - 16 * (2 * n + 3) ** 3
    expanded = n ** 4 - 136 * n ** 3 - 552 * n ** 2 - 896 * n - 416
    require(polynomial == expanded > 0, (n, polynomial, expanded))
    m = n - 140
    shifted = (m ** 4 + 424 * m ** 3 + 59928 * m ** 2
               + 2823744 * m + 30944)
    require(polynomial == shifted, (n, polynomial, shifted))
    require(16 * K ** 6 <= 16 * (2 * n + 3) ** 3 <= (n - 2) ** 4,
            (n, K, "squared integer inequality"))
    require(4 * K ** 3 <= (n - 2) ** 2 <= 12 * p3(n - 2) <= 12 * p4(n - 2),
            (n, K, "analytic W bound"))
    return {
        "n": n, "K": K,
        "cohort_bound": "W_n<=2*A(K)<=K^3/3",
        "p3_lower_bound": "12*p3(n-2)>=(n-2)^2<=12*p4(n-2)",
        "polynomial": "n^4-136*n^3-552*n^2-896*n-416>0",
        "shifted_polynomial_n_equals_m_plus_140":
            "m^4+424*m^3+59928*m^2+2823744*m+30944>0",
        "integer_implication": "16*K^6<=16*(2n+3)^3<=(n-2)^4 => 4*K^3<=(n-2)^2",
        "therefore": "W_n<=p4(n-2), so Z_n=p4(n-2)-W_n>=0",
        "arbitrary_order_tail": n >= 140,
    }


def poly_records(poly: Counter[int]) -> list[list[int]]:
    return [[exponent, poly[exponent]] for exponent in sorted(poly, reverse=True)]


def flow_certificate(n: int, history: dict[int, dict], *, redirected: bool) -> dict:
    state = history[n]
    m = minimal_exponent(n)
    result = {
        "n": n, "model": "redirected" if redirected else "pure",
        "minimal_residual_exponent": m,
        "boundary_exponent": boundary_exponent(n) if n >= 3 else None,
        "target_count": sum(state["P"].values()),
        "corner_count": sum(state["H"].values()),
        "residual_count": sum(state["E"].values()),
        "nonrecursive_target_count": sum(state["U"].values()),
        "X_n": state["X"], "Y_n": state["Y"],
        "W_n_inherited_second_minimum": state["W"],
        "Z_n_new_nonrecursive_at_minimum": state["Z"],
        "K_n_residual_part_of_U": state["K"],
        "bottom_exponent": state["bottom"],
        "H_coefficients": poly_records(state["H"]),
        "E_coefficients": poly_records(state["E"]),
        "U_coefficients": poly_records(state["U"]),
        "P_coefficients": poly_records(state["P"]),
        "full_target_lift_checked": True,
        "corner_and_residual_support_checked": True,
    }
    if n >= 3:
        result["coefficient_relations"] = {
            "boundary": "p4(n-3)=X_(n-1)+Y_n",
            "minimum": "X_n=W_n+Z_n",
            "next_boundary": "Y_(n+1)=p4(n-2)-X_n",
        }
    return result


def compensation_certificate(n: int, pure: dict[int, dict],
                             redirected: dict[int, dict]) -> dict:
    validate_order(n)
    require(n >= 3, n)
    p = pure[n]
    r = redirected[n]
    require(pure[n - 1]["X"] + p["Y"] == p4(n - 3), (n, "pure compensation"))
    require(redirected[n - 1]["X"] + r["Y"] == p4(n - 3), (n, "redirected compensation"))
    require(p["X"] == p["W"] + p["Z"], (n, "pure minimum"))
    require(r["X"] == r["W"] + r["Z"], (n, "redirected minimum"))
    return {
        "n": n, "pure_X_previous": pure[n - 1]["X"], "pure_Y": p["Y"],
        "redirected_X_previous": redirected[n - 1]["X"], "redirected_Y": r["Y"],
        "boundary_source_count": p4(n - 3),
        "pure_X": p["X"], "pure_W": p["W"], "pure_Z": p["Z"],
        "redirected_X": r["X"], "redirected_W": r["W"], "redirected_Z": r["Z"],
        "pure_saturation": p["X"] == p4(n - 2) and p["Y"] == 0,
        "nonrecursive_Y_forced_to_vanish_by_lift_alone": False,
        "path_level_statistic_constructed": False,
    }


def prediction_certificate() -> dict:
    """Stronger one-new-target prediction, separated from both formal models."""
    return {
        "pure_flow_saturation_rule": "X_n=p4(n-2), equivalently Y_(n+1)=0",
        "one_new_target_rule": "Z_n=1 for n>=3",
        "equivalent_second_minimum_rule": "[q^4*t^(m_n-2)]E_n=p4(n-1)-1",
        "post_hoc_saved_orders_supporting_one_new_rule": list(range(3, 10)),
        "first_unaudited_order_ten": {
            "n": 10, "minimal_exponent": minimal_exponent(10),
            "minimal_residual_multiplicity_old_prediction": p4(8),
            "second_minimal_exponent": minimal_exponent(10) - 2,
            "second_minimal_residual_multiplicity_new_prediction": p4(9) - 1,
            "inherited_W_10_from_saved_order_nine_second_minimum": 14,
            "new_nonrecursive_at_minimum_Z_10_prediction": 1,
            "Y_10_prediction": 0,
        },
        "next_order_eleven": {
            "n": 11, "minimal_exponent": minimal_exponent(11),
            "minimal_residual_multiplicity_new_prediction": p4(9),
        },
        "prediction_not_used_by_formal_freedom_construction": True,
        "prediction_is_not_an_arbitrary_order_theorem": True,
        "target_file_read_by_this_certificate": False,
    }


def build_analysis() -> dict:
    pure = flow_history(139)
    redirected = flow_history(139, redirected=True)
    for n in range(4, 140):
        require(pure[n]["P"] == redirected[n]["P"], (n, "post-order-three convergence"))
        require(pure[n]["E"] == redirected[n]["E"], (n, "post-order-three residual convergence"))
    detailed = []
    for n in range(2, 21):
        detailed.append({
            "pure": flow_certificate(n, pure, redirected=False),
            "redirected": flow_certificate(n, redirected, redirected=True),
        })
    compensation = [compensation_certificate(n, pure, redirected)
                    for n in range(3, 101)]
    cohort_bases = [cohort_bound_certificate(n, pure) for n in range(5, 140)]
    capacity_bases = [capacity_headroom_certificate(n) for n in range(3, 15)]
    result = {
        "schema": "typeb-area-four-residual-flow-freedom-round-109-v1",
        "definitions": {
            "m_n": "n^2-2*n", "b_n": "m_n+2",
            "X_n": "coefficient of E_n at m_n",
            "W_n": "coefficient of E_(n-1) at m_(n-1)-2, lifted to m_n",
            "Z_n": "current nonrecursive contribution at m_n",
            "Y_n": "current nonrecursive contribution at b_n",
            "full_target_lift": "P_n=t^(2n-1)P_(n-1)+U_n",
        },
        "arbitrary_order_theorems": {
            "boundary_compensation": "p4(n-3)=X_(n-1)+Y_n",
            "minimum_decomposition": "X_n=W_n+Z_n",
            "next_compensation": "Y_(n+1)=p4(n-2)-X_n",
            "pure_flow_equivalence": "Y_n=0 for all n iff X_n=p4(n-2) for all n",
            "lift_does_not_force_pure_flow": True,
            "pure_flow_formally_consistent_for_every_order": True,
            "two_formal_flows_coincide_from_order_four": True,
        },
        "formal_flow_details_orders_2_through_20": detailed,
        "compensation_orders_3_through_100": compensation,
        "cohort_bound_direct_orders_5_through_139": cohort_bases,
        "capacity_headroom_direct_orders_3_through_14": capacity_bases,
        "analytic_tail_order_140_representative": analytic_tail_certificate(140),
        "analytic_capacity_order_15_representative": capacity_headroom_certificate(15),
        "nonuniqueness_core": {
            "pure_order_three_E": poly_records(pure[3]["E"]),
            "redirected_order_three_E": poly_records(redirected[3]["E"]),
            "pure_order_three_X": pure[3]["X"],
            "redirected_order_three_X": redirected[3]["X"],
            "pure_order_four_Y": pure[4]["Y"],
            "redirected_order_four_Y": redirected[4]["Y"],
            "pure_order_four_U": poly_records(pure[4]["U"]),
            "redirected_order_four_U": poly_records(redirected[4]["U"]),
            "common_order_four_P": poly_records(pure[4]["P"]),
            "common_complete_target_polynomial_for_all_n_at_least_4": True,
            "checked_through_order": 139,
            "later_orders_follow_identical_recurrence": True,
            "formal_polynomial_models_not_path_level_realizations": True,
        },
        "predictions": prediction_certificate(),
        "summary": {
            "formal_models": 2,
            "detailed_orders": 19,
            "compensation_orders": len(compensation),
            "direct_cohort_bound_orders": len(cohort_bases),
            "pure_Y_orders_3_through_139_all_zero": all(pure[n]["Y"] == 0 for n in range(3, 140)),
            "redirected_Y_4": redirected[4]["Y"],
            "formal_models_identical_from_order": 4,
            "order_10_second_minimal_residual_prediction": p4(9) - 1,
            "order_11_minimal_residual_prediction": p4(9),
            "Y_n_vanishing_proved_by_full_target_lift": False,
            "pure_residual_flow_refuted": False,
            "natural_area_partner_constructed": False,
            "original_problem_solved": False,
        },
        "metadata": {
            "target_file_read": False,
            "saved_target_compared": False,
            "solver_used": False,
            "formal_flows_are_not_actual_target_statistics": True,
            "one_new_target_rule_is_separate_stronger_prediction": True,
            "C002_symmetry_and_full_target_lift_are_explicit_assumptions": True,
            "individual_path_residual_exponents_determined": False,
            "natural_area_partner_constructed": False,
            "original_problem_solved": False,
        },
    }
    encoded = json.dumps(result, ensure_ascii=False, sort_keys=True,
                         separators=(",", ":")).encode()
    result["content_sha256_before_this_field"] = hashlib.sha256(encoded).hexdigest()
    return result


def saved_target_audit() -> dict:
    """Explicit post-hoc audit; never called by build_analysis or --verify."""
    data = json.loads(TARGET_DATA.read_text(encoding="utf-8"))
    residuals: dict[int, Counter[int]] = {}
    rows = []
    for case in data["cases"]:
        n = case["n"]
        if not 2 <= n <= 9:
            continue
        coefficients = {(q, t): value for q, t, value in case["terms"]}
        area = Counter({t: value for (q, t), value in coefficients.items() if q == 4})
        H = corner(n)
        require(sum(area.values()) == target_count(n), (n, "saved target total"))
        require(all(area[exponent] >= value for exponent, value in H.items()),
                (n, "saved corner containment"))
        E = clean(area - H)
        require(sum(E.values()) == residual_count(n), (n, "saved residual total"))
        require(all(0 <= exponent <= minimal_exponent(n) and
                    (exponent - minimal_exponent(n)) % 2 == 0 for exponent in E),
                (n, "saved residual support"))
        residuals[n] = E
        m = minimal_exponent(n)
        X = E[m]
        second = E[m - 2]
        require(X == p4(n - 2), (n, X, p4(n - 2), "pure flow audit"))
        row = {
            "n": n, "minimal_exponent": m, "X_n": X,
            "second_minimal_exponent": m - 2,
            "second_minimal_coefficient": second,
            "residual_count": sum(E.values()),
        }
        if n >= 3:
            W = residuals[n - 1][minimal_exponent(n - 1) - 2]
            Z = X - W
            require(Z == 1, (n, X, W, Z, "one-new-target audit"))
            require(second == p4(n - 1) - 1,
                    (n, second, p4(n - 1) - 1, "second-minimum audit"))
            row.update({"W_n": W, "Z_n": Z,
                        "second_minimum_prediction_p4_n_minus_1_minus_1": p4(n - 1) - 1,
                        "one_new_target_rule_matches": True})
        rows.append(row)
    require(len(rows) == 8, len(rows))
    require(residuals[9][minimal_exponent(9) - 2] == 14, "order-nine second minimum")
    return {
        "orders_audited": list(range(2, 10)),
        "records": rows,
        "one_new_target_orders": list(range(3, 10)),
        "first_unaudited_order_ten": {
            "minimal_exponent": 80, "X_10_prediction": 15,
            "W_10_observed_from_order_nine": 14, "Z_10_prediction": 1,
            "second_minimal_exponent": 78,
            "second_minimal_coefficient_prediction": 17,
        },
        "order_eleven_minimal_prediction": {"exponent": 99, "X_11": 18},
        "target_file_read": True,
        "audit_not_used_by_default_main_construction": True,
        "finite_audit_does_not_prove_one_new_target_rule": True,
        "formal_models_do_not_encode_this_stronger_rule": True,
    }


def verify_witness(path: str | Path = DEFAULT_WITNESS) -> dict:
    witness_path = Path(path)
    observed = json.loads(witness_path.read_text(encoding="utf-8"))
    expected = build_analysis()
    require(observed == expected, (str(witness_path), "witness differs from deterministic rebuild"))
    return {"status": "ok", "path": str(witness_path), **observed["summary"]}


def _write_output(path: Path, result: dict, *, force: bool) -> None:
    require(path.parent.is_dir(), (str(path.parent), "missing output directory"))
    if path.exists() and not force:
        raise VerificationError((str(path), "refusing to overwrite existing output"))
    path.write_text(json.dumps(result, ensure_ascii=False, separators=(",", ":")),
                    encoding="utf-8")


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--output", type=Path)
    parser.add_argument("--verify", action="store_true")
    parser.add_argument("--force", action="store_true")
    parser.add_argument("--target-audit", action="store_true")
    args = parser.parse_args()
    require(__debug__, "optimized Python mode is refused; use ordinary python3")
    if args.target_audit:
        require(args.output is None and not args.verify and not args.force, args)
        print(json.dumps(saved_target_audit(), ensure_ascii=False, indent=2))
        return
    if args.verify:
        require(args.output is None and not args.force, args)
        print(json.dumps(verify_witness(), ensure_ascii=False, indent=2))
        return
    result = build_analysis()
    if args.output is not None:
        _write_output(args.output, result, force=args.force)
    print(json.dumps(result["summary"], ensure_ascii=False, indent=2))


if __name__ == "__main__":
    main()
