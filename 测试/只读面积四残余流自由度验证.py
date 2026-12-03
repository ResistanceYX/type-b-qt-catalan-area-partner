#!/usr/bin/env python3
"""Read-only, standard-library reconstruction of the round-109 witness."""

import hashlib
import json
import math
from collections import Counter
from functools import lru_cache
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
WITNESS = ROOT / "见证" / "行运动" / "面积四残余流自由度.json"


def require(ok, detail):
    if not ok:
        raise ValueError(detail)


def order(n):
    require(type(n) is int and n >= 1, n)


@lru_cache(None)
def p3(r):
    require(type(r) is int, r)
    if r < 0:
        return 0
    ans = sum((r - 3 * a) // 2 + 1 for a in range(r // 3 + 1))
    if r <= 30:
        dp = [0] * (r + 1)
        dp[0] = 1
        for part in (1, 2, 3):
            for s in range(part, r + 1):
                dp[s] += dp[s - part]
        require(ans == dp[r], (r, ans, dp[r]))
    return ans


@lru_cache(None)
def p4(r):
    require(type(r) is int, r)
    if r < 0:
        return 0
    ans = sum(p3(r - 4 * a) for a in range(r // 4 + 1))
    if r <= 30:
        dp = [0] * (r + 1)
        dp[0] = 1
        for part in (1, 2, 3, 4):
            for s in range(part, r + 1):
                dp[s] += dp[s - part]
        require(ans == dp[r], (r, ans, dp[r]))
    return ans


@lru_cache(None)
def F4(r):
    require(type(r) is int, r)
    return sum(p4(s) for s in range(r + 1)) if r >= 0 else 0


def targets(n):
    order(n)
    return 0 if n == 1 else 1 + (n - 1) * (n - 2) + math.comb(n, 4)


def capacity(n):
    order(n)
    require(n >= 2, n)
    return 1 if n == 2 else 2 * n - 4 + math.comb(n - 1, 3)


def residuals(n):
    order(n)
    return targets(n) - F4(n - 3)


def surplus(n):
    order(n)
    require(n >= 3, n)
    return capacity(n) - p4(n - 3)


def minimum(n):
    order(n)
    return n * n - 2 * n


def boundary(n):
    order(n)
    require(n >= 3, n)
    return minimum(n) + 2


def bottom(n):
    order(n)
    return minimum(n) % 2


def trim(poly):
    return Counter({e: v for e, v in poly.items() if v})


def translate(poly, amount):
    return Counter({e + amount: v for e, v in poly.items()})


def high_corner(n):
    order(n)
    require(n >= 2, n)
    return Counter({n * n - 4 - 2 * r: p4(r) for r in range(n - 2)})


def headroom(n):
    order(n)
    require(n >= 3, n)
    return capacity(n) - p4(n - 2)


def capacity_cert(n):
    order(n)
    require(n >= 3, n)
    A = capacity(n)
    upper = math.comb(n + 7, 3)
    require(24 * p4(n - 2) <= upper, (n, "strictification"))
    polynomial = 23 * n ** 3 - 162 * n ** 2 + 445 * n - 930
    if n <= 14:
        require(headroom(n) >= 0, (n, "base"))
        method = "direct orders 3 through 14"
    else:
        require(polynomial == 144 * A - 6 * upper >= 0, (n, polynomial))
        if n == 15:
            require(polynomial == 46920, polynomial)
        method = "positive shifted polynomial for n>=15; direct bases 3 through 14"
    return {
        "n": n, "nonrecursive_capacity_A": A, "p4_n_minus_2": p4(n - 2),
        "headroom_A_minus_p4": headroom(n),
        "strictification_inequality": "24*p4(n-2)<=binomial(n+7,3)",
        "polynomial_144A_minus_6_binomial": polynomial,
        "shifted_polynomial_at_n_equals_m_plus_15":
            "23*m^3+873*m^2+11110*m+46920>=0",
        "proof_method": method,
    }


def make_state(n, P, H, E, U, T, y, W, z, K):
    return {"P": P, "H": H, "E": E, "U": U, "T": T,
            "X": E[minimum(n)], "Y": y, "W": W, "Z": z, "K": K,
            "bottom": bottom(n)}


def history(max_n=139, redirected=False):
    order(max_n)
    require(2 <= max_n <= 139, max_n)
    E2 = Counter({0: 1})
    out = {2: {"P": Counter(E2), "H": Counter(), "E": E2, "U": Counter(),
               "T": Counter(), "X": 1, "Y": None, "W": None, "Z": None,
               "K": None, "bottom": 0}}
    for n in range(3, max_n + 1):
        prev = out[n - 1]
        m = minimum(n)
        b = boundary(n)
        amount = 2 * n - 1
        xp = prev["E"][minimum(n - 1)]
        y = p4(n - 3) - xp
        require(y >= 0, (n, redirected, y))
        T = translate(prev["E"], amount)
        T[b] -= xp
        T = trim(T)
        W = T[m]
        K = surplus(n) + xp
        z = 0 if redirected and n == 3 else p4(n - 2) - W
        require(z >= 0 and z <= K, (n, redirected, z, K, W))
        V = trim(Counter({m: z, bottom(n): K - z}))
        U = trim(Counter({b: y}) + V)
        E = trim(T + V)
        H = high_corner(n)
        P = trim(H + E)
        require(sum(H.values()) == F4(n - 3), (n, "H total"))
        require(sum(E.values()) == residuals(n), (n, "E total"))
        require(sum(U.values()) == capacity(n), (n, "U total"))
        require(sum(P.values()) == targets(n), (n, "P total"))
        require(P == trim(translate(prev["P"], amount) + U), (n, "P lift"))
        require(E == trim(translate(prev["E"], amount) + U - Counter({b: p4(n - 3)})),
                (n, "E lift"))
        require(p4(n - 3) == xp + y and E[m] == W + z, (n, "compensation"))
        require(all(0 <= e <= m and (e - m) % 2 == 0 for e in E), (n, "E support"))
        require(all(e == b or (0 <= e <= m and (e - m) % 2 == 0) for e in U),
                (n, "U support"))
        if not redirected:
            require(y == 0 and E[m] == p4(n - 2), (n, "pure"))
        if redirected and n >= 4:
            require(E[m] == p4(n - 2), (n, "resaturated"))
        out[n] = make_state(n, P, H, E, U, T, y, W, z, K)
    return out


def cohort_cert(n, hist=None):
    order(n)
    require(n >= 5, n)
    K = math.isqrt(2 * n + 3)
    A = capacity(K)
    W = (hist or history(n))[n]["W"]
    delta = 6 * A - K ** 3
    require(delta == -6 * K ** 2 + 23 * K - 30 <= 0, (n, K, delta))
    require(W <= 2 * A <= K ** 3 // 3 + (1 if K ** 3 % 3 else 0), (n, W, A, K))
    require(W <= p4(n - 2), (n, W))
    return {
        "n": n, "W_n": W, "p4_n_minus_2": p4(n - 2),
        "K_floor_sqrt_2n_plus_3": K, "A_K": A,
        "six_A_K_minus_K_cubed": delta,
        "cohort_birth_equation": "k^2=2n+2+epsilon_k, epsilon_k in {0,1}",
        "at_most_two_birth_orders": True,
        "W_bound": "W_n<=2*A(K)<=K^3/3",
        "direct_finite_nonnegative_Z": p4(n - 2) - W,
        "proof_scope": "direct replay for 5<=n<=139; analytic polynomial for n>=140",
    }


def tail_cert(n=140):
    order(n)
    require(n >= 140, n)
    K = math.isqrt(2 * n + 3)
    polynomial = (n - 2) ** 4 - 16 * (2 * n + 3) ** 3
    expanded = n ** 4 - 136 * n ** 3 - 552 * n ** 2 - 896 * n - 416
    require(polynomial == expanded > 0, (n, polynomial))
    m = n - 140
    shifted = m ** 4 + 424 * m ** 3 + 59928 * m ** 2 + 2823744 * m + 30944
    require(polynomial == shifted, (n, "shift"))
    require(16 * K ** 6 <= 16 * (2 * n + 3) ** 3 <= (n - 2) ** 4, (n, "squared"))
    require(4 * K ** 3 <= (n - 2) ** 2 <= 12 * p3(n - 2) <= 12 * p4(n - 2),
            (n, "bound"))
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


def records(poly):
    return [[e, poly[e]] for e in sorted(poly, reverse=True)]


def flow_cert(n, hist, redirected):
    state = hist[n]
    m = minimum(n)
    ans = {
        "n": n, "model": "redirected" if redirected else "pure",
        "minimal_residual_exponent": m,
        "boundary_exponent": boundary(n) if n >= 3 else None,
        "target_count": sum(state["P"].values()),
        "corner_count": sum(state["H"].values()),
        "residual_count": sum(state["E"].values()),
        "nonrecursive_target_count": sum(state["U"].values()),
        "X_n": state["X"], "Y_n": state["Y"],
        "W_n_inherited_second_minimum": state["W"],
        "Z_n_new_nonrecursive_at_minimum": state["Z"],
        "K_n_residual_part_of_U": state["K"],
        "bottom_exponent": state["bottom"],
        "H_coefficients": records(state["H"]),
        "E_coefficients": records(state["E"]),
        "U_coefficients": records(state["U"]),
        "P_coefficients": records(state["P"]),
        "full_target_lift_checked": True,
        "corner_and_residual_support_checked": True,
    }
    if n >= 3:
        ans["coefficient_relations"] = {
            "boundary": "p4(n-3)=X_(n-1)+Y_n",
            "minimum": "X_n=W_n+Z_n",
            "next_boundary": "Y_(n+1)=p4(n-2)-X_n",
        }
    return ans


def compensation_cert(n, pure, redirected):
    order(n)
    require(n >= 3, n)
    p = pure[n]
    r = redirected[n]
    require(pure[n - 1]["X"] + p["Y"] == p4(n - 3), (n, "pure boundary"))
    require(redirected[n - 1]["X"] + r["Y"] == p4(n - 3), (n, "redirected boundary"))
    require(p["X"] == p["W"] + p["Z"] and r["X"] == r["W"] + r["Z"],
            (n, "minimum"))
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


def predictions():
    return {
        "pure_flow_saturation_rule": "X_n=p4(n-2), equivalently Y_(n+1)=0",
        "one_new_target_rule": "Z_n=1 for n>=3",
        "equivalent_second_minimum_rule": "[q^4*t^(m_n-2)]E_n=p4(n-1)-1",
        "post_hoc_saved_orders_supporting_one_new_rule": list(range(3, 10)),
        "first_unaudited_order_ten": {
            "n": 10, "minimal_exponent": minimum(10),
            "minimal_residual_multiplicity_old_prediction": p4(8),
            "second_minimal_exponent": minimum(10) - 2,
            "second_minimal_residual_multiplicity_new_prediction": p4(9) - 1,
            "inherited_W_10_from_saved_order_nine_second_minimum": 14,
            "new_nonrecursive_at_minimum_Z_10_prediction": 1,
            "Y_10_prediction": 0,
        },
        "next_order_eleven": {
            "n": 11, "minimal_exponent": minimum(11),
            "minimal_residual_multiplicity_new_prediction": p4(9),
        },
        "prediction_not_used_by_formal_freedom_construction": True,
        "prediction_is_not_an_arbitrary_order_theorem": True,
        "target_file_read_by_this_certificate": False,
    }


def rebuild():
    pure = history(139)
    redirected = history(139, True)
    for n in range(4, 140):
        require(pure[n]["P"] == redirected[n]["P"], (n, "P convergence"))
        require(pure[n]["E"] == redirected[n]["E"], (n, "E convergence"))
    detailed = [{"pure": flow_cert(n, pure, False),
                 "redirected": flow_cert(n, redirected, True)} for n in range(2, 21)]
    compensation = [compensation_cert(n, pure, redirected) for n in range(3, 101)]
    cohorts = [cohort_cert(n, pure) for n in range(5, 140)]
    capacity_bases = [capacity_cert(n) for n in range(3, 15)]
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
        "cohort_bound_direct_orders_5_through_139": cohorts,
        "capacity_headroom_direct_orders_3_through_14": capacity_bases,
        "analytic_tail_order_140_representative": tail_cert(140),
        "analytic_capacity_order_15_representative": capacity_cert(15),
        "nonuniqueness_core": {
            "pure_order_three_E": records(pure[3]["E"]),
            "redirected_order_three_E": records(redirected[3]["E"]),
            "pure_order_three_X": pure[3]["X"],
            "redirected_order_three_X": redirected[3]["X"],
            "pure_order_four_Y": pure[4]["Y"],
            "redirected_order_four_Y": redirected[4]["Y"],
            "pure_order_four_U": records(pure[4]["U"]),
            "redirected_order_four_U": records(redirected[4]["U"]),
            "common_order_four_P": records(pure[4]["P"]),
            "common_complete_target_polynomial_for_all_n_at_least_4": True,
            "checked_through_order": 139,
            "later_orders_follow_identical_recurrence": True,
            "formal_polynomial_models_not_path_level_realizations": True,
        },
        "predictions": predictions(),
        "summary": {
            "formal_models": 2,
            "detailed_orders": 19,
            "compensation_orders": len(compensation),
            "direct_cohort_bound_orders": len(cohorts),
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


def main():
    require(__debug__, "optimized Python mode is refused")
    observed = json.loads(WITNESS.read_text(encoding="utf-8"))
    expected = rebuild()
    require(observed == expected, "witness mismatch")
    digest = hashlib.sha256(WITNESS.read_bytes()).hexdigest()
    print(json.dumps({
        "status": "ok", "path": str(WITNESS), "sha256": digest,
        **observed["summary"], "project_module_imported": False,
        "target_file_read": False, "full_witness_reconstructed": True,
    }, ensure_ascii=False, indent=2))


if __name__ == "__main__":
    main()
