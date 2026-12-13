#!/usr/bin/env python3
"""Branch 01, Round 022: critical cubic recoil and all obstruction types.

The arbitrary-m asymptotic theorem is proved in the accompanying text.
This module performs exact integer semantic audits only.  It never reads a
saved target, fits a constant, or calls a solver to manufacture a candidate.
"""
from __future__ import annotations

import argparse
from fractions import Fraction
import json
import math
from pathlib import Path
import sys

from . import branch01_tail_free_attainment_exact as previous

ROOT = Path(__file__).resolve().parents[3]
DEFAULT_WITNESS = ROOT / "见证" / "运输" / "branch01-critical-cubic-recoil.json"
VerificationError = previous.VerificationError
require = previous.require
canonical_bytes = previous.canonical_bytes

BRANCH = "01"
ROUND = 22
DATE = "2026-12-12"
PREVIOUS_ROUND_COMMIT = "f0dd50782b516993291388d76cbfb912a70565c2"
DIRECT_M = tuple(range(1, 65)) + (128, 256, 512, 1024, 2048)
REPLAY_M = (1, 2, 3, 4, 8, 16, 32, 64, 128, 256, 512, 1024, 2048)
SCALE_M = (27, 32, 64, 128, 256, 512, 1024, 2048)


def validate_indices(m: int, d: int, r: int) -> None:
    require(type(m) is int and m >= 1 and type(d) is int and 1 <= d <= m and
            type(r) is int and r >= m, (m, d, r))


def critical_dominates(m: int, d: int, r: int) -> bool:
    """Test [d/(d+1)]*C(r,m-d)<=C(r,m) by integer cross multiplication."""
    validate_indices(m, d, r)
    return d * math.comb(r, m - d) <= (d + 1) * math.comb(r, m)


def uniform_critical(m: int, r: int) -> bool:
    require(type(m) is int and m >= 1 and type(r) is int and r >= m, (m, r))
    return all(critical_dominates(m, d, r) for d in range(1, m + 1))


def direct_critical_rank(m: int) -> int:
    """Direct increasing scan from the domain start to the proved upper rank 2m."""
    require(type(m) is int and m >= 1, m)
    require(uniform_critical(m, 2 * m), (m, "upper rank"))
    for r in range(m, 2 * m + 1):
        if uniform_critical(m, r):
            return r
    raise AssertionError((m, "no critical first rank"))


def integer_cube_root(n: int) -> int:
    """Exact floor of the real cube root, without floating-point arithmetic."""
    require(type(n) is int and n >= 0, n)
    low, high = 0, 1
    while high ** 3 <= n:
        high *= 2
    while low + 1 < high:
        middle = (low + high) // 2
        if middle ** 3 <= n:
            low = middle
        else:
            high = middle
    require(low ** 3 <= n < (low + 1) ** 3, (n, low))
    return low


def rank_certificate(m: int, keep_row: bool = False) -> dict | None:
    """Audit R*, T=2m-R*, and every obstruction at R*-1."""
    rank = direct_critical_rank(m)
    recoil = 2 * m - rank
    require(0 <= recoil <= m and m <= rank <= 2 * m, (m, rank, recoil))
    require(uniform_critical(m, rank), (m, rank, "uniform upper"))
    obstructions = []
    if rank > m:
        require(not uniform_critical(m, rank - 1), (m, rank, "first rank"))
        obstructions = [d for d in range(1, m + 1)
                        if not critical_dominates(m, d, rank - 1)]
        require(obstructions, (m, rank, "missing obstruction"))
    if not keep_row:
        return None
    return {
        "core_count": m,
        "first_uniform_rank": rank,
        "integer_recoil": recoil,
        "recoil_cube_over_m": str(Fraction(recoil ** 3, m)),
        "obstruction_types": obstructions,
        "obstruction_cubes_over_m": [str(Fraction(d ** 3, m)) for d in obstructions],
        "integer_recoil_is_not_an_exact_closed_form_claim": True,
    }


def rational_scale_certificate(m: int, keep_row: bool = False) -> dict | None:
    """Proof-side audits at sigma=3/2 and sigma=3, using exact integers only."""
    require(type(m) is int and m >= 27, m)
    h = integer_cube_root(m)
    slow_recoil = 3 * h // 2
    fast_recoil = 3 * h
    obstruction = 5 * h // 4
    require(1 <= obstruction <= m and 0 <= fast_recoil <= m,
            (m, h, fast_recoil, obstruction))
    slow_rank = 2 * m - slow_recoil
    fast_rank = 2 * m - fast_recoil
    require(uniform_critical(m, slow_rank), (m, h, slow_rank, "sigma=3/2 upper"))
    require(not critical_dominates(m, obstruction, fast_rank),
            (m, h, obstruction, fast_rank, "sigma=3 lower"))
    if not keep_row:
        return None
    return {
        "core_count": m,
        "integer_cube_root": h,
        "slow_recoil_numerator_over_h": "3/2",
        "slow_recoil": slow_recoil,
        "all_types_dominate_at_slow_recoil": True,
        "fast_recoil_multiple_of_h": 3,
        "fast_recoil": fast_recoil,
        "explicit_obstruction_multiple_of_h": "5/4",
        "explicit_obstruction": obstruction,
        "obstruction_fails_at_fast_recoil": True,
    }


def model_audit() -> dict:
    exact_rank_checks = 0
    rows = []
    for m in DIRECT_M:
        row = rank_certificate(m, m in REPLAY_M)
        if row is not None:
            rows.append(row)
        exact_rank_checks += 1

    scale_checks = 0
    scale_rows = []
    for m in SCALE_M:
        row = rational_scale_certificate(m, True)
        require(row is not None, (m, "missing scale row"))
        scale_rows.append(row)
        scale_checks += 2

    require(exact_rank_checks == 69, exact_rank_checks)
    require(scale_checks == 16, scale_checks)
    require(len(rows) == len(REPLAY_M), len(rows))
    return {
        "critical_exact_rank_checks": exact_rank_checks,
        "critical_rational_scale_certificate_checks": scale_checks,
        "critical_rank_replays": rows,
        "critical_rational_scale_replays": scale_rows,
        "predicted_recoil_cube_limit": "27/4",
        "predicted_obstruction_cube_limit": "2",
        "finite_audits_are_not_the_general_proof": True,
        "finite_ratios_are_not_used_to_fit_constants": True,
        "all_first_rank_obstructions_retained": True,
        "violations": 0,
    }


def arbitrary_order_theorems() -> list[dict]:
    return [
        {
            "id": "B01-T089",
            "name": "critical cubic recoil, variational threshold, and every first-rank obstruction",
            "statement": "For A_d=d/(d+1), beta=1 and the attainment set is empty. Put h=m^(1/3), a=2^(1/3), c=3a/2, and T_m=2m-R*(m). Then T_m~c*h. More strongly, every type d* failing at R*(m)-1 satisfies d*/h->a; existence of one such type is not the whole assertion. At r=2m-s the exact log ratio is L=-ell_d+sum_j log((m-j)/(m-s+d-j)), ell_d=log(1+1/d). Uniformly for d,s<=delta*m, L=-ell_d+d(s-d)/m+O(d(d+s)^2/m^2). When d,s=O(h) and d->infinity, with x=d/h and sigma=s/h, this gives d*L=-p_sigma(x)+o(1), p_sigma(x)=1+x^3-sigma*x^2=x^2(f(x)-sigma), f(x)=x+x^(-2). Strict convexity gives min f=f(a)=c and p_c(x)=(x-a)^2(x+a/2). For any epsilon>0, at s=floor((c-epsilon)h), fixed types have limit d/(d+1)<1; growing d<=kappa*h are negative by uniform positivity of p_(c-epsilon) on compact sets; kappa*h<d<=delta*m are negative after extracting -d^2/m and absorbing the rank and error ratios; and d>floor(delta*m) form a nonincreasing exact suffix because H_(d+1)/H_d=(d+1)^2(m-d)/(d(d+2)(m-s+d+1))<=1 whenever s<=2d-m/d+2. Hence R*(m)<=2m-s and liminf T_m/h>=c. Conversely, at s=ceil((c+epsilon)h), d=floor(a*h) has d*L->epsilon*a^2>0, so limsup T_m/h<=c. At R*(m)-1 the offset S=T_m+1 has S/h->c; fixed, far, and suffix types cannot fail, while positivity of p_c away from a forces every remaining failure to satisfy d*/h->a. Finally F_m(d)=d+m*ell_d/d obeys F_m(d)=d+m/d^2+O(m/d^3), so min_{d>=1}F_m(d)~c*h and every o(h)-near-minimizer has d/h->a. Thus T_m~min_d F_m(d)~(3/2)*(2m)^(1/3). Integer rounding changes only O(1) in the epsilon enclosure. This is an asymptotic theorem for the critical model, not an all-m closed form, a uniform rate for every unattained family, or the general tail-loss variational law.",
        },
    ]


def build_analysis() -> dict:
    return {
        "metadata": {
            "branch": BRANCH, "round": ROUND, "date": DATE,
            "title": "critical cubic recoil and universal first-rank obstruction scale",
            "previous_round_commit": PREVIOUS_ROUND_COMMIT,
            "target_file_read": False, "saved_target_compared": False,
            "solver_used": False, "old_formal_witnesses_modified": False,
            "root_readme_modified": False, "main_registry_modified": False,
            "full_repository_tests_run": False, "cloud_operations_performed": False,
            "next_round_started": False,
            "critical_unattained_model_classified": True,
            "critical_unattained_recoil_rate_classified": True,
            "critical_unattained_obstruction_type_classified": True,
            "critical_variational_threshold_proved": True,
            "integer_rounding_separated_from_asymptotic_offset": True,
            "general_tail_loss_variational_law_proved": False,
            "unattained_uniform_recoil_rate_classified": False,
            "critical_unattained_pointwise_first_rank_classified": False,
            "general_finite_prefix_correction_classified": False,
            "second_independent_model_classified": False,
            "original_problem_solved": False,
        },
        "arbitrary_order_theorems": arbitrary_order_theorems(),
        "definitions": {
            "critical_model": "A_d=Q_d=d/(d+1), beta=1, attainment set empty",
            "integer_recoil": "T_m=2m-R*(m), an integer with 0<=T_m<=m",
            "cubic_constants": "a=2^(1/3), c=3a/2; a^3=2 and c^3=27/4",
            "real_variational_function": "f(x)=x+x^(-2), min f=f(a)=c",
            "critical_polynomial": "p_sigma(x)=1+x^3-sigma*x^2; p_c(x)=(x-a)^2(x+a/2)",
            "rank_law": "2m-R*(m)~c*m^(1/3)",
            "obstruction_law": "every d with H_{m,d}(R*(m)-1)>1 satisfies d~a*m^(1/3)",
            "discrete_variational_law": "2m-R*(m)~min_{d>=1}[d+m*log(1+1/d)/d]~c*m^(1/3)",
            "rounding_scope": "asymptotic only; no all-m exact integer closed form is asserted",
        },
        "critical_cubic_recoil_audit": model_audit(),
        "scope_boundary": "The critical model now has a proved cubic recoil constant, a matching discrete variational threshold, and the asymptotic scale of every first-rank obstruction. No general tail-loss variational theorem, uniform unattained rate, pointwise exact integer rank, general finite-prefix correction, second independent model, or original-problem solution is asserted.",
    }


def write_new(result: dict, path=DEFAULT_WITNESS) -> None:
    path = Path(path)
    require(not path.exists(), (str(path), "refuse to overwrite"))
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_bytes(canonical_bytes(result))


def verify_witness(path=DEFAULT_WITNESS) -> None:
    path = Path(path)
    raw = path.read_bytes()
    result = json.loads(raw)
    require(raw == canonical_bytes(result), (str(path), "noncanonical bytes"))
    require(raw == canonical_bytes(build_analysis()), (str(path), "content mismatch"))


def main(argv=None) -> None:
    parser = argparse.ArgumentParser()
    parser.add_argument("--write", action="store_true")
    parser.add_argument("--verify", action="store_true")
    args = parser.parse_args(argv)
    if args.verify:
        verify_witness()
        print(f"verified {DEFAULT_WITNESS}", file=sys.stderr)
        return
    result = build_analysis()
    if args.write:
        write_new(result)
    sys.stdout.buffer.write(canonical_bytes(result))


if __name__ == "__main__":
    main()
