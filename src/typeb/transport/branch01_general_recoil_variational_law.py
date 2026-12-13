#!/usr/bin/env python3
"""Branch 01, Round 023: the general unattained recoil variational law.

The arbitrary-sequence asymptotic theorem is proved in the accompanying text.
This module performs exact rational/integer semantic audits only. It never
reads a saved target, fits a constant, or calls a solver to make a candidate.
"""
from __future__ import annotations

import argparse
from fractions import Fraction
import json
import math
from pathlib import Path
import sys

from . import branch01_critical_cubic_recoil as previous

ROOT = Path(__file__).resolve().parents[3]
DEFAULT_WITNESS = ROOT / "见证" / "运输" / "branch01-general-recoil-variational-law.json"
VerificationError = previous.VerificationError
require = previous.require
canonical_bytes = previous.canonical_bytes

BRANCH = "01"
ROUND = 23
DATE = "2026-12-12"
PREVIOUS_ROUND_COMMIT = None
PREVIOUS_ROUND_WITNESS_SHA256 = "9caa281c0520055875fec1cb45aa0cee08a2dc0d61a6297d0db0504ef77f3c82"
MODELS = ("critical", "constant", "algebraic")
DIRECT_M = tuple(range(1, 33)) + (64, 128, 256)
REPLAY_M = (1, 2, 4, 16, 32, 64, 128, 256)
BETA_VALUES = (Fraction(1, 2), Fraction(1), Fraction(2), Fraction(4))
P_VALUES = (Fraction(1), Fraction(2), Fraction(5))


def ceil_fraction(value: Fraction) -> int:
    return -((-value.numerator) // value.denominator)


def model_beta(model: str) -> Fraction:
    require(model in MODELS, model)
    return Fraction(1) if model == "critical" else Fraction(2)


def normalized_q(model: str, d: int) -> Fraction:
    """Three explicit normalized sequences, all without an attaining type."""
    require(model in MODELS and type(d) is int and d >= 1, (model, d))
    if model == "critical":
        return Fraction(d, d + 1)
    if model == "constant":
        return Fraction(1, 4)
    return Fraction(1, d + 1)


def validate_indices(m: int, d: int, r: int) -> None:
    require(type(m) is int and m >= 1 and type(d) is int and 1 <= d <= m and
            type(r) is int and r >= m, (m, d, r))


def coefficient_dominates(model: str, m: int, d: int, r: int) -> bool:
    """Test beta^d*Q_d*C(r,m-d)<=C(r,m) by exact cross multiplication."""
    validate_indices(m, d, r)
    coefficient = model_beta(model) ** d * normalized_q(model, d)
    return (coefficient.numerator * math.comb(r, m - d) <=
            coefficient.denominator * math.comb(r, m))


def uniform_dominance(model: str, m: int, r: int) -> bool:
    require(model in MODELS and type(m) is int and m >= 1 and
            type(r) is int and r >= m, (model, m, r))
    return all(coefficient_dominates(model, m, d, r)
               for d in range(1, m + 1))


def direct_first_rank(model: str, m: int) -> int:
    """Increasing scan; its finite upper endpoint is the geometric envelope."""
    require(model in MODELS and type(m) is int and m >= 1, (model, m))
    upper = ceil_fraction((1 + model_beta(model)) * m)
    require(uniform_dominance(model, m, upper), (model, m, "upper rank"))
    for r in range(m, upper + 1):
        if uniform_dominance(model, m, r):
            return r
    raise AssertionError((model, m, "no first rank"))


def rank_certificate(model: str, m: int, keep_row: bool = False) -> dict | None:
    rank = direct_first_rank(model, m)
    recoil = (1 + model_beta(model)) * m - rank
    require(recoil >= 0 and m <= rank <= ceil_fraction((1 + model_beta(model)) * m),
            (model, m, rank, recoil))
    require(uniform_dominance(model, m, rank), (model, m, rank, "uniform upper"))
    obstructions = []
    if rank > m:
        require(not uniform_dominance(model, m, rank - 1),
                (model, m, rank, "first rank"))
        obstructions = [d for d in range(1, m + 1)
                        if not coefficient_dominates(model, m, d, rank - 1)]
        require(obstructions, (model, m, rank, "missing obstruction"))
    if not keep_row:
        return None
    row = {
        "model": model,
        "core_count": m,
        "first_uniform_rank": rank,
        "real_recoil": str(recoil),
        "recoil_square_over_m": str(Fraction(recoil ** 2, m)),
        "obstruction_types": obstructions,
        "obstruction_squares_over_m": [str(Fraction(d ** 2, m)) for d in obstructions],
        "finite_row_is_not_a_rate_fit": True,
    }
    if model == "critical":
        row["recoil_cube_over_m"] = str(Fraction(recoil ** 3, m))
        row["obstruction_cubes_over_m"] = [str(Fraction(d ** 3, m)) for d in obstructions]
    return row


def model_audit() -> dict:
    exact_rank_checks = 0
    rows = []
    per_model = {}
    for model in MODELS:
        model_checks = 0
        for m in DIRECT_M:
            row = rank_certificate(model, m, m in REPLAY_M)
            if row is not None:
                rows.append(row)
            exact_rank_checks += 1
            model_checks += 1
        per_model[model] = model_checks

    identities = []
    for beta in BETA_VALUES:
        kappa = (beta + 1) / 2
        require(2 * beta * kappa == beta * (beta + 1), beta)
        for p in P_VALUES:
            leading_square = p * beta * (beta + 1)
            require(leading_square == 2 * beta * kappa * p, (beta, p))
            identities.append({"beta": str(beta), "p": str(p),
                               "algebraic_recoil_square_limit": str(leading_square)})
    require(Fraction(3, 2) ** 3 * 2 == Fraction(27, 4), "critical cube identity")
    require(exact_rank_checks == 105 and len(rows) == 24,
            (exact_rank_checks, len(rows)))
    require(len(identities) == 12, len(identities))
    return {
        "exact_rank_checks": exact_rank_checks,
        "per_model_exact_rank_checks": per_model,
        "rank_replays": rows,
        "algebraic_leading_square_identities": identities,
        "critical_recoil_cube_limit": "27/4",
        "critical_obstruction_cube_limit": "2",
        "constant_recoil_square_limit": "2*beta*(beta+1)*log(1/h)",
        "algebraic_recoil_square_limit": "p*beta*(beta+1)",
        "finite_audits_are_not_the_general_proof": True,
        "finite_ratios_are_not_used_to_fit_constants": True,
        "all_first_rank_obstructions_retained": True,
        "violations": 0,
    }


def arbitrary_order_theorems() -> list[dict]:
    return [
        {
            "id": "B01-T090",
            "name": "general variational recoil law for every unattained sequence",
            "statement": "For arbitrary A_d>0 with finite beta=sup_d A_d^(1/d), put Q_d=A_d/beta^d, ell_d=-log Q_d, kappa=(beta+1)/2, Phi_m(d)=beta*m*ell_d/d+kappa*d, and V_m=min_{d>=1}Phi_m(d). If no Q_d equals 1, normalization alone gives V_m->infinity and V_m=o(m): divergence follows from positive fixed losses and Phi_m(d)>=kappa*d, while sup_d Q_d^(1/d)=1 yields indices d_n->infinity with ell_{d_n}/d_n->0 and hence limsup_m V_m/m<=beta*ell_{d_n}/d_n->0. No extra tail regularity is imposed. At r=(1+beta)m-s+O(1), uniformly for d,s<=delta*m, L=log(A_d*C(r,m-d)/C(r,m)) obeys L=(d/(beta*m))*[s-Phi_m(d)+O(1+d^2/m+s^2/m)]. For s=floor((1-epsilon)V_m), use d^2/m<=(delta/kappa)*Phi_m(d), choose delta small, and absorb 1+s^2/m=o(V_m); every d<=delta*m dominates, while the global tail L<=-d(d-1)/(2m)+O(d/m+ds/m) dominates for d>delta*m. Conversely, any exact minimizer d_m has d_m<=V_m/kappa and d_m^2/m=o(V_m), so at s=ceil((1+epsilon)V_m) its bracket is epsilon*V_m+o(V_m)>0 and it fails. Integer rounding contributes O(1) and V_m->infinity, proving (1+beta)m-R*(m)~V_m. More strongly, every type d* failing at R*(m)-1 satisfies Phi_m(d*)=V_m+o(V_m): positivity first bounds Phi_m(d*)=O(V_m), then removes d^2/m from the error and sharpens the inequality. Constant loss ell_d=ell gives V_m~sqrt(2*beta*(beta+1)*ell*m); logarithmic loss ell_d/log(d)->p>0 gives V_m~sqrt(p*beta*(beta+1)*m*log(m)); and beta=1, ell_d=log(1+1/d) gives V_m~(3/2)*(2m)^(1/3), with every critical obstruction d*~2^(1/3)m^(1/3) by the Round-022 near-minimizer classification. This is a variational asymptotic for every unattained sequence, not a single common scale for all sequences, an all-m integer closed form, or a converse asserting that every near-minimizer fails.",
        },
    ]


def build_analysis() -> dict:
    return {
        "metadata": {
            "branch": BRANCH, "round": ROUND, "date": DATE,
            "title": "general variational recoil law and all first-rank obstruction reduction",
            "previous_round_commit": PREVIOUS_ROUND_COMMIT,
            "previous_round_commit_available": False,
            "previous_round_witness_sha256": PREVIOUS_ROUND_WITNESS_SHA256,
            "round_022_uncommitted_due_to_missing_git_metadata": True,
            "target_file_read": False, "saved_target_compared": False,
            "solver_used": False, "old_formal_witnesses_modified": False,
            "root_readme_modified": False, "main_registry_modified": False,
            "full_repository_tests_run": False, "cloud_operations_performed": False,
            "next_round_started": False,
            "general_tail_loss_variational_law_proved": True,
            "unattained_uniform_recoil_rate_classified": True,
            "general_first_rank_obstruction_variational_reduction_proved": True,
            "single_universal_unattained_recoil_scale_exists": False,
            "critical_unattained_recoil_rate_classified": True,
            "critical_unattained_obstruction_type_classified": True,
            "critical_variational_threshold_proved": True,
            "critical_unattained_pointwise_first_rank_classified": False,
            "general_finite_prefix_correction_classified": False,
            "second_independent_model_classified": False,
            "original_problem_solved": False,
        },
        "arbitrary_order_theorems": arbitrary_order_theorems(),
        "definitions": {
            "normalization": "Q_d=A_d/beta^d, ell_d=-log Q_d, kappa=(beta+1)/2",
            "variational_functional": "Phi_m(d)=beta*m*ell_d/d+kappa*d",
            "variational_threshold": "V_m=min_{d>=1}Phi_m(d)",
            "automatic_unattained_regime": "no attainer implies V_m->infinity and V_m=o(m), without extra regularity",
            "rank_law": "(1+beta)m-R*(m)~V_m for every unattained normalized sequence",
            "obstruction_law": "every failure d* at R*(m)-1 has Phi_m(d*)=V_m+o(V_m)",
            "constant_loss_law": "V_m~sqrt(2*beta*(beta+1)*ell*m) when ell_d=ell>0",
            "logarithmic_loss_law": "V_m~sqrt(p*beta*(beta+1)*m*log(m)) when ell_d/log(d)->p>0",
            "critical_recovery": "beta=1 and Q_d=d/(d+1) recover the cubic recoil and every obstruction scale",
            "rounding_scope": "asymptotic variational law only; no all-m exact integer closed form",
        },
        "general_recoil_variational_audit": model_audit(),
        "scope_boundary": "Every unattained positive sequence with finite optimal root now has the same exact variational asymptotic rate, and every first-rank obstruction is a relative near-minimizer. This is not one common scale for all sequences, an all-m integer rank formula, an attainment-phase offset formula, a general finite-prefix correction, a second independent model, or an original-problem solution. Round 022 and Round 023 local commits remain unavailable because the supplied workspace has no Git metadata.",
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
