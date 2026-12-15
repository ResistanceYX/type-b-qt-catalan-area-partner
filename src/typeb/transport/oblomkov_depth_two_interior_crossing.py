"""Round 256: interior crossing laws and the first-return catalytic state.

For F=1W0 and a complete suffix Z, the round-255 Psi coordinate sum is
c(W)+X(Z,W)-X(W,Z).  Hence Omega(F,Z)=X(W,Z)-X(Z,W)-c(W).  The first-return
law I(F)=ell(W)+h(W) and X(F,G)=e(G)+X(G,W) then give an exact A-M-Z
source/actual transport normal form.  A fixed-suffix unweighted Catalan sum is
shown not to vanish; no cross-defect telescope or arbitrary-defect closure is
claimed.  No saved target or solver constructs a candidate.
"""
from __future__ import annotations

import argparse
import collections
import hashlib
import json
from pathlib import Path
import sys

from .oblomkov_depth_two_component_defect_four import (
    STAR,
    _psi,
    add_term,
    canonical_bytes,
    clean_counter,
    components,
    dyck_components,
    dyck_words,
    explicit_sequences,
    internal_defect,
    non_dinv_cross,
    omega,
    primitive_words,
    require,
    residual_local,
    sparse,
)
from .oblomkov_depth_two_context_recursion import (
    VerificationError,
    cross_words,
    ell,
    real_nested_exponents,
    total_excess,
)

ROOT = Path(__file__).resolve().parents[3]
DEFAULT_WITNESS = ROOT / "见证" / "运输" / "oblomkov-depth-two-interior-crossing.json"
ROUND = 256
SECTION = 262
FIRST_RETURN_LEFT_ORDERS = tuple(range(1, 6))
FIRST_RETURN_RIGHT_ORDERS = tuple(range(5))
SUFFIX_PRIMITIVE_ORDERS = tuple(range(1, 6))
SUFFIX_COMPONENT_COUNTS = tuple(range(1, 5))
SUFFIX_EXCESSES = tuple(range(4))
TRANSPORT_ORDERS = tuple(range(1, 11))
OBSTRUCTION_ORDERS = tuple(range(5))


def interior(F: str) -> str:
    factors = dyck_components(F)
    require(len(factors) == 1 and F.startswith("1") and F.endswith("0"), F)
    return F[1:-1]


def first_return_defect(F: str) -> int:
    W = interior(F)
    return ell(W) + len(W) // 2


def left_first_return_cross(A: str, G: str) -> int:
    """X(A,G), stripping the first primitive component of A."""
    factors = dyck_components(A)
    require(factors, A)
    W = interior(factors[0])
    rest = "".join(factors[1:])
    return (total_excess(G) + cross_words(G, W)
            + cross_words(rest, G))


def psi_interior_cross(F: str, Z: tuple[str, ...]) -> int:
    """Psi(F;B,R)=c(W)+X(Z,W)-X(W,Z), with Z=(1B0)R."""
    require(Z and Z[0].startswith("1") and Z[0].endswith("0"), Z)
    W = interior(F)
    suffix = "".join(Z)
    return components(W) + cross_words(suffix, W) - cross_words(W, suffix)


def omega_interior_cross(F: str, Z: tuple[str, ...]) -> int:
    return -psi_interior_cross(F, Z)


def interior_kernels(W: str, Z: tuple[str, ...]) -> tuple[int, int]:
    """Return s_Z(W), a_Z(W), without the actual a*r0 constant."""
    require(Z and Z[0].startswith("1") and Z[0].endswith("0"), Z)
    dyck_components(W)
    suffix = "".join(Z)
    h = len(W) // 2
    source = ell(W) + h + cross_words(suffix, W)
    actual = ell(W) + total_excess(W) + cross_words(W, suffix)
    return source, actual


def transport_normal_form(word: str, j: int, a: int) -> dict:
    """Exact A-M-Z interior normal form; a=0 is only an algebraic extension."""
    factors = dyck_components(word)
    require(type(j) is int and type(a) is int and 0 <= a < j <= len(factors),
            (word, j, a, len(factors)))
    A, M, Z = factors[:a], factors[a:j - 1], factors[j - 1:]
    a_word, m_word, z_word = "".join(A), "".join(M), "".join(Z)
    r0 = len(Z) - 1
    shared = (sum(non_dinv_cross(A[s], A[t])
                  for s in range(len(A)) for t in range(s + 1, len(A)))
              + ell(m_word) + ell(z_word)
              + cross_words(a_word, m_word) + cross_words(m_word, z_word)
              + len(A) * total_excess(z_word))
    source_kernels = []
    actual_kernels = []
    omega_values = []
    for F in A:
        source, actual = interior_kernels(interior(F), Z)
        source_kernels.append(source)
        actual_kernels.append(actual)
        omega_values.append(omega_interior_cross(F, Z))
    source = shared + sum(source_kernels)
    actual = shared + len(A) * r0 + sum(actual_kernels)
    residual = len(A) * r0 + sum(omega_values)
    require(actual - source == residual, (word, j, a, source, actual, residual))
    return {
        "D": word, "j": j, "a": a, "A": a_word, "M": m_word, "Z": Z,
        "r0": r0, "shared": shared,
        "source_kernels": source_kernels, "actual_kernels": actual_kernels,
        "predicted_source": source, "predicted_actual": actual,
        "predicted_residual": residual,
    }


def signed_defect(source: collections.Counter,
                  actual: collections.Counter) -> collections.Counter:
    answer = collections.Counter(source)
    answer.subtract(actual)
    return clean_counter(answer)


def first_return_replay() -> dict:
    digest = hashlib.sha256()
    defect_checks = 0
    for h in SUFFIX_PRIMITIVE_ORDERS:
        for F in primitive_words(h):
            W = interior(F)
            predicted = first_return_defect(F)
            require(internal_defect(F) == predicted, (F, internal_defect(F), predicted))
            digest.update(canonical_bytes({
                "kind": "defect", "F": F, "W": W, "value": predicted,
            }))
            defect_checks += 1
    require(defect_checks == 23, defect_checks)

    cross_checks = primitive_cross_checks = empty_right_checks = 0
    for hA in FIRST_RETURN_LEFT_ORDERS:
        for A in dyck_words(hA):
            for hG in FIRST_RETURN_RIGHT_ORDERS:
                for G in dyck_words(hG):
                    direct = cross_words(A, G)
                    predicted = left_first_return_cross(A, G)
                    require(direct == predicted, (A, G, direct, predicted))
                    digest.update(canonical_bytes({
                        "kind": "cross", "A": A, "G": G, "value": direct,
                    }))
                    cross_checks += 1
                    primitive_cross_checks += int(components(A) == 1)
                    empty_right_checks += int(not G)
    require(cross_checks == 1472, cross_checks)
    require(primitive_cross_checks == 529, primitive_cross_checks)
    return {
        "left_orders": list(FIRST_RETURN_LEFT_ORDERS),
        "right_orders": list(FIRST_RETURN_RIGHT_ORDERS),
        "primitive_internal_defect_checks": defect_checks,
        "left_first_return_cross_checks": cross_checks,
        "primitive_left_cross_checks": primitive_cross_checks,
        "empty_right_context_checks": empty_right_checks,
        "all_first_return_identities_match": True,
        "rows_sha256": digest.hexdigest(),
        "finite_replay_not_the_proof_of_arbitrary_first_return_theorems": True,
    }


def suffix_cross_replay() -> dict:
    digest = hashlib.sha256()
    suffixes = checks = chain_checks = 0
    empty_R = empty_B = multi_R = empty_interior = multi_interior = 0
    for component_count in SUFFIX_COMPONENT_COUNTS:
        for excess in SUFFIX_EXCESSES:
            for Z in explicit_sequences(component_count, excess):
                suffix = "".join(Z)
                B, R = Z[0][1:-1], Z[1:]
                suffixes += 1
                empty_R += int(not R)
                empty_B += int(not B)
                multi_R += int(len(R) >= 2)
                for h in SUFFIX_PRIMITIVE_ORDERS:
                    for F in primitive_words(h):
                        W = interior(F)
                        direct_psi = _psi(F, B, R)
                        predicted_psi = psi_interior_cross(F, Z)
                        predicted_omega = omega_interior_cross(F, Z)
                        require(direct_psi == predicted_psi,
                                (F, Z, direct_psi, predicted_psi))
                        require(omega(F, Z) == predicted_omega == -direct_psi,
                                (F, Z, omega(F, Z), predicted_omega, direct_psi))
                        source, actual = interior_kernels(W, Z)
                        require(actual - source == predicted_omega,
                                (F, Z, source, actual, predicted_omega))
                        digest.update(canonical_bytes({
                            "F": F, "Z": Z, "psi": direct_psi,
                            "X_Z_W": cross_words(suffix, W),
                            "X_W_Z": cross_words(W, suffix),
                        }))
                        checks += 1
                        empty_interior += int(not W)
                        multi_interior += int(components(W) >= 2)
                        if W == STAR * (h - 1):
                            chain_value = (h - 1) * (
                                total_excess(suffix) - cross_words(suffix, STAR) - 1)
                            require(predicted_omega == chain_value,
                                    (F, Z, predicted_omega, chain_value))
                            chain_checks += 1
    require(suffixes == 139, suffixes)
    require(checks == 3197, checks)
    require(chain_checks == 695, chain_checks)
    return {
        "primitive_orders": list(SUFFIX_PRIMITIVE_ORDERS),
        "suffix_component_counts": list(SUFFIX_COMPONENT_COUNTS),
        "suffix_excesses": list(SUFFIX_EXCESSES),
        "explicit_suffixes": suffixes, "suffix_component_pairs": checks,
        "empty_R_suffixes": empty_R, "empty_B_suffixes": empty_B,
        "multi_component_R_suffixes": multi_R,
        "empty_interior_checks": empty_interior,
        "multi_component_interior_checks": multi_interior,
        "chain_formula_checks": chain_checks,
        "all_coordinate_Psi_and_Omega_values_match_interior_cross_formula": True,
        "rows_sha256": digest.hexdigest(),
        "finite_replay_not_the_proof_of_arbitrary_suffix_theorems": True,
    }


def transport_replay() -> dict:
    rows = []
    total_records = total_nested = total_a0 = 0
    total_empty_middle = total_star_prefix = 0
    for m in TRANSPORT_ORDERS:
        digest = hashlib.sha256()
        records = nested = algebraic_a0 = empty_middle = star_prefix = 0
        for D in dyck_words(m):
            c = components(D)
            for j in range(1, c + 1):
                for a in range(j):
                    row = transport_normal_form(D, j, a)
                    direct_source = ell(D)
                    require(row["predicted_source"] == direct_source,
                            (D, j, a, row, direct_source, "source"))
                    if a:
                        nested_source, direct_actual, certificate = real_nested_exponents(D, j, a)
                        require(nested_source == direct_source, (D, j, a, "nested source"))
                        require(row["predicted_actual"] == direct_actual,
                                (D, j, a, row, direct_actual, "actual"))
                        require(row["predicted_residual"] == certificate["residual"],
                                (D, j, a, row, certificate["residual"]))
                        require(row["predicted_residual"] == residual_local(D, j, a),
                                (D, j, a, "local residual"))
                        nested += 1
                    else:
                        require(row["predicted_actual"] == direct_source,
                                (D, j, a, "algebraic a=0"))
                        algebraic_a0 += 1
                    empty_middle += int(not row["M"])
                    star_prefix += sum(F == STAR for F in dyck_components(row["A"]))
                    digest.update(canonical_bytes({
                        "D": D, "j": j, "a": a, "shared": row["shared"],
                        "source": row["predicted_source"],
                        "actual": row["predicted_actual"],
                        "source_kernels": row["source_kernels"],
                        "actual_kernels": row["actual_kernels"],
                    }))
                    records += 1
        rows.append({
            "m": m, "records": records, "algebraic_a0_records": algebraic_a0,
            "real_nested_records": nested, "empty_middle_records": empty_middle,
            "star_prefix_components": star_prefix,
            "records_sha256": digest.hexdigest(),
        })
        total_records += records
        total_nested += nested
        total_a0 += algebraic_a0
        total_empty_middle += empty_middle
        total_star_prefix += star_prefix
    require(total_nested == 66727, total_nested)
    return {
        "orders": list(TRANSPORT_ORDERS), "rows": rows,
        "records_including_algebraic_a0": total_records,
        "algebraic_a0_records": total_a0,
        "real_nested_records": total_nested,
        "empty_middle_records": total_empty_middle,
        "star_prefix_components": total_star_prefix,
        "all_source_exponents_match": True,
        "all_real_nested_actual_exponents_match": True,
        "all_coordinate_and_local_residuals_match": True,
        "algebraic_a0_extension_is_not_a_nested_record": True,
        "finite_replay_not_the_proof_of_arbitrary_transport_theorem": True,
    }


def fixed_suffix_obstruction() -> dict:
    """Exact counterexamples to unweighted fixed-Z Catalan summation."""
    Z = (STAR,)
    rows = []
    explicit = []
    for h in OBSTRUCTION_ORDERS:
        source = collections.Counter()
        actual = collections.Counter()
        for W in dyck_words(h):
            s, a = interior_kernels(W, Z)
            add_term(source, s)
            add_term(actual, a)
            if h == 3:
                explicit.append({
                    "W": W, "ell": ell(W), "e": total_excess(W),
                    "X_Z_W": cross_words(STAR, W),
                    "X_W_Z": cross_words(W, STAR),
                    "source_kernel": s, "actual_kernel": a,
                })
        defect = signed_defect(source, actual)
        require(bool(defect) == bool(h), (h, sparse(defect)))
        rows.append({
            "interior_semilength": h, "words": len(dyck_words(h)),
            "source_polynomial": sparse(source), "actual_polynomial": sparse(actual),
            "signed_defect": sparse(defect), "equal": source == actual,
        })
    require(all(row["X_W_Z"] == 0 for row in explicit
                if row["W"] != "111000"), explicit)
    require(next(row for row in explicit if row["W"] == "111000")["X_W_Z"] == 1,
            explicit)
    return {
        "Z": list(Z), "r0": 0, "rows": rows,
        "first_failure_interior_semilength": 1,
        "order_three_explicit_rows": explicit,
        "fixed_suffix_unweighted_sum_identity_for_arbitrary_order": False,
        "counterexample_is_exact_not_a_finite_vanishing_claim": True,
        "does_not_negate_aggregate_source_actual_vanishing_or_joint_state_recursion": True,
    }


def build_analysis() -> dict:
    first_return = first_return_replay()
    suffix = suffix_cross_replay()
    transport = transport_replay()
    obstruction = fixed_suffix_obstruction()
    summary = {
        "first_return_defect_and_cross_laws_for_arbitrary_dyck_words_proved": True,
        "suffix_Psi_interior_cross_law_for_arbitrary_suffix_proved": True,
        "three_block_source_actual_interior_normal_form_proved": True,
        "joint_oriented_cross_catalytic_state_identified": True,
        "fixed_suffix_unweighted_left_context_sum_vanishes": False,
        "cross_defect_Catalan_telescope_closed": False,
        "arbitrary_component_defect_vanishing_proved": False,
        "defect_seven_arbitrary_order_identity_or_closed_form_proved": False,
        "short_Gaussian_formula_proved": False,
        "real_nested_records_replayed": transport["real_nested_records"],
        "suffix_component_coordinate_checks": suffix["suffix_component_pairs"],
        "original_problem_solved": False,
        "third_party_pdf_or_full_text_saved": False,
        "package_created": False, "branch01_touched": False,
        "main_merged": False, "uploaded": False, "next_round_started": False,
    }
    return {
        "schema_version": 1, "round": ROUND, "documentation_section": SECTION,
        "claim_scope": "arbitrary first-return crossing laws, suffix-interior Psi/Omega laws, exact A-M-Z source/actual transport normal form, and a fixed-suffix negative control",
        "first_return_replay": first_return,
        "suffix_interior_cross_replay": suffix,
        "three_block_transport_replay": transport,
        "fixed_suffix_sum_obstruction": obstruction,
        "summary": summary,
        "exact_formula": {
            "first_return_defect": "I(1W0)=ell(W)+h(W)",
            "first_return_cross": "X(1W0,G)=e(G)+X(G,W); X(FA,G)=e(G)+X(G,W)+X(A,G) for primitive F=1W0",
            "suffix_Psi": "Psi_(R,B)(1W0)=c(W)+X(Z,W)-X(W,Z), Z=(1B0)R",
            "component_Omega": "Omega(1W0,Z)=X(W,Z)-X(Z,W)-c(W)",
            "residual": "res(D,j,a)=a*r0+sum_s [X(W_s,Z)-X(Z,W_s)-c(W_s)]",
            "source_kernel": "s_Z(W)=ell(W)+h(W)+X(Z,W)",
            "actual_kernel": "a_Z(W)=ell(W)+e(W)+X(W,Z)",
            "shared": "K=sum_(s<t)X(F_s,F_t)+ell(M)+ell(Z)+X(A,M)+X(M,Z)+a*e(Z)",
            "transport": "ell(D)=K+sum_s s_Z(W_s); ell(D)+res(D,j,a)=K+a*r0+sum_s a_Z(W_s), D=AMZ",
        },
        "scope_boundary": [
            "The first-return, suffix-crossing, and A-M-Z transport formulas are proved for arbitrary legal Dyck words and marks; finite rows are only replays.",
            "The algebraic a=0 extension has empty A and zero residual; it is not a real nested-cycle record.",
            "The fixed-Z unweighted counterexample does not negate aggregate source-actual vanishing and does not rule out a future jointly weighted Catalan recursion.",
            "The new state must retain both X(Z,W) and X(W,Z), together with ell(W), h(W), e(W), and shared prefix-middle crossings; e, r0, and delta alone remain insufficient.",
            "No cross-defect Catalan telescope, arbitrary component-defect vanishing, defect-seven arbitrary-order closure, or short Gaussian formula is proved here.",
            "General fixed (j,a), fixed (j,a,S), global zero defect, the common target value, candidates 234.A-B, arbitrary-k kernels, four target recursions, general marginals, a natural area partner, and the original problem remain open.",
        ],
        "consumed_rounds": list(range(236, 256)),
        "safety_and_honesty": [
            "Branch 01 and every round <=255 mathematical file and witness are unchanged.",
            "No credential, remote upload, update package, main merge, or next-round start is performed.",
            "No --force is used; the one new witness is write-once and byte-verified before writing.",
            "Third-party works retain bibliographic metadata and links only; no PDF or full text is saved.",
            "No saved target is read to construct formulas; no solver manufactures a candidate; only explicit coordinates, crossing statistics, nested records, and exact integer arithmetic are used.",
        ],
    }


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
