"""Round 255: star zero law, leading-star factors, and context recursion.

The star Omega correction vanishes for every explicit suffix, hence every
component correction is minus its internal Psi sum.  The actual prefix shift
therefore has s=r0.  A leading-star denominator is tracked exactly in every
unified Catalan block, and prepending a general Dyck context gives an exact
residual recursion.  Defect-seven real nested slices are used only to test the
remaining fixed-context obstruction.  No defect-seven arbitrary-order closure,
arbitrary-defect vanishing, or original solution is claimed.  No saved target
or solver constructs a candidate.
"""
from __future__ import annotations

import argparse
import collections
import hashlib
import json
import math
from pathlib import Path
import sys

from .oblomkov_depth_two_component_defect_four import (
    STAR,
    _block_weights,
    _phi,
    _psi,
    add_term,
    b_values,
    canonical_bytes,
    clean_counter,
    components,
    dyck_components,
    dyck_words,
    explicit_sequences,
    non_dinv_cross,
    omega,
    position_data,
    require,
    residual_local,
    sparse,
    statistics,
)
from .oblomkov_depth_two_component_defect_six import (
    decompositions,
    prefix_shift,
)
from .oblomkov_depth_two_nested_cycle import (
    VerificationError,
    coordinate_residual,
    nested_certificate,
)

ROOT = Path(__file__).resolve().parents[3]
DEFAULT_WITNESS = ROOT / "见证" / "运输" / "oblomkov-depth-two-context-recursion.json"
ROUND = 255
SECTION = 261
SUFFIX_COMPONENT_COUNTS = tuple(range(1, 8))
SUFFIX_EXCESSES = tuple(range(8))
NORMAL_FORM_DELTAS = tuple(range(8))
CONTEXT_REPLAY_ORDERS = tuple(range(2, 10))
CONTEXT_WORDS = ("", "10", "1010", "101100", "1100", "110010", "110100", "111000")
OMEGA_FAMILIES = ("10", "1100", "110100", "111000", "11010100", "11101000")
DIAGNOSTIC_ORDERS = (9, 10, 11)
DIAGNOSTIC_ORDER = 11
DIAGNOSTIC_DELTA = 7


def ell(word: str) -> int:
    """Dyck defect binom(m,2)-U(D), computed directly from coordinates."""
    m = len(word) // 2
    return m * (m - 1) // 2 - statistics(word)["U"]


def total_excess(word: str) -> int:
    return len(word) // 2 - components(word)


def cross_words(left: str, right: str) -> int:
    return sum(non_dinv_cross(F, G)
               for F in dyck_components(left) for G in dyck_components(right))


def psi_on_suffix(F: str, Z: tuple[str, ...]) -> int:
    require(Z and Z[0].startswith("1") and Z[0].endswith("0"), Z)
    return _psi(F, Z[0][1:-1], Z[1:])


def simplified_prefix_shift(template: tuple[str, ...], Z: tuple[str, ...], r0: int):
    """The arbitrary-template shift after Phi(star)=1-r0."""
    require(type(r0) is int and r0 >= 0, r0)
    return r0, r0 * len(template) - sum(psi_on_suffix(F, Z) for F in template)


def chain_component(h: int) -> str:
    require(type(h) is int and h >= 1, h)
    return "1" + "10" * (h - 1) + "0"


def context_prediction(Y: str, D: str, j: int, a: int) -> dict:
    """Exact source/residual prediction for (YD,j+c(Y),a+c(Y))."""
    n = components(Y)
    c = components(D)
    require(type(j) is int and type(a) is int and 1 <= a < j <= c,
            (Y, D, j, a, c))
    Z = dyck_components(D)[j - 1:]
    r0 = c - j
    W = Y + D
    J, A = j + n, a + n
    residual = (residual_local(D, j, a) + n * r0
                + sum(omega(F, Z) for F in dyck_components(Y)))
    source = ell(D) + ell(Y) + cross_words(Y, D)
    return {
        "W": W, "J": J, "A": A, "n": n, "r0": r0,
        "context_excess": total_excess(Y), "Z": Z,
        "predicted_residual": residual, "predicted_source_ell": source,
        "predicted_actual_exponent": source + residual,
    }


def coordinate_law_replay() -> dict:
    """Replay the proved coordinate identities on explicit suffixes."""
    digest = hashlib.sha256()
    suffixes = omega_checks = chain_checks = 0
    empty_R = empty_B = multi_R = 0
    chain_ranges = {h: [10 ** 9, -10 ** 9] for h in range(1, 6)}
    for component_count in SUFFIX_COMPONENT_COUNTS:
        for excess in SUFFIX_EXCESSES:
            for Z in explicit_sequences(component_count, excess):
                B, R = Z[0][1:-1], Z[1:]
                r = b_values("".join(R))
                rho = (0,) + b_values(B)
                phi_star = _phi(STAR, B, R)
                psi_star = _psi(STAR, B, R)
                require(STAR == "10", STAR)
                require(r.count(1) == len(R), (Z, "primitive ones", r))
                require(not b_values(B).count(0), (Z, "positive B coordinates"))
                require(rho.count(0) == 1 and not rho.count(-2), (Z, rho))
                require((phi_star, psi_star, omega(STAR, Z)) == (1 - len(R), 0, 0),
                        (Z, phi_star, psi_star, omega(STAR, Z)))
                for F in OMEGA_FAMILIES:
                    require(omega(F, Z) == -psi_on_suffix(F, Z),
                            (F, Z, omega(F, Z), psi_on_suffix(F, Z)))
                    omega_checks += 1
                chain_values = []
                for h in range(1, 6):
                    F = chain_component(h)
                    predicted = (h - 1) * (r.count(2) + components(B) - 1)
                    value = omega(F, Z)
                    require(value == predicted, (F, Z, value, predicted))
                    chain_values.append(value)
                    chain_ranges[h][0] = min(chain_ranges[h][0], value)
                    chain_ranges[h][1] = max(chain_ranges[h][1], value)
                    chain_checks += 1
                row = {
                    "component_count": component_count, "excess": excess,
                    "r0": len(R), "phi_star": phi_star, "psi_star": psi_star,
                    "N1_r": r.count(1), "N0_B": b_values(B).count(0),
                    "omega_minus_psi_families": len(OMEGA_FAMILIES),
                    "chain_omega": chain_values,
                }
                digest.update(canonical_bytes(row))
                suffixes += 1
                empty_R += int(not R)
                empty_B += int(not B)
                multi_R += int(len(R) >= 2)
    require(suffixes == 119490, suffixes)
    return {
        "component_count_range": [1, 7], "excess_range": [0, 7],
        "explicit_suffixes": suffixes, "empty_R_suffixes": empty_R,
        "empty_B_suffixes": empty_B, "multi_component_R_suffixes": multi_R,
        "omega_minus_psi_checks": omega_checks, "chain_formula_checks": chain_checks,
        "chain_omega_ranges": [[h, *chain_ranges[h]] for h in range(1, 6)],
        "all_star_phi_psi_and_coordinate_identities_match": True,
        "all_checked_component_Omega_values_equal_minus_Psi": True,
        "chain_family_formula_matches": True,
        "rows_sha256": digest.hexdigest(),
        "finite_replay_not_the_proof_of_arbitrary_coordinate_theorems": True,
    }


def normal_form_replay() -> dict:
    """Compare simplified shifts and leading denominators on unified blocks."""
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
            s_old, H_old = prefix_shift(A_P, P, Z, r0)
            s, H = simplified_prefix_shift(A_P, Z, r0)
            require((s, H) == (s_old, H_old), (delta, A_P, Z, s, H, s_old, H_old))
            require(P_actual["denominator"] == P["denominator"],
                    (delta, A_P, Z, "star-free denominator"))
            require(P_actual["q_power"] == P["q_power"] + sum(omega(F, Z) for F in A_P),
                    (delta, A_P, Z, "q numerator"))
            require(P_actual["q_power"] + r0 * len(A_P) == P["q_power"] + H,
                    (delta, A_P, Z, "q shift"))
            e = delta - r0
            leading_index = 1 if A_P else 0
            require(P["denominator"][leading_index] == e,
                    (delta, A_P, Z, P["denominator"], e, "source leading factor"))
            actual_denominator = tuple(r0 + value for value in P_actual["denominator"])
            require(actual_denominator[leading_index] == delta,
                    (delta, A_P, Z, actual_denominator, "actual leading factor"))
            digest.update(canonical_bytes({
                "delta": delta, "block": count, "s": s, "H": H,
                "leading_index": leading_index, "source_leading_exponent": e,
                "actual_leading_exponent": delta,
            }))
            count += 1
        require(count == 4 ** delta, (delta, count))
        rows.append({"delta": delta, "blocks": count})
        total += count
    require(total == 21845, total)
    return {
        "orders": list(NORMAL_FORM_DELTAS), "rows": rows, "blocks": total,
        "all_double_substitutions_match_simplified_shift": True,
        "all_source_leading_exponents_equal_total_excess": True,
        "all_actual_leading_exponents_equal_component_defect": True,
        "source_leading_factor": "1-z*q^e",
        "actual_leading_factor": "1-z*q^delta",
        "rows_sha256": digest.hexdigest(),
        "arbitrary_block_theorem_replayed_not_proved_by_finite_rows": True,
    }


def context_recursion_replay() -> dict:
    """Replay arbitrary-context source and residual recursions on real records."""
    digests = {Y: hashlib.sha256() for Y in CONTEXT_WORDS}
    counts = collections.Counter()
    direct_checks = leading_star_checks = 0
    base_records = 0
    for m in CONTEXT_REPLAY_ORDERS:
        for D in dyck_words(m):
            c = components(D)
            for j in range(2, c + 1):
                for a in range(1, j):
                    base_ell = ell(D)
                    base_residual = residual_local(D, j, a)
                    base_records += 1
                    for Y in CONTEXT_WORDS:
                        row = context_prediction(Y, D, j, a)
                        W, J, A = row["W"], row["J"], row["A"]
                        actual_residual = residual_local(W, J, A)
                        direct_residual = coordinate_residual(W, J, A)["residual"]
                        require(actual_residual == direct_residual == row["predicted_residual"],
                                (Y, D, j, a, actual_residual, direct_residual, row))
                        require(ell(W) == row["predicted_source_ell"],
                                (Y, D, j, a, "source concatenation"))
                        require(components(W) - J == row["r0"], (Y, D, j, a, "r0"))
                        require(J - A - 1 == j - a - 1, (Y, D, j, a, "L"))
                        require(len(W) // 2 - J == m - j + row["context_excess"],
                                (Y, D, j, a, "defect increment"))
                        if Y == STAR:
                            e = total_excess(D)
                            require(ell(W) - base_ell == e,
                                    (D, j, a, "leading-star source"))
                            require(actual_residual - base_residual == row["r0"],
                                    (D, j, a, "leading-star residual"))
                            require((ell(W) + actual_residual) -
                                    (base_ell + base_residual) == m - j,
                                    (D, j, a, "leading-star actual exponent"))
                            leading_star_checks += 1
                        digests[Y].update(canonical_bytes({
                            "m": m, "D": D, "j": j, "a": a,
                            "J": J, "A": A, "source_ell": ell(W),
                            "residual": actual_residual,
                            "context_excess": row["context_excess"],
                        }))
                        counts[Y] += 1
                        direct_checks += 1
    require(base_records == 18277, base_records)
    require(direct_checks == 146216, direct_checks)
    require(leading_star_checks == base_records, leading_star_checks)
    rows = []
    for Y in CONTEXT_WORDS:
        require(counts[Y] == base_records, (Y, counts[Y], base_records))
        rows.append({
            "Y": Y, "components": components(Y),
            "context_excess": total_excess(Y), "records": counts[Y],
            "rows_sha256": digests[Y].hexdigest(),
        })
    return {
        "base_orders": list(CONTEXT_REPLAY_ORDERS), "base_records": base_records,
        "contexts": rows, "contextual_records": direct_checks,
        "direct_coordinate_residual_checks": direct_checks,
        "leading_star_source_residual_and_actual_exponent_checks": leading_star_checks,
        "all_context_predictions_match": True,
        "arbitrary_context_theorem_not_proved_by_finite_replay": True,
    }


def real_nested_exponents(D: str, j: int, a: int) -> tuple[int, int, dict]:
    certificate = nested_certificate(D, j, a)
    source = ell(D)
    actual = source + certificate["residual"]
    base = math.comb(len(D) // 2, 2) + j
    require(actual == base + a - certificate["image_U"],
            (D, j, a, source, actual, certificate))
    return source, actual, certificate


def signed_defect(source: collections.Counter, actual: collections.Counter) -> collections.Counter:
    answer = collections.Counter(source)
    answer.subtract(actual)
    return clean_counter(answer)


def polynomial_pair_digest(source: collections.Counter, actual: collections.Counter) -> str:
    return hashlib.sha256(canonical_bytes({
        "source": sparse(source), "actual": sparse(actual),
    })).hexdigest()


def defect_seven_obstacle_replay() -> dict:
    """Finite real nested slices test, not an arbitrary-order defect-seven proof."""
    fixed_a_rows = []
    order_eleven = []
    total_source = collections.Counter()
    total_actual = collections.Counter()
    total_records = 0
    for m in DIAGNOSTIC_ORDERS:
        j = m - DIAGNOSTIC_DELTA
        for a in range(1, j):
            source = collections.Counter()
            actual = collections.Counter()
            digest = hashlib.sha256()
            for D in dyck_words(m):
                if components(D) < j:
                    continue
                source_exponent, actual_exponent, certificate = real_nested_exponents(D, j, a)
                add_term(source, source_exponent)
                add_term(actual, actual_exponent)
                digest.update(canonical_bytes({
                    "D": D, "j": j, "a": a, "source": source_exponent,
                    "actual": actual_exponent, "image_U": certificate["image_U"],
                    "y": certificate["y"],
                }))
                if m == DIAGNOSTIC_ORDER:
                    order_eleven.append((D, j, a, source_exponent, actual_exponent))
            require(source == actual, (m, j, a, "fixed-a defect-seven slice", sparse(signed_defect(source, actual))))
            row = {
                "m": m, "j": j, "a": a, "source_records": sum(source.values()),
                "source_polynomial": sparse(source), "actual_polynomial": sparse(actual),
                "signed_defect": sparse(signed_defect(source, actual)), "records_sha256": digest.hexdigest(),
                "finite_real_nested_slice": True,
            }
            fixed_a_rows.append(row)
            total_source.update(source)
            total_actual.update(actual)
            total_records += sum(source.values())
    require(total_records == 57356, total_records)
    require(len(order_eleven) == 39780, len(order_eleven))
    require(total_source == total_actual, "aggregate defect-seven diagnostic")

    excess_groups = collections.defaultdict(lambda: (collections.Counter(), collections.Counter()))
    selected = {Y: (collections.Counter(), collections.Counter()) for Y in CONTEXT_WORDS}
    tail_n = collections.defaultdict(lambda: (collections.Counter(), collections.Counter()))
    tail_a = collections.defaultdict(lambda: (collections.Counter(), collections.Counter()))
    split_marks = 0
    for D, j, a, source_exponent, actual_exponent in order_eleven:
        factors = dyck_components(D)
        for n in range(a):
            Y = "".join(factors[:n])
            eY = len(Y) // 2 - n
            for groups, key in ((excess_groups, eY), (tail_n, n), (tail_a, a - n)):
                add_term(groups[key][0], source_exponent)
                add_term(groups[key][1], actual_exponent)
            if Y in selected:
                add_term(selected[Y][0], source_exponent)
                add_term(selected[Y][1], actual_exponent)
            split_marks += 1
    require(split_marks == 79560, split_marks)

    excess_rows = []
    for eY in sorted(excess_groups):
        source, actual = excess_groups[eY]
        defect = signed_defect(source, actual)
        require(defect, (eY, "fixed context excess unexpectedly vanishes"))
        excess_rows.append({
            "context_excess": eY, "records": sum(source.values()),
            "signed_defect": sparse(defect),
            "signed_defect_l1": sum(abs(value) for value in defect.values()),
            "polynomial_pair_sha256": polynomial_pair_digest(source, actual),
            "nonzero_obstruction": True,
        })
    require([row["context_excess"] for row in excess_rows] == list(range(8)), excess_rows)

    selected_rows = []
    for Y in CONTEXT_WORDS:
        source, actual = selected[Y]
        defect = signed_defect(source, actual)
        require(bool(defect) == bool(Y), (Y, "selected context vanishing boundary"))
        selected_rows.append({
            "Y": Y, "components": components(Y), "context_excess": total_excess(Y),
            "records": sum(source.values()), "source_polynomial": sparse(source),
            "actual_polynomial": sparse(actual), "signed_defect": sparse(defect),
            "signed_defect_l1": sum(abs(value) for value in defect.values()),
            "fixed_context_stratum_vanishes": not bool(defect),
        })

    tail_rows = []
    for kind, groups in (("left_components_n", tail_n), ("right_inner_mark_a0", tail_a)):
        for key in sorted(groups):
            source, actual = groups[key]
            require(source == actual, (kind, key, "tail sum"))
            tail_rows.append({
                "kind": kind, "value": key, "records": sum(source.values()),
                "signed_defect": sparse(signed_defect(source, actual)),
                "independent_telescope": False,
                "reason": "tail sum of fixed-A slices, not an independent Catalan recursion",
            })
    return {
        "delta": DIAGNOSTIC_DELTA, "orders": list(DIAGNOSTIC_ORDERS),
        "fixed_a_slices": fixed_a_rows, "real_nested_records": total_records,
        "aggregate_signed_defect": sparse(signed_defect(total_source, total_actual)),
        "order_eleven_records": len(order_eleven), "order_eleven_split_marks": split_marks,
        "order_eleven_context_excess_strata": excess_rows,
        "order_eleven_selected_contexts": selected_rows,
        "order_eleven_tail_sum_controls": tail_rows,
        "all_fixed_context_excess_strata_are_nonzero": True,
        "empty_context_is_the_only_selected_zero_stratum": True,
        "tail_zero_layers_are_not_new_telescopes": True,
        "arbitrary_order_defect_seven_identity_proved_here": False,
        "finite_diagnostic_not_grid_or_formal_closure": True,
    }


def build_analysis() -> dict:
    coordinate = coordinate_law_replay()
    normal_form = normal_form_replay()
    context = context_recursion_replay()
    obstacle = defect_seven_obstacle_replay()
    summary = {
        "star_zero_law_for_arbitrary_suffix_proved": True,
        "Omega_equals_minus_Psi_for_arbitrary_component_proved": True,
        "actual_prefix_shift_s_equals_r0_proved": True,
        "leading_star_geometric_factors_for_arbitrary_block_proved": True,
        "left_context_residual_recursion_proved": True,
        "cross_defect_Catalan_telescope_closed": False,
        "arbitrary_component_defect_vanishing_proved": False,
        "defect_seven_arbitrary_order_identity_or_closed_form_proved": False,
        "fixed_left_context_strata_vanish": False,
        "defect_seven_real_nested_records": obstacle["real_nested_records"],
        "defect_seven_context_excess_nonzero_strata": len(obstacle["order_eleven_context_excess_strata"]),
        "short_Gaussian_formula_proved": False,
        "original_problem_solved": False,
        "third_party_pdf_or_full_text_saved": False,
        "package_created": False, "branch01_touched": False,
        "main_merged": False, "uploaded": False, "next_round_started": False,
    }
    return {
        "schema_version": 1, "round": ROUND, "documentation_section": SECTION,
        "claim_scope": "depth-two star/Omega coordinate simplification, leading-star factors, exact left-context recursion, and finite defect-seven obstruction diagnostics",
        "coordinate_law_replay": coordinate,
        "simplified_shift_and_leading_factor_replay": normal_form,
        "context_recursion_replay": context,
        "defect_seven_obstacle_diagnostic": obstacle,
        "summary": summary,
        "exact_formula": {
            "star_coordinate_law": "Phi_(R,B)(star)=1-r0 and Psi_(R,B)(star)=0",
            "component_Omega": "Omega(F;B,R)=-Psi_(R,B)(F)",
            "prefix_shift": "s=r0; H=r0*k-sum_i Psi_(R,B)(F_i)",
            "chain_family": "Omega(1(10)^(h-1)0;B,R)=(h-1)(N_2(b(R))+c(B)-1)",
            "leading_star_factors": "source 1-z*q^e; actual 1-z*q^delta, with delta=e+r0",
            "context_recursion": "res(YD,j+n,a+n)=res(D,j,a)+n*r0+sum_(F in Y) Omega(F,Z), n=c(Y)",
            "context_defect": "delta(YD,j+n)=delta(D,j)+e(Y), e(Y)=len(Y)/2-c(Y)",
            "leading_star_exponents": "ell(10D)=ell(D)+e(D); res(10D,j+1,a+1)=res(D,j,a)+r0; actual truncated exponent increases by delta",
        },
        "scope_boundary": [
            "The coordinate, leading-factor, and context recursion theorems hold for arbitrary legal words and templates.",
            "The defect-seven section is a finite real nested obstruction diagnostic at orders nine through eleven, not a grid certificate or an arbitrary-order identity.",
            "Fixed left contexts and fixed left-context excess strata need not vanish; a naive context-by-context Catalan induction is therefore invalid.",
            "Tail sums over fixed-A slices are not independent telescopes and are not promoted to a new recursion.",
            "Arbitrary component-defect source-actual vanishing, defect-seven arbitrary-order closure, and a short Gaussian formula remain unproved.",
            "General fixed (j,a), fixed (j,a,S), global zero defect, the common target value, candidates 234.A-B, arbitrary-k kernels, four target recursions, general marginals, a natural area partner, and the original problem remain open.",
        ],
        "consumed_rounds": list(range(236, 255)),
        "safety_and_honesty": [
            "Branch 01 and every round <=254 mathematical file and witness are unchanged.",
            "No credential, remote upload, update package, main merge, or next-round start is performed.",
            "No --force is used; the one new witness is write-once and byte-verified before writing.",
            "Third-party works retain bibliographic metadata and links only; no PDF or full text is saved.",
            "No saved target is read to construct formulas; no solver manufactures a candidate; only explicit coordinates, nested records, and exact integer arithmetic are used.",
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
