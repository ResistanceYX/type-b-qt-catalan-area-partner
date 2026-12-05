#!/usr/bin/env python3
"""Standard-library independent replay of round 154.

No project module and no saved-target file is read.  Balanced words are
enumerated recursively, Dyck words are obtained by a separate full-height
filter, legal phases and minimum cuts are recomputed, and every JSON field and
canonical byte is rebuilt independently.  The arbitrary-order formulas remain
proved in the formal text; finite replay is only regression evidence.
"""
from __future__ import annotations

import argparse
import hashlib
import json
import math
from collections import Counter
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
DEFAULT_WITNESS = ROOT / "见证" / "运输" / "astb-cyclic-return-skeleton.json"
EXHAUSTIVE_MAX_ORDER = 8
FORMULA_MAX_ORDER = 100


class ReplayError(ValueError):
    pass


def require(condition, message):
    if not condition:
        raise ReplayError(message)


def integer_items(values):
    return [[key, values[key]] for key in sorted(values) if values[key]]


def digest_update(digest, value):
    digest.update(json.dumps(value, sort_keys=True, separators=(",", ":")).encode())
    digest.update(b"\n")


def rotate(word, amount=1):
    require(bool(word), "empty word")
    amount %= len(word)
    return word[-amount:] + word[:-amount] if amount else word


def heights(word):
    answer = [0]
    for bit in word:
        require(bit in "01", word)
        answer.append(answer[-1] + (1 if bit == "1" else -1))
    return tuple(answer)


def is_dyck(word):
    profile = heights(word)
    return profile[-1] == 0 and all(height >= 0 for height in profile)


def legal_phases(word):
    require(len(word) % 2 == 0 and len(word) > 0 and
            word.count("1") == len(word) // 2, word)
    return tuple(a for a in range(len(word)) if is_dyck(rotate(word, a)))


def minimum_cuts(word):
    profile = heights(word)
    low = min(profile)
    return tuple(i for i in range(len(word)) if profile[i] == low)


def composition(word):
    require(is_dyck(word), word)
    profile = heights(word)
    endpoints = [i for i in range(1, len(word) + 1) if profile[i] == 0]
    result = []
    old = 0
    for endpoint in endpoints:
        require(endpoint > old and (endpoint - old) % 2 == 0, word)
        result.append((endpoint - old) // 2)
        old = endpoint
    return tuple(result)


def record(word):
    phases = legal_phases(word)
    cuts = minimum_cuts(word)
    require(phases == tuple(sorted((-c) % len(word) for c in cuts)),
            (word, phases, cuts))
    rows = []
    for phase in phases:
        image = rotate(word, phase)
        comp = composition(image)
        require(len(comp) == len(phases) and sum(comp) == len(word) // 2,
                (word, phase, image, comp))
        rows.append({"amount": phase, "dyck_word": image,
                     "return_composition": list(comp)})
    skeleton = sorted(row["dyck_word"] for row in rows)
    require(len(skeleton) == len(phases), word)
    return {"word": word, "legal_amounts": list(phases),
            "minimum_cut_positions": list(cuts), "legal_rotations": rows,
            "skeleton_multiset": skeleton}


def balanced_words(n):
    require(type(n) is int and n >= 1, n)
    answer = []

    def visit(prefix, ones):
        position = len(prefix)
        if position == 2 * n:
            if ones == n:
                answer.append(prefix)
            return
        remaining = 2 * n - position - 1
        if ones < n:
            visit(prefix + "1", ones + 1)
        if position - ones < n and n - ones <= remaining:
            visit(prefix + "0", ones)

    # Zero-first output is made explicit; no ordering is inherited from another module.
    visit("", 0)
    answer = sorted(answer)
    require(len(answer) == math.comb(2 * n, n), n)
    return answer


def dyck_words(n):
    # Deliberately different from the main module's nonnegative-path recursion.
    answer = [word for word in balanced_words(n) if is_dyck(word)]
    require(len(answer) == math.comb(2 * n, n) // (n + 1), n)
    return answer


def expected_d(n, m):
    require(type(n) is int and n >= 1 and type(m) is int and 1 <= m <= n, (n, m))
    value = m * math.comb(2 * n - m - 1, n - m)
    require(value % n == 0, (n, m))
    return value // n


def expected_a(n, m):
    require(type(n) is int and n >= 1 and type(m) is int and 1 <= m <= n, (n, m))
    return 2 * math.comb(2 * n - m - 1, n - m)


def exhaustive_order(n):
    hist = Counter()
    dhist = Counter()
    marks = trials = 0
    digest = hashlib.sha256()
    words = balanced_words(n)
    for word in words:
        row = record(word)
        phases = tuple(row["legal_amounts"])
        hist[len(phases)] += 1
        marks += len(phases)
        trials += 2 * n
        shifted = record(rotate(word))
        require(shifted["skeleton_multiset"] == row["skeleton_multiset"],
                (n, word, "skeleton"))
        require(tuple(shifted["legal_amounts"]) ==
                tuple(sorted((a - 1) % (2 * n) for a in phases)),
                (n, word, "phase"))
        digest_update(digest, row)
    dycks = dyck_words(n)
    for word in dycks:
        comp = composition(word)
        require(sum(comp) == n, (n, word))
        dhist[len(comp)] += 1
    for m in range(1, n + 1):
        require(hist[m] == expected_a(n, m), (n, m, hist[m]))
        require(dhist[m] == expected_d(n, m), (n, m, dhist[m]))
        require(m * hist[m] == 2 * n * dhist[m], (n, m))
    catalan = len(dycks)
    require(marks == 2 * n * catalan, n)
    return {
        "order": n,
        "balanced_words_checked": len(words),
        "dyck_words_checked": catalan,
        "legal_rotation_trials": trials,
        "minimum_cut_legal_phase_checks": len(words),
        "rotation_skeleton_invariance_checks": len(words),
        "rotation_phase_shift_checks": len(words),
        "marked_legal_pairs": marks,
        "balanced_legal_count_histogram": integer_items(hist),
        "dyck_return_count_histogram": integer_items(dhist),
        "marked_pair_identity_checks": n,
        "all_histogram_entries_match_closed_formulas": True,
        "total_balanced_identity": True,
        "total_marked_pair_identity": True,
        "records_sha256": digest.hexdigest(),
    }


def formula_data():
    rows = []
    for n in range(1, FORMULA_MAX_ORDER + 1):
        central = math.comb(2 * n, n)
        catalan = central // (n + 1)
        sa = sd = sm = 0
        for m in range(1, n + 1):
            a, d = expected_a(n, m), expected_d(n, m)
            require(d * n == m * math.comb(2 * n - m - 1, n - m), (n, m))
            require(d * (2 * n - m) == m * math.comb(2 * n - m, n - m), (n, m))
            require(m * a == 2 * n * d, (n, m))
            sa += a
            sd += d
            sm += m * a
        require((sa, sd, sm) == (central, catalan, 2 * n * catalan), n)
        rows.append({"order": n, "balanced_words": central, "dyck_words": catalan,
                     "marked_legal_pairs": sm,
                     "sum_A_equals_central_binomial": True,
                     "sum_D_equals_catalan": True,
                     "marked_pair_total_equals_2n_Catalan": True})
    return {"orders_checked": FORMULA_MAX_ORDER,
            "formula_range": [1, FORMULA_MAX_ORDER],
            "A(n,m)": "2*binomial(2*n-m-1,n-m)",
            "D(n,m)": "m/n*binomial(2*n-m-1,n-m)",
            "marked_pair_identity": "m*A(n,m)=2*n*D(n,m)",
            "mean_legal_phase_count": "2*n/(n+1), as the exact ratio of integer totals",
            "rows": rows}


def band_data():
    rows = []
    digest = hashlib.sha256()
    for n in range(2, FORMULA_MAX_ORDER + 1):
        size = 2 * n
        z0 = "0" * n + "1" * n
        primitive = "1" * n + "0" * n
        for r in range(size):
            word = rotate(z0, r)
            phase = (n - r) % size
            cut = (n + r) % size
            row = record(word)
            require(row["legal_amounts"] == [phase], (n, r, row))
            require(row["minimum_cut_positions"] == [cut], (n, r, row))
            require(row["skeleton_multiset"] == [primitive], (n, r, row))
            area = r * n - (r * r) // 4
            digest_update(digest, [n, r, word, phase, cut, primitive, area])
        required = [n * n, 0, 1]
        require(len(set(required)) == 3, n)
        rows.append({
            "order": n,
            "principal_band_positions_checked": size,
            "unique_legal_phase_checks": size,
            "common_skeleton": primitive,
            "zero": {"r": 0, "area": 0, "legal_amount": n,
                     "cut_position": n, "required_partner_value": n * n},
            "full": {"r": size - 1, "area": n * n, "legal_amount": (n + 1) % size,
                     "cut_position": (n - 1) % size, "required_partner_value": 0},
            "high_depth_one": {"r": size - 2, "area": n * n - 1,
                               "legal_amount": (n + 2) % size,
                               "cut_position": (n - 2) % size,
                               "required_partner_value": 1},
            "required_values_pairwise_distinct": True,
            "skeleton_only_or_rowmotion_invariant_partner_possible": False,
            "phase_sensitive_partner_excluded_by_this_certificate": False,
        })
    return {"orders_checked": len(rows), "formula_range": [2, FORMULA_MAX_ORDER],
            "positions_checked": sum(row["principal_band_positions_checked"] for row in rows),
            "main_band_word": "z_r=R^r(0^n 1^n)",
            "unique_legal_amount": "a=n-r (mod 2n)",
            "unique_minimum_cut": "c=n+r (mod 2n)",
            "common_skeleton_multiset": "{1^n 0^n}, with multiplicity one",
            "required_values_source": "existing target-free endpoint and unique-longest-string necessity theorem",
            "rows": rows, "records_sha256": digest.hexdigest()}


def second_order():
    return [record(word) for word in balanced_words(2)]


def phase_example():
    row = record("101010")
    require(row["legal_amounts"] == [0, 2, 4], row)
    require(row["skeleton_multiset"] == ["101010"] * 3, row)
    return {**row, "distinct_skeleton_words": 1, "legal_phase_count": 3,
            "skeleton_retains_return_multiplicity_but_not_original_phase": True}


def noninjectivity_example():
    words = ("111000110100", "110100111000")
    rows = [record(word) for word in words]
    keys = [(tuple(row["legal_amounts"]), tuple(row["skeleton_multiset"]))
            for row in rows]
    require(keys[0] == keys[1] and words[0] != words[1], rows)
    require(rows[0]["legal_rotations"] != rows[1]["legal_rotations"], rows)
    return {
        "order": 6,
        "words": list(words),
        "shared_legal_amounts": rows[0]["legal_amounts"],
        "shared_skeleton_multiset": rows[0]["skeleton_multiset"],
        "marked_rotation_assignments_differ": True,
        "unpaired_phase_skeleton_is_complete_coordinate": False,
        "scope": "one explicit finite counterexample; no arbitrary-order noninjectivity claim is needed",
    }


def build_analysis():
    exhaustive = [exhaustive_order(n) for n in range(1, EXHAUSTIVE_MAX_ORDER + 1)]
    formula = formula_data()
    band = band_data()
    return {
        "metadata": {
            "witness_kind": "astb-cyclic-return-skeleton-round154-v1",
            "round": 154,
            "date": "2026-12-05",
            "exhaustive_max_order": EXHAUSTIVE_MAX_ORDER,
            "formula_max_order": FORMULA_MAX_ORDER,
            "general_theorem_reference": "文档/定理/循环返回骨架与主带相位障碍.md 第160节",
            "existing_astb_rotation_coordinate_used_as_input": True,
            "new_astb_bijection_claimed": False,
            "cycle_lemma_and_lagrange_return_count_are_classical_inputs": True,
            "new_content_is_their_exact_ASTB_skeleton_phase_application_and_gate": True,
            "construction_reads_target_coefficients": False,
            "target_file_read": False,
            "saved_target_compared": False,
            "solver_used": False,
            "local_layer_model_used": False,
            "new_global_path_sensitive_structure_constructed": True,
            "new_structure": "unpaired legal-phase set together with its cyclic primitive return skeleton; not a complete reversible coordinate",
            "new_area_partner_constructed": False,
            "phase_sensitive_partner_proved_impossible": False,
            "original_problem_solved": False,
        },
        "definitions": {
            "balanced_word": "length 2n bits with exactly n ones",
            "legal_phase": "a in Z_(2n) such that R^a(w) is a Dyck word",
            "minimum_cut": "prefix position attaining the global height minimum; legal phases are -c modulo 2n",
            "skeleton": "multiset of legal Dyck rotations, with phases forgotten and multiplicity retained",
            "phase_shift": "A(Rw)=A(w)-1 modulo 2n",
            "skeleton_rotation_law": "S(Rw)=S(w)",
        },
        "arbitrary_order_theorems": {
            "minimum_cut_characterization": True,
            "skeleton_rotation_invariance_and_phase_shift": True,
            "marked_pair_identity": True,
            "balanced_legal_count_closed_formula": True,
            "principal_band_common_primitive_skeleton": True,
            "rowmotion_invariant_statistics_cannot_be_area_partners": True,
            "skeleton_only_statistics_cannot_be_area_partners": True,
            "phase_sensitive_statistics_are_not_covered_by_the_obstruction": True,
        },
        "exhaustive_orders": exhaustive,
        "formula_certificate": formula,
        "main_band_certificate": band,
        "second_order_complete_records": second_order(),
        "phase_loss_example": phase_example(),
        "phase_skeleton_noninjectivity_example": noninjectivity_example(),
        "summary": {
            "exhaustive_orders": len(exhaustive),
            "balanced_words_checked": sum(row["balanced_words_checked"] for row in exhaustive),
            "dyck_words_checked": sum(row["dyck_words_checked"] for row in exhaustive),
            "legal_rotation_trials": sum(row["legal_rotation_trials"] for row in exhaustive),
            "marked_legal_pairs": sum(row["marked_legal_pairs"] for row in exhaustive),
            "rotation_skeleton_invariance_checks": sum(
                row["rotation_skeleton_invariance_checks"] for row in exhaustive),
            "rotation_phase_shift_checks": sum(
                row["rotation_phase_shift_checks"] for row in exhaustive),
            "formula_orders": formula["orders_checked"],
            "main_band_orders": band["orders_checked"],
            "main_band_positions_checked": band["positions_checked"],
            "target_file_read": False,
            "natural_area_partner_constructed": False,
            "original_problem_solved": False,
        },
        "evidence_boundary": {
            "arbitrary_order_formulas_are_proved_not_extrapolated": True,
            "finite_exhaustion_is_regression_only": True,
            "classical_cycle_lemma_is_not_claimed_as_new": True,
            "existing_ASTB_bijection_is_not_claimed_as_new": True,
            "no_saved_target_or_residual_was_read": True,
            "no_skeleton_statistic_is_endorsed_as_a_candidate": True,
            "rowmotion_invariant_obstruction_does_not_exclude_area_plus_phase_statistics": True,
            "phase_retention_is_necessary_but_not_sufficient": True,
            "unpaired_phase_skeleton_is_not_a_complete_reversible_coordinate": True,
            "noninjectivity_certificate_is_one_finite_counterexample_not_a_new_arbitrary_order_theorem": True,
            "no_actual_individual_second_exponent_or_complete_target_decomposition_claimed": True,
            "original_problem_solved": False,
        },
    }


def serialized(value):
    return (json.dumps(value, ensure_ascii=False, sort_keys=True,
                       separators=(",", ":")) + "\n").encode("utf-8")


def replay(path=DEFAULT_WITNESS, expected_hash=None):
    path = Path(path)
    raw_bytes = path.read_bytes()
    digest = hashlib.sha256(raw_bytes).hexdigest()
    if expected_hash is not None:
        require(digest == expected_hash, ("sha256 mismatch", digest, expected_hash))
    raw = json.loads(raw_bytes)
    rebuilt = build_analysis()
    require(raw == rebuilt, "field mismatch between witness and independent reconstruction")
    require(serialized(rebuilt) == raw_bytes, "byte mismatch in canonical serialization")
    return rebuilt


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--witness", default=str(DEFAULT_WITNESS))
    parser.add_argument("--sha256")
    args = parser.parse_args()
    result = replay(args.witness, args.sha256)
    print(json.dumps({"verified": str(args.witness), "summary": result["summary"]},
                     ensure_ascii=False, indent=2))


if __name__ == "__main__":
    main()
