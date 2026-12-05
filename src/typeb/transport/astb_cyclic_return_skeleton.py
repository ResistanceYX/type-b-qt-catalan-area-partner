#!/usr/bin/env python3
"""Round 154: cyclic return skeletons and the principal-band phase gate.

For a balanced binary word w, a legal phase is a right-rotation amount a for
which R^a(w) is Dyck.  The multiset of these Dyck rotations is the cyclic
primitive return skeleton.  It is invariant under rotation, while the legal
phase set shifts by -1.  Marked legal phases give the exact identity

    m * A(n,m) = 2n * D(n,m),
    A(n,m) = 2 * binomial(2n-m-1,n-m),

where D(n,m) counts Dyck words with m zero-height returns.  Every principal-
band word has the same one-element skeleton {1^n 0^n}.  Consequently no
rowmotion-invariant or skeleton-only statistic can be the required area
partner.  Retaining phase is necessary, but is not claimed to be sufficient.

The construction uses the existing AST_B rotation coordinate as an input
theorem, reads no saved target, constructs no candidate partner, and uses no
solver.  Exhaustive computations are regression evidence for the arbitrary-
order proofs, not substitutes for them.
"""
from __future__ import annotations

import argparse
import hashlib
import itertools
import json
import math
from collections import Counter
from pathlib import Path

ROOT = Path(__file__).resolve().parents[3]
DEFAULT_WITNESS = ROOT / "见证" / "运输" / "astb-cyclic-return-skeleton.json"
EXHAUSTIVE_MAX_ORDER = 8
FORMULA_MAX_ORDER = 100


class VerificationError(ValueError):
    """A legal-phase, return-count, skeleton, band, or witness check failed."""


def require(condition: bool, message: object) -> None:
    if not condition:
        raise VerificationError(message)


def integer_items(values: Counter[int]) -> list[list[int]]:
    return [[key, values[key]] for key in sorted(values) if values[key]]


def digest_update(digest: "hashlib._Hash", value: object) -> None:
    digest.update(json.dumps(value, sort_keys=True, separators=(",", ":")).encode())
    digest.update(b"\n")


def validate_order(n: int) -> None:
    require(type(n) is int and n >= 1, n)


def validate_bits(n: int, word: str) -> None:
    validate_order(n)
    require(type(word) is str and len(word) == 2 * n and
            set(word) <= {"0", "1"} and word.count("1") == n, (n, word))


def rotate_right(word: str, amount: int = 1) -> str:
    require(bool(word), "empty rotation")
    amount %= len(word)
    return word[-amount:] + word[:-amount] if amount else word


def height_profile(word: str) -> tuple[int, ...]:
    height = 0
    result = [0]
    for bit in word:
        height += 1 if bit == "1" else -1
        result.append(height)
    return tuple(result)


def dyck_bits(word: str) -> bool:
    heights = height_profile(word)
    return heights[-1] == 0 and min(heights) >= 0


def return_positions(dyck_word: str) -> tuple[int, ...]:
    require(dyck_bits(dyck_word), dyck_word)
    heights = height_profile(dyck_word)
    return tuple(position for position in range(1, len(dyck_word) + 1)
                 if heights[position] == 0)


def return_composition(dyck_word: str) -> tuple[int, ...]:
    positions = return_positions(dyck_word)
    previous = 0
    answer = []
    for position in positions:
        require((position - previous) % 2 == 0, (dyck_word, positions))
        answer.append((position - previous) // 2)
        previous = position
    return tuple(answer)


def legal_rotation_amounts(word: str) -> tuple[int, ...]:
    size = len(word)
    require(size > 0 and size % 2 == 0 and word.count("1") == size // 2, word)
    return tuple(amount for amount in range(size)
                 if dyck_bits(rotate_right(word, amount)))


def minimum_cut_positions(word: str) -> tuple[int, ...]:
    size = len(word)
    require(size > 0 and size % 2 == 0 and word.count("1") == size // 2, word)
    heights = height_profile(word)
    minimum = min(heights)
    return tuple(position for position in range(size) if heights[position] == minimum)


def skeleton_multiset(word: str) -> tuple[str, ...]:
    """Legal Dyck rotations, retaining multiplicity but forgetting their phases."""
    return tuple(sorted(rotate_right(word, amount)
                        for amount in legal_rotation_amounts(word)))


def word_record(word: str) -> dict:
    size = len(word)
    legal = legal_rotation_amounts(word)
    cuts = minimum_cut_positions(word)
    require(legal == tuple(sorted((-cut) % size for cut in cuts)),
            (word, legal, cuts))
    rotations = []
    for amount in legal:
        dyck = rotate_right(word, amount)
        composition = return_composition(dyck)
        require(len(composition) == len(legal) and sum(composition) == size // 2,
                (word, amount, dyck, composition))
        rotations.append({"amount": amount, "dyck_word": dyck,
                          "return_composition": list(composition)})
    skeleton = tuple(sorted(row["dyck_word"] for row in rotations))
    require(len(skeleton) == len(legal), word)
    return {
        "word": word,
        "legal_amounts": list(legal),
        "minimum_cut_positions": list(cuts),
        "legal_rotations": rotations,
        "skeleton_multiset": list(skeleton),
    }


def balanced_words(n: int) -> list[str]:
    validate_order(n)
    answer = []
    for ones in itertools.combinations(range(2 * n), n):
        bits = ["0"] * (2 * n)
        for position in ones:
            bits[position] = "1"
        answer.append("".join(bits))
    answer.sort()
    require(len(answer) == math.comb(2 * n, n), n)
    return answer


def dyck_words(n: int) -> list[str]:
    validate_order(n)
    answer = []

    def visit(prefix: str, ones: int, zeros: int, height: int) -> None:
        if len(prefix) == 2 * n:
            require(ones == zeros == n and height == 0, (n, prefix))
            answer.append(prefix)
            return
        if ones < n:
            visit(prefix + "1", ones + 1, zeros, height + 1)
        if zeros < n and height > 0:
            visit(prefix + "0", ones, zeros + 1, height - 1)

    visit("", 0, 0, 0)
    require(len(answer) == math.comb(2 * n, n) // (n + 1), n)
    return answer


def expected_dyck_return_count(n: int, m: int) -> int:
    validate_order(n)
    require(type(m) is int and 1 <= m <= n, (n, m))
    numerator = m * math.comb(2 * n - m - 1, n - m)
    require(numerator % n == 0, (n, m, numerator))
    return numerator // n


def expected_balanced_legal_count(n: int, m: int) -> int:
    validate_order(n)
    require(type(m) is int and 1 <= m <= n, (n, m))
    return 2 * math.comb(2 * n - m - 1, n - m)


def verify_order(n: int) -> dict:
    words = balanced_words(n)
    histogram: Counter[int] = Counter()
    dyck_histogram: Counter[int] = Counter()
    legal_trials = marked_pairs = 0
    digest = hashlib.sha256()
    for word in words:
        record = word_record(word)
        legal = tuple(record["legal_amounts"])
        m = len(legal)
        histogram[m] += 1
        marked_pairs += m
        legal_trials += 2 * n
        rotated = rotate_right(word)
        rotated_record = word_record(rotated)
        require(tuple(rotated_record["skeleton_multiset"]) ==
                tuple(record["skeleton_multiset"]), (n, word, "skeleton changed"))
        require(tuple(rotated_record["legal_amounts"]) ==
                tuple(sorted((amount - 1) % (2 * n) for amount in legal)),
                (n, word, "phase shift"))
        digest_update(digest, record)

    dycks = dyck_words(n)
    for dyck in dycks:
        composition = return_composition(dyck)
        require(sum(composition) == n, (n, dyck, composition))
        dyck_histogram[len(composition)] += 1
    for m in range(1, n + 1):
        expected_a = expected_balanced_legal_count(n, m)
        expected_d = expected_dyck_return_count(n, m)
        require(histogram[m] == expected_a, (n, m, histogram[m], expected_a))
        require(dyck_histogram[m] == expected_d,
                (n, m, dyck_histogram[m], expected_d))
        require(m * histogram[m] == 2 * n * dyck_histogram[m], (n, m))
    catalan = math.comb(2 * n, n) // (n + 1)
    require(sum(histogram.values()) == len(words), n)
    require(marked_pairs == 2 * n * catalan, (n, marked_pairs))
    require(sum(dyck_histogram.values()) == catalan, n)
    return {
        "order": n,
        "balanced_words_checked": len(words),
        "dyck_words_checked": len(dycks),
        "legal_rotation_trials": legal_trials,
        "minimum_cut_legal_phase_checks": len(words),
        "rotation_skeleton_invariance_checks": len(words),
        "rotation_phase_shift_checks": len(words),
        "marked_legal_pairs": marked_pairs,
        "balanced_legal_count_histogram": integer_items(histogram),
        "dyck_return_count_histogram": integer_items(dyck_histogram),
        "marked_pair_identity_checks": n,
        "all_histogram_entries_match_closed_formulas": True,
        "total_balanced_identity": True,
        "total_marked_pair_identity": True,
        "records_sha256": digest.hexdigest(),
    }


def formula_certificate() -> dict:
    rows = []
    for n in range(1, FORMULA_MAX_ORDER + 1):
        central = math.comb(2 * n, n)
        catalan = central // (n + 1)
        total_a = total_d = total_marks = 0
        for m in range(1, n + 1):
            d = expected_dyck_return_count(n, m)
            a = expected_balanced_legal_count(n, m)
            # Equivalent Lagrange forms, compared by integer cross multiplication.
            require(d * n == m * math.comb(2 * n - m - 1, n - m), (n, m))
            require(d * (2 * n - m) == m * math.comb(2 * n - m, n - m), (n, m))
            require(m * a == 2 * n * d, (n, m))
            total_a += a
            total_d += d
            total_marks += m * a
        require(total_a == central and total_d == catalan, n)
        require(total_marks == 2 * n * catalan, n)
        rows.append({
            "order": n,
            "balanced_words": central,
            "dyck_words": catalan,
            "marked_legal_pairs": total_marks,
            "sum_A_equals_central_binomial": True,
            "sum_D_equals_catalan": True,
            "marked_pair_total_equals_2n_Catalan": True,
        })
    return {
        "orders_checked": FORMULA_MAX_ORDER,
        "formula_range": [1, FORMULA_MAX_ORDER],
        "A(n,m)": "2*binomial(2*n-m-1,n-m)",
        "D(n,m)": "m/n*binomial(2*n-m-1,n-m)",
        "marked_pair_identity": "m*A(n,m)=2*n*D(n,m)",
        "mean_legal_phase_count": "2*n/(n+1), as the exact ratio of integer totals",
        "rows": rows,
    }


def main_band_certificate() -> dict:
    rows = []
    digest = hashlib.sha256()
    for n in range(2, FORMULA_MAX_ORDER + 1):
        size = 2 * n
        zero_word = "0" * n + "1" * n
        principal = "1" * n + "0" * n
        for r in range(size):
            word = rotate_right(zero_word, r)
            amount = (n - r) % size
            cut = (n + r) % size
            record = word_record(word)
            require(record["legal_amounts"] == [amount], (n, r, record))
            require(record["minimum_cut_positions"] == [cut], (n, r, record))
            require(record["skeleton_multiset"] == [principal], (n, r, record))
            area = r * n - (r * r) // 4
            digest_update(digest, [n, r, word, amount, cut, principal, area])
        zero_r, full_r, high_r = 0, size - 1, size - 2
        required = [n * n, 0, 1]
        require(len(set(required)) == 3, n)
        rows.append({
            "order": n,
            "principal_band_positions_checked": size,
            "unique_legal_phase_checks": size,
            "common_skeleton": principal,
            "zero": {"r": zero_r, "area": 0, "legal_amount": n,
                     "cut_position": n, "required_partner_value": n * n},
            "full": {"r": full_r, "area": n * n, "legal_amount": (n + 1) % size,
                     "cut_position": (n - 1) % size, "required_partner_value": 0},
            "high_depth_one": {"r": high_r, "area": n * n - 1,
                               "legal_amount": (n + 2) % size,
                               "cut_position": (n - 2) % size,
                               "required_partner_value": 1},
            "required_values_pairwise_distinct": True,
            "skeleton_only_or_rowmotion_invariant_partner_possible": False,
            "phase_sensitive_partner_excluded_by_this_certificate": False,
        })
    return {
        "orders_checked": len(rows),
        "formula_range": [2, FORMULA_MAX_ORDER],
        "positions_checked": sum(row["principal_band_positions_checked"] for row in rows),
        "main_band_word": "z_r=R^r(0^n 1^n)",
        "unique_legal_amount": "a=n-r (mod 2n)",
        "unique_minimum_cut": "c=n+r (mod 2n)",
        "common_skeleton_multiset": "{1^n 0^n}, with multiplicity one",
        "required_values_source": "existing target-free endpoint and unique-longest-string necessity theorem",
        "rows": rows,
        "records_sha256": digest.hexdigest(),
    }


def second_order_records() -> list[dict]:
    return [word_record(word) for word in balanced_words(2)]


def phase_loss_example() -> dict:
    record = word_record("101010")
    require(record["legal_amounts"] == [0, 2, 4], record)
    require(record["skeleton_multiset"] == ["101010"] * 3, record)
    return {
        **record,
        "distinct_skeleton_words": 1,
        "legal_phase_count": 3,
        "skeleton_retains_return_multiplicity_but_not_original_phase": True,
    }


def phase_skeleton_noninjectivity_example() -> dict:
    words = ("111000110100", "110100111000")
    records = [word_record(word) for word in words]
    keys = [(tuple(row["legal_amounts"]), tuple(row["skeleton_multiset"]))
            for row in records]
    require(keys[0] == keys[1] and words[0] != words[1], records)
    require(records[0]["legal_rotations"] != records[1]["legal_rotations"], records)
    return {
        "order": 6,
        "words": list(words),
        "shared_legal_amounts": records[0]["legal_amounts"],
        "shared_skeleton_multiset": records[0]["skeleton_multiset"],
        "marked_rotation_assignments_differ": True,
        "unpaired_phase_skeleton_is_complete_coordinate": False,
        "scope": "one explicit finite counterexample; no arbitrary-order noninjectivity claim is needed",
    }


def build_analysis() -> dict:
    exhaustive = [verify_order(n) for n in range(1, EXHAUSTIVE_MAX_ORDER + 1)]
    formula = formula_certificate()
    band = main_band_certificate()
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
        "second_order_complete_records": second_order_records(),
        "phase_loss_example": phase_loss_example(),
        "phase_skeleton_noninjectivity_example": phase_skeleton_noninjectivity_example(),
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


def verify_witness(path: str | Path = DEFAULT_WITNESS) -> dict:
    raw = json.loads(Path(path).read_text(encoding="utf-8"))
    rebuilt = build_analysis()
    require(raw == rebuilt, "witness differs from deterministic reconstruction")
    return rebuilt["summary"]


def write_new(result: dict, output: Path) -> None:
    if output.exists():
        raise VerificationError(f"refusing to overwrite existing output: {output}")
    text = json.dumps(result, ensure_ascii=False, sort_keys=True,
                      separators=(",", ":")) + "\n"
    output.parent.mkdir(parents=True, exist_ok=True)
    output.write_text(text, encoding="utf-8")
    print(json.dumps({"written": str(output), "bytes": len(text.encode("utf-8")),
                      "sha256": hashlib.sha256(text.encode("utf-8")).hexdigest()},
                     ensure_ascii=False, indent=2))


def main() -> None:
    if not __debug__:
        raise VerificationError("optimized mode is refused; explicit checks must remain active")
    parser = argparse.ArgumentParser(description=__doc__)
    action = parser.add_mutually_exclusive_group(required=True)
    action.add_argument("--output")
    action.add_argument("--verify", nargs="?", const=str(DEFAULT_WITNESS))
    args = parser.parse_args()
    if args.verify is not None:
        print(json.dumps(verify_witness(args.verify), ensure_ascii=False, indent=2))
    else:
        write_new(build_analysis(), Path(args.output))


if __name__ == "__main__":
    main()
