#!/usr/bin/env python3
"""Round 186: Hawkes' area--dinv involution has no direct self-conjugate restriction.

The audit uses only the published numerical theorem, not a reimplementation of
Hawkes' insertion algorithm.  On deficit zero such an involution must send the
central closure of H_n from (area,dinv)=(M-1,1) to (1,M-1).  The unique
self-conjugate Dyck path of area one instead has dinv M-n.  Hence the involution
leaves the centrally closed Type-B locus for every n>=2.  The rational section
of the cited paper gives a flat-middle area-count theorem, not a rational
area--dinv involution or an individual second statistic.

No saved target polynomial is read and no solver is used.  Finite enumerations
only check the arbitrary-order staircase-deletion proof and the two formulas.
"""
from __future__ import annotations

import argparse
import hashlib
import json
import math
import sys
from pathlib import Path

from typeb.core import research
from typeb.coordinates import two_row
from typeb.transport import central_dyck_cell_fold as fold

ROOT = Path(__file__).resolve().parents[3]
DEFAULT_WITNESS = ROOT / "见证" / "运输" / "hawkes-self-conjugate-obstruction.json"
EXHAUSTIVE_TYPE_B_MAX_ORDER = 6
EXHAUSTIVE_TYPE_A_MAX_ORDER = 4
FORMULA_REPLAY_ORDERS = tuple(range(2, 11)) + (20, 50)


class VerificationError(ValueError):
    """A closure, Dyck-statistic, uniqueness, census, or witness check failed."""


def require(condition: bool, message: object) -> None:
    if not condition:
        raise VerificationError(message)


def canonical_bytes(value: object) -> bytes:
    return (json.dumps(value, ensure_ascii=False, sort_keys=True,
                       separators=(",", ":")) + "\n").encode("utf-8")


def validate_order(n: int, minimum: int = 1) -> None:
    require(type(n) is int and n >= minimum, (n, minimum))


def hawkes_M(n: int) -> int:
    """M=binom(2n,2) for a central closure of semilength 2n."""
    validate_order(n)
    return n * (2 * n - 1)


def h_word(n: int) -> str:
    validate_order(n, 2)
    return "N" * (2 * n - 1) + "E"


def b_word(n: int) -> str:
    validate_order(n)
    return "NE" * (n - 1) + "NN"


def staircase(n: int) -> tuple[int, ...]:
    validate_order(n)
    return tuple(range(2 * n - 1, 0, -1))


def punctured_staircase(n: int) -> tuple[int, ...]:
    """Delete the unique diagonal corner (n-1,n-1), in zero-based coordinates."""
    validate_order(n)
    if n == 1:
        return ()
    values = list(staircase(n))
    require(values[n - 1] == n, (n, values))
    values[n - 1] = n - 1
    return fold.validate_partition(values)


def expected_h_vector(n: int) -> list[int]:
    validate_order(n, 2)
    return list(range(2 * n - 1)) + [2 * n - 2]


def expected_b_vector(n: int) -> list[int]:
    validate_order(n)
    values = [0] * (2 * n)
    values[n] = 1
    return values


def closed_form_values(n: int, family: str) -> dict:
    validate_order(n, 2 if family == "H" else 1)
    require(family in ("H", "B"), family)
    M = hawkes_M(n)
    if family == "H":
        return {
            "source_word": h_word(n), "type_b_area": n * n - 1,
            "area_vector": expected_h_vector(n), "gamma": [1],
            "dyck_area": M - 1, "dyck_dinv": 1, "hawkes_deficit": 0,
        }
    return {
        "source_word": b_word(n), "type_b_area": 1,
        "area_vector": expected_b_vector(n),
        "gamma": list(punctured_staircase(n)),
        "dyck_area": 1, "dyck_dinv": M - n, "hawkes_deficit": n - 1,
    }


def closure_record(word: str) -> dict:
    """Transport an actual Type-B path to Hawkes' classical Dyck statistics."""
    record = fold.local_fold_coordinates(word)
    n = len(word) // 2
    M = hawkes_M(n)
    vector = list(record["area_vector"])
    gamma = list(record["gamma"])
    area = sum(vector)
    dinv = record["raw_dinv"]
    deficit = M - area - dinv
    require(deficit == sum(gamma) - dinv, (word, deficit, gamma, dinv))
    require(fold.conjugate_partition(gamma) == tuple(gamma), (word, gamma))
    require(two_row.central_closure(word) == record["central_closure"], word)
    require(two_row.area_vector_type_a(record["central_closure"]) == tuple(vector), word)
    require(two_row.dinv_type_a(vector) == dinv, word)
    return {
        "source_word": word,
        "central_closure": record["central_closure"],
        "area_vector": vector,
        "gamma": gamma,
        "type_b_area": record["area"],
        "dyck_area": area,
        "dyck_dinv": dinv,
        "hawkes_deficit": deficit,
        "mu_length": len(record["mu"]),
        "area_transport_identity": area == 2 * record["area"] + len(record["mu"]) - n,
    }


def family_replay(n: int, family: str) -> dict:
    """Check one closed-form family; this is not the arbitrary-order proof."""
    expected = closed_form_values(n, family)
    actual = closure_record(expected["source_word"])
    for key, value in expected.items():
        require(actual[key] == value, (n, family, key, actual[key], value))
    require(actual["area_transport_identity"], (n, family, actual))
    M = hawkes_M(n)
    actual.update({
        "order": n,
        "M": M,
        "family": family,
        "closed_form_matches": True,
        "required_swapped_area": actual["dyck_dinv"],
        "required_swapped_dinv": actual["dyck_area"],
        "required_swapped_deficit": actual["hawkes_deficit"],
    })
    if family == "H":
        actual.update({
            "required_image_area": 1,
            "required_image_dinv": M - 1,
            "required_image_deficit": 0,
        })
    return actual


def all_dyck_words(semilength: int) -> list[str]:
    validate_order(semilength)
    result: list[str] = []

    def visit(north: int, east: int, prefix: str) -> None:
        if len(prefix) == 2 * semilength:
            result.append(prefix)
            return
        if north < semilength:
            visit(north + 1, east, prefix + "N")
        if east < north:
            visit(north, east + 1, prefix + "E")

    visit(0, 0, "")
    return result


def type_a_word_record(word: str) -> dict:
    require(len(word) % 4 == 0 and len(word) >= 4, word)
    n = len(word) // 4
    M = hawkes_M(n)
    vector = two_row.area_vector_type_a(word)
    gamma = fold.dyck_partition(vector)
    dinv = two_row.dinv_type_a(vector)
    area = sum(vector)
    return {
        "word": word,
        "gamma": gamma,
        "self_conjugate": fold.conjugate_partition(gamma) == gamma,
        "dyck_area": area,
        "dyck_dinv": dinv,
        "hawkes_deficit": M - area - dinv,
    }


def verify_type_b_order(n: int) -> dict:
    """Exhaust central closures from one finite Type-B order."""
    validate_order(n)
    require(n <= EXHAUSTIVE_TYPE_B_MAX_ORDER, n)
    paths = research.enumerate_paths(n)
    records = [closure_record(word) for word in paths]
    M = hawkes_M(n)
    require(len(paths) == math.comb(2 * n, n), n)
    require(len({row["central_closure"] for row in records}) == len(paths), n)
    area_one = [row for row in records if row["dyck_area"] == 1]
    require(len(area_one) == 1, (n, area_one))
    unique = area_one[0]
    require(unique["source_word"] == b_word(n), (n, unique))
    require(unique["dyck_dinv"] == M - n and unique["hawkes_deficit"] == n - 1,
            (n, unique))
    required_count = sum(row["dyck_area"] == 1 and row["dyck_dinv"] == M - 1
                         and row["hawkes_deficit"] == 0 for row in records)
    require(required_count == int(n == 1), (n, required_count))
    if n >= 2:
        source = next(row for row in records if row["source_word"] == h_word(n))
        require((source["dyck_area"], source["dyck_dinv"], source["hawkes_deficit"])
                == (M - 1, 1, 0), (n, source))
    return {
        "order": n,
        "M": M,
        "type_b_paths_checked": len(paths),
        "distinct_central_closures": len(paths),
        "self_conjugate_closures_checked": len(paths),
        "area_one_self_conjugate_count": 1,
        "area_one_source_words": [unique["source_word"]],
        "area_one_central_closures": [unique["central_closure"]],
        "area_one_dinv_values": [unique["dyck_dinv"]],
        "area_one_deficit_values": [unique["hawkes_deficit"]],
        "hawkes_required_area_one_deficit_zero_count": required_count,
        "near_full_H_checked": n >= 2,
        "direct_self_conjugate_restriction_possible": n == 1,
        "saved_target_compared": False,
    }


def verify_type_a_order(n: int) -> dict:
    """Exhaust all classical Dyck words of semilength 2n, not only closures."""
    validate_order(n)
    require(n <= EXHAUSTIVE_TYPE_A_MAX_ORDER, n)
    words = all_dyck_words(2 * n)
    records = [type_a_word_record(word) for word in words]
    M = hawkes_M(n)
    self_conjugate = [row for row in records if row["self_conjugate"]]
    area_one = [row for row in self_conjugate if row["dyck_area"] == 1]
    require(len(words) == math.comb(4 * n, 2 * n) // (2 * n + 1), n)
    require(len(self_conjugate) == math.comb(2 * n, n), n)
    require(len(area_one) == 1, (n, area_one))
    unique = area_one[0]
    expected_word = two_row.central_closure(b_word(n))
    require(unique["word"] == expected_word, (n, unique, expected_word))
    require(unique["gamma"] == punctured_staircase(n), (n, unique))
    require(unique["dyck_dinv"] == M - n and unique["hawkes_deficit"] == n - 1,
            (n, unique))
    required_count = sum(row["dyck_area"] == 1 and row["dyck_dinv"] == M - 1
                         and row["hawkes_deficit"] == 0 for row in self_conjugate)
    require(required_count == int(n == 1), (n, required_count))
    return {
        "order": n,
        "semilength": 2 * n,
        "all_type_a_dyck_words_checked": len(words),
        "self_conjugate_dyck_words_checked": len(self_conjugate),
        "area_one_self_conjugate_count": 1,
        "area_one_word": unique["word"],
        "area_one_gamma": list(unique["gamma"]),
        "area_one_dinv": unique["dyck_dinv"],
        "area_one_deficit": unique["hawkes_deficit"],
        "hawkes_required_area_one_deficit_zero_count": required_count,
        "direct_self_conjugate_restriction_possible": n == 1,
    }


def metadata() -> dict:
    return {
        "round": 186,
        "section": 192,
        "date": "2026-12-07",
        "title": "Hawkes area-dinv involution self-conjugate restriction obstruction",
        "scope": (
            "Only the direct classical-Dyck restriction through the existing central closure / doubled "
            "strict-diagram interface is decided, together with the stated scope of the paper's rational section."
        ),
        "literature": [{
            "authors": "Graham Hawkes",
            "work": "An involution on Dyck paths in the region defc<=min(area,dinv) that interchanges area and dinv",
            "version": "arXiv:2609.21403v4",
            "url": "https://arxiv.org/abs/2609.21403",
            "classical_result_used": (
                "The area-dinv interchanging involution on defc<=min(area,dinv); every deficit-zero path is in its domain."
            ),
            "rational_section_scope": (
                "Section 6.1 proves flatness of fixed-rational-deficit area counts in a middle interval; "
                "it does not construct a rational area-dinv involution or an individual second statistic."
            ),
        }],
        "hawkes_involution_reimplemented": False,
        "target_file_read": False,
        "saved_target_compared": False,
        "solver_used": False,
        "weighted_or_endpoint_patched_variants_scanned": False,
        "third_party_full_text_added_to_repository": False,
        "github_uploaded": False,
        "old_formal_witnesses_modified": False,
    }


def arbitrary_order_theorem() -> dict:
    return {
        "coordinate_identity": (
            "For a Type-B path D, write Sigma(D) for its central closure, a for its Type-A area vector, "
            "gamma=double(mu), M=binom(2n,2), A=sum(a), and J=dinv(a). Then |gamma|=M-A, "
            "Hawkes' deficit is M-A-J=|gamma|-J, and A=2 area_B(D)+len(mu)-n."
        ),
        "near_full_formula": (
            "For every n>=2, H_n=N^(2n-1)E has area vector (0,1,...,2n-2,2n-2), gamma=(1), "
            "(A,J,defc)=(M-1,1,0), and Type-B area n^2-1. Every area-dinv swap therefore forces "
            "its image to have (A,J,defc)=(1,M-1,0)."
        ),
        "unique_area_one": (
            "A self-conjugate Dyck diagram of area one is the maximal staircase (2n-1,...,1) with one "
            "diagonal corner deleted. The diagonal corner is unique, at zero-based (n-1,n-1). "
            "It is realized by the central closure of B_n=(NE)^(n-1)NN, whose area vector has a single 1 "
            "at zero-based index n. Zero-zero pairs and pairs following that 1 give J=binom(2n-1,2)+n-1=M-n."
        ),
        "conclusion": (
            "For every n>=2, the unique self-conjugate area-one path has J=M-n and deficit n-1, not "
            "J=M-1 and deficit zero. Consequently Hawkes' deficit-zero involution cannot preserve the "
            "self-conjugate central-closure locus: its image of Sigma(H_n) is not centrally closed Type B. "
            "More generally no area-dinv swap on the classical deficit-zero locus restricts to such a "
            "self-conjugate area-dinv swap."
        ),
        "direct_restriction_excluded_for_all_n_at_least": 2,
        "finite_enumeration_used_in_proof": False,
        "saved_target_used": False,
        "solver_used": False,
    }


def build_analysis() -> dict:
    finite_b = [verify_type_b_order(n) for n in range(1, EXHAUSTIVE_TYPE_B_MAX_ORDER + 1)]
    finite_a = [verify_type_a_order(n) for n in range(1, EXHAUSTIVE_TYPE_A_MAX_ORDER + 1)]
    families = [family_replay(n, family) for n in FORMULA_REPLAY_ORDERS for family in ("H", "B")]
    require(sum(row["type_b_paths_checked"] for row in finite_b) == 1274, finite_b)
    require(sum(row["all_type_a_dyck_words_checked"] for row in finite_a) == 1578, finite_a)
    require(sum(row["self_conjugate_dyck_words_checked"] for row in finite_a) == 98, finite_a)
    require(len(families) == 2 * len(FORMULA_REPLAY_ORDERS), families)
    require(all(not row["direct_self_conjugate_restriction_possible"]
                for row in finite_b + finite_a if row["order"] >= 2), finite_b + finite_a)
    return {
        "metadata": metadata(),
        "arbitrary_order_theorem": arbitrary_order_theorem(),
        "finite_type_b_verification": finite_b,
        "finite_type_a_verification": finite_a,
        "closed_form_family_replays": families,
        "summary": {
            "direct_self_conjugate_restriction_excluded_for_all_n_at_least": 2,
            "type_b_exhaustive_orders": list(range(1, EXHAUSTIVE_TYPE_B_MAX_ORDER + 1)),
            "type_b_paths_checked_per_order_sum": 1274,
            "type_a_exhaustive_orders": list(range(1, EXHAUSTIVE_TYPE_A_MAX_ORDER + 1)),
            "type_a_dyck_words_checked_per_order_sum": 1578,
            "type_a_self_conjugate_words_checked_per_order_sum": 98,
            "closed_form_family_replay_orders": list(FORMULA_REPLAY_ORDERS),
            "closed_form_family_records": len(families),
            "rational_area_dinv_involution_constructed_by_cited_section": False,
            "saved_target_coefficients_used": False,
            "solver_used": False,
            "natural_area_partner_constructed": False,
            "actual_individual_second_exponent_identified": False,
            "arbitrary_order_saved_target_proved": False,
            "complete_target_decomposition_constructed": False,
            "original_problem_solved": False,
        },
        "evidence_boundary": {
            "arbitrary_order": (
                "The obstruction follows from the published numerical swap, uniqueness of the punctured "
                "staircase, and two explicit dinv computations. Finite enumeration is not part of the proof."
            ),
            "scope": (
                "Only direct restriction through the existing self-conjugate central closure is excluded. "
                "No claim covers a new folding or projection of Hawkes' output, a modified involution, other "
                "embeddings, all nonlinear interfaces, or future independent constructions."
            ),
            "rational_scope": (
                "The cited rational section is a numerical flat-middle statement, not evidence for a Type-B "
                "individual second exponent. No rational interface is asserted to exist or not to exist in general."
            ),
            "original_problem": (
                "No natural area partner, individual second exponent, saved-target decomposition, or global "
                "q,t-symmetry mechanism is constructed. The original problem remains unsolved."
            ),
        },
    }


def write_new(result: dict, output: Path) -> None:
    require(not output.exists(), f"refuse to overwrite {output}")
    output.parent.mkdir(parents=True, exist_ok=True)
    output.write_bytes(canonical_bytes(result))


def verify_witness(path: Path = DEFAULT_WITNESS) -> dict:
    raw = path.read_bytes()
    saved = json.loads(raw)
    require(raw == canonical_bytes(saved), "noncanonical witness bytes")
    rebuilt = build_analysis()
    require(saved == rebuilt, "field mismatch between saved and rebuilt witness")
    require(raw == canonical_bytes(rebuilt), "byte mismatch after rebuild")
    return saved


def main() -> None:
    parser = argparse.ArgumentParser()
    parser.add_argument("--verify", action="store_true")
    parser.add_argument("--witness", type=Path, default=DEFAULT_WITNESS)
    parser.add_argument("--output", type=Path)
    args = parser.parse_args()
    if not __debug__:
        print("optimized mode is refused by the main witness entry point", file=sys.stderr)
        raise SystemExit(2)
    if args.output is not None:
        require(not args.verify, "--output and --verify are mutually exclusive")
        result = build_analysis()
        write_new(result, args.output)
        print(json.dumps({
            "status": "written", "bytes": args.output.stat().st_size,
            "sha256": hashlib.sha256(args.output.read_bytes()).hexdigest(),
            "summary": result["summary"],
        }, ensure_ascii=False, sort_keys=True, indent=2))
        return
    require(args.verify, "use --verify or an explicit new --output path")
    result = verify_witness(args.witness)
    raw = args.witness.read_bytes()
    print(json.dumps({
        "status": "ok", "round": 186, "bytes": len(raw),
        "sha256": hashlib.sha256(raw).hexdigest(), "summary": result["summary"],
    }, ensure_ascii=False, sort_keys=True, indent=2))


if __name__ == "__main__":
    main()
