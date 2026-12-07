#!/usr/bin/env python3
"""Round 181: locate the printed inverse-proof assertion hit by the witness.

The coordinate orientation is audited against Mamede's own root identity.  The
order-seven NC witness is then evaluated as a formal simple-root expression,
without calling sum_root on an illegal pair.  Its first printed output is 2e4,
not a positive root.  Trailing fixed points lift this proof-gap certificate to
every n>=7.  The forward bijection and round-178 area theorem are not refuted.
No inverse repair, saved target, or solver is used.
"""
from __future__ import annotations

import argparse
import hashlib
import json
import sys
from pathlib import Path

from typeb.transport import mamede_rank_one_area as rank1
from typeb.transport import mamede_rank_three_area as previous
from typeb.transport import mamede_literal_inverse_obstruction as obstacle

ROOT = Path(__file__).resolve().parents[3]
DEFAULT_WITNESS = ROOT / "见证" / "运输" / "mamede-source-assertion-audit.json"
FAMILY_REPLAY_ORDERS = (7, 8, 50)


class VerificationError(ValueError):
    """A source orientation, formal root expression, or witness check failed."""


def require(condition: bool, message: object) -> None:
    if not condition:
        raise VerificationError(message)


def canonical_bytes(value: object) -> bytes:
    return (json.dumps(value, ensure_ascii=False, sort_keys=True,
                       separators=(",", ":")) + "\n").encode("utf-8")


def formal_sum_coordinates(n: int, t: int, last: int) -> tuple[int, ...]:
    """Evaluate 2r1+...+2r_t+r_(t+1)+...+r_last, including t>=last.

    When t>=last the terminal interval is empty.  This function deliberately
    does not call sum_root, whose domain correctly requires t<last.
    """
    require(type(n) is int and n >= 1, n)
    require(type(t) is int and type(last) is int and 1 <= t <= n and 1 <= last <= n,
            (n, t, last))
    return tuple(2 if k + 1 <= t else 1 if t < k + 1 <= last else 0
                 for k in range(n))


def sparse(values: tuple[int, ...]) -> list[list[int]]:
    return [[index + 1, value] for index, value in enumerate(values) if value]


def positive_root_label(n: int, vector: tuple[int, ...]) -> str | None:
    for root in rank1.positive_roots(n):
        if rank1.root_vector(n, root) == vector:
            return rank1.root_label(root)
    return None


def family_replay(n: int) -> dict:
    require(type(n) is int and n >= 7, n)
    old = obstacle.embedded_family_replay(n)
    w = obstacle.embedded_permutation(n)
    roots = previous.canonical_nc_roots(w)
    trace = obstacle.literal_index_data(roots)
    require(trace == old["literal_trace"], (n, trace, old["literal_trace"]))
    require(trace["sum_root_pairs_t_l"] == [[4, 3]], (n, trace))

    coordinates = formal_sum_coordinates(n, 4, 3)
    vector = rank1.coordinate_vector(n, coordinates)
    expected_vector = tuple(2 if index == 3 else 0 for index in range(n))
    require(vector == expected_vector, (n, vector))
    require(positive_root_label(n, vector) is None, (n, vector))
    require(sum(abs(value) for value in vector) == 2, (n, vector))

    firsts = trace["F_st_ascending"]
    lasts = trace["L_st_ascending"]
    double_count = len(trace["T_descending"])
    remaining = tuple(previous.interval_root(first, last)
                      for first, last in zip(firsts, lasts[double_count:]))
    require(tuple(rank1.root_label(root) for root in remaining)
            == ("e5-e1", "e6-e2", "e7-e3"), (n, remaining))
    require(rank1.transported_area(w) == previous.antichain_area(
        obstacle.embedded_antichain(n)) == 33, (n, w))

    # A coordinate swap would locally recover e4+e3, but is not the printed rule.
    swapped = previous.sum_root(3, 4)
    require(swapped == ("sum", 4, 3), (n, swapped))
    return {
        "order": n,
        "rank": 4,
        "input": old["input"],
        "forward_output": old["forward_output"],
        "w": list(w),
        "fixed_points_added": list(range(8, n + 1)),
        "forward_image_is_nc": True,
        "input_area_sum": 33,
        "output_area": 33,
        "nontrivial_positive_cycles": ["(1,5)", "(2,3,4)", "(6,-7)"],
        "canonical_positive_cycle_roots": old["canonical_positive_cycle_roots"],
        "literal_trace": trace,
        "printed_pair_t_1_l_1": [4, 3],
        "intended_positive_sum_inequality_t_1_less_than_l_1": False,
        "printed_first_sum_expression": {
            "written_prefix_end_t_1": 4,
            "written_terminal_interval_start_and_end": [5, 3],
            "terminal_interval_is_empty": True,
            "simple_root_coordinates": list(coordinates),
            "nonzero_simple_root_coordinates": sparse(coordinates),
            "euclidean_vector": list(vector),
            "nonzero_euclidean_coordinates": sparse(vector),
            "formal_value": "2e4",
            "positive_root_label": None,
            "is_positive_root": False,
        },
        "remaining_printed_output_roots": [rank1.root_label(root) for root in remaining],
        "printed_output_is_a_positive_root_antichain": False,
        "contradicts_printed_antichain_assertion": True,
        "local_coordinate_swap_would_give": "e4+e3",
        "local_coordinate_swap_is_a_printed_rule": False,
        "general_coordinate_swap_repair_proved": False,
    }


def metadata() -> dict:
    return {
        "round": 181,
        "date": "2026-12-07",
        "literature": {
            "author": "Ricardo Mamede",
            "formal_version": (
                "A bijection between noncrossing and nonnesting partitions of types A and B, "
                "FPSAC 2009, Theorem 3.4"
            ),
            "formal_url": "https://dmtcs.episciences.org/2686",
            "formal_source_url": "https://arxiv.org/e-print/0810.1422",
            "extended_version": (
                "A bijection between noncrossing and nonnesting partitions of types A, B and C, "
                "2011, Theorem 4.12, pages 86-87"
            ),
            "extended_url": "https://cdm.ucalgary.ca/article/view/62092/46719",
            "versions_directly_compared": 2,
            "shared_scope": (
                "Both versions define T in descending order and L_st in ascending order, pair t_i "
                "with l_i, and assign the doubled simple-root prefix using t_i before l_i."
            ),
        },
        "targeted_public_correction_search": {
            "performed_on": "2026-12-07",
            "formal_correction_for_this_inverse_construction_located": False,
            "scope": (
                "Targeted title, author, arXiv, erratum, corrigendum, and correction searches only. "
                "Not locating a correction is not a proof that none exists."
            ),
        },
        "target_file_read": False,
        "saved_target_compared": False,
        "solver_used": False,
        "github_uploaded": False,
        "old_formal_witnesses_modified": False,
    }


def coordinate_orientation_audit() -> dict:
    return {
        "root_convention": "r_1=e_1 and r_i=e_i-e_(i-1) for i>=2",
        "paper_positive_sum_identity": (
            "For i>j, e_i+e_j=2r_1+...+2r_j+r_(j+1)+...+r_i; hence the doubled-prefix "
            "coordinate is the smaller Euclidean subscript."
        ),
        "paper_output_order": (
            "The first r printed outputs use t_i as the doubled-prefix endpoint and l_i as the "
            "terminal endpoint, paired from descending T and ascending L_st."
        ),
        "code_output_order_matches_paper": True,
        "previous_rounds_transposed_t_and_l": False,
        "coordinate_transposition_explains_round_179_failure": False,
        "rounds_179_and_180_require_correction_for_this_reason": False,
        "local_swap_observation": (
            "Replacing (4,3) by (3,4) in this single example would give e4+e3, but that is an "
            "additional unprinted rule. It is not attributed to Mamede and is not promoted to a "
            "general repair."
        ),
        "editorial_inequality_note": {
            "F_st_defines_only": "f_(r+1),...,f_k",
            "printed_first_inequality_uses": "f_i<l_i for i=1,...,r",
            "natural_sum_root_reading_would_require": "t_i<l_i",
            "used_to_establish_the_counterexample": False,
            "scope": (
                "This is a separate possible typo in an inequality. The counterexample uses the "
                "explicit root formula and the explicit final antichain assertion, not a preferred "
                "repair of that typo."
            ),
        },
    }


def arbitrary_order_theorem() -> dict:
    return {
        "statement": (
            "For every integer n>=7, w_n=(5,3,4,2,1,-7,-6,8,...,n) is an NC(B_n) element for "
            "which the printed inverse construction gives T={4}, F_st={2,3,4}, and "
            "L_st={3,5,6,7}. Its first sum-root expression has (t_1,l_1)=(4,3), an empty "
            "terminal interval, and formal value 2r_1+2r_2+2r_3+2r_4=2e4. This is not a positive "
            "root, so the printed assertion that the construction outputs a root-poset antichain "
            "fails for this valid input."
        ),
        "source_assertion_counterexample": True,
        "fixed_point_embedding": (
            "Every added point is a positive singleton cycle. It adds no reflection or root and "
            "leaves the positive-cycle word, supports, Gamma sets, T, F_st, L_st, and the formal "
            "output expression unchanged. Thus the proof is symbolic and valid for every n>=7."
        ),
        "proved_without_finite_enumeration": True,
        "coordinate_transposition_of_previous_implementation_detected": False,
        "printed_inverse_proof_gap_located": True,
        "inverse_repair_constructed": False,
        "mamede_forward_bijection_refuted": False,
        "round_178_area_theorem_refuted": False,
        "scope": (
            "The counterexample concerns the printed inverse proof under its explicit root and "
            "ordering rules. It does not exhibit two NN inputs with the same forward image, an NN "
            "input outside NC, or a failed forward round-trip by a corrected inverse. Consequently "
            "it does not refute the forward bijection statement, triple preservation, or the "
            "independent round-178 area proof."
        ),
    }


def build_analysis() -> dict:
    family = [family_replay(n) for n in FAMILY_REPLAY_ORDERS]
    require(all(row["printed_first_sum_expression"]["formal_value"] == "2e4" for row in family),
            family)
    require(all(not row["printed_first_sum_expression"]["is_positive_root"] for row in family),
            family)
    require(all(row["contradicts_printed_antichain_assertion"] for row in family), family)
    return {
        "metadata": metadata(),
        "coordinate_orientation_audit": coordinate_orientation_audit(),
        "arbitrary_order_theorem": arbitrary_order_theorem(),
        "fixed_point_family_replays": family,
        "summary": {
            "source_assertion_counterexample_proved_for_all_n_at_least": 7,
            "source_versions_directly_compared": 2,
            "family_formula_replay_orders": list(FAMILY_REPLAY_ORDERS),
            "printed_pair_t_l": [4, 3],
            "printed_first_formal_value": "2e4",
            "printed_first_expression_is_positive_root": False,
            "coordinate_transposition_of_previous_rounds_detected": False,
            "rounds_179_180_require_correction_for_coordinate_orientation": False,
            "printed_inverse_proof_gap_located": True,
            "formal_correction_located_in_targeted_search": False,
            "inverse_repair_constructed": False,
            "area_counterexample": False,
            "mamede_forward_bijection_refuted": False,
            "round_178_area_theorem_refuted": False,
            "saved_target_coefficients_used": False,
            "natural_area_partner_constructed": False,
            "actual_individual_second_exponent_identified": False,
            "arbitrary_order_saved_target_proved": False,
            "complete_target_decomposition_constructed": False,
            "original_problem_solved": False,
        },
        "evidence_boundary": {
            "arbitrary_order": (
                "The fixed-point functoriality lemma proves the assertion-level counterexample for "
                "every n>=7. Replays at orders 7, 8, and 50 only check the displayed closed formulas."
            ),
            "source_search": (
                "The 2009 conference and 2011 extended versions were directly compared at the relevant "
                "construction. The targeted public search did not locate a formal correction, but this "
                "negative search result is not an exhaustive bibliographic theorem."
            ),
            "older_results": (
                "Rounds 179 and 180 used the same coordinate direction as the source and require no "
                "correction on that ground. Round 178 remains unchanged because its area proof never "
                "used the inverse."
            ),
            "not_a_forward_counterexample": (
                "A defective printed inverse argument is logically distinct from non-bijectivity of the "
                "forward map. No area, NC-membership, forward-collision, or triple-preservation "
                "counterexample is claimed."
            ),
            "not_a_repair": (
                "No coordinate swap, sorting rule, or alternative inverse is promoted. No natural area "
                "partner, individual second exponent, saved-target theorem, or complete target "
                "decomposition is constructed."
            ),
            "original_problem_solved": False,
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
        "status": "ok", "round": 181, "bytes": len(raw),
        "sha256": hashlib.sha256(raw).hexdigest(), "summary": result["summary"],
    }, ensure_ascii=False, sort_keys=True, indent=2))


if __name__ == "__main__":
    main()
