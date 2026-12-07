#!/usr/bin/env python3
"""Round 179: arbitrary-order obstruction in Mamede's literal inverse formula.

The forward map, positive-cycle order, and literal g rules are reconstructed from
Mamede.  A fixed-point embedding proves failure for every order n>=7.  A separate
finite NN->NC->NN census determines the first and unique order-seven round-trip
failure.  No inverse repair, partner statistic, saved target, or solver is used.
"""
from __future__ import annotations

import argparse
import hashlib
import json
import sys
from pathlib import Path

from typeb.transport import kreweras_dual_area as kd
from typeb.transport import mamede_rank_one_area as rank1
from typeb.transport import mamede_rank_three_area as previous

ROOT = Path(__file__).resolve().parents[3]
DEFAULT_WITNESS = ROOT / "见证" / "运输" / "mamede-literal-inverse-obstruction.json"
EXHAUSTIVE_MAX_ORDER = 7
FAMILY_REPLAY_ORDERS = (7, 8, 50)


class VerificationError(ValueError):
    """A literal inverse, forward replay, census, or witness check failed."""


def require(condition: bool, message: object) -> None:
    if not condition:
        raise VerificationError(message)


def canonical_bytes(value: object) -> bytes:
    return (json.dumps(value, ensure_ascii=False, sort_keys=True,
                       separators=(",", ":")) + "\n").encode("utf-8")


def embedded_antichain(n: int) -> previous.Antichain:
    rank1.validate_order(n)
    require(n >= 7, n)
    return (
        ("sum", 4, 3), ("difference", 5, 1),
        ("difference", 6, 2), ("difference", 7, 3),
    )


def embedded_permutation(n: int) -> tuple[int, ...]:
    require(type(n) is int and n >= 7, n)
    return (5, 3, 4, 2, 1, -7, -6) + tuple(range(8, n + 1))


def literal_index_data(roots: previous.Antichain) -> dict:
    """Trace Theorem 3.4 literally, stopping before an illegal root is made."""
    gamma_d = [root for root in roots if root[0] == "sum"]
    gamma = [root for root in roots if root[0] != "sum"]
    require(tuple(gamma_d + gamma) == tuple(roots), ("double-root prefix", roots))
    gamma_bar = list(gamma)
    if gamma_bar and previous.first_index(gamma_bar[0]) == 1:
        gamma_bar.pop(0)
    gamma_prime = []
    gamma_d_prime = []
    while gamma_bar:
        alpha_i = gamma_bar[0]
        alpha_support = set(previous.support(alpha_i))
        eligible = [root for root in gamma_d if root not in gamma_d_prime
                    and alpha_support <= set(range(2, previous.last_double_index(root) + 1))]
        if eligible:
            alpha_j = eligible[-1]
            contained = [root for root in gamma_bar
                         if set(previous.support(root)) <= alpha_support]
            require(contained, (roots, alpha_i))
            selected = contained[-1]
            gamma_prime.append(selected)
            gamma_d_prime.append(alpha_j)
            gamma_bar.remove(selected)
        else:
            gamma_bar.pop(0)
    t_values = sorted(
        [previous.last_double_index(root) for root in gamma_d if root not in gamma_d_prime]
        + [previous.last_index(root) for root in gamma_prime], reverse=True)
    firsts = sorted(previous.first_index(root) for root in gamma)
    lasts = sorted([previous.last_index(root) for root in gamma if root not in gamma_prime]
                   + [previous.last_index(root) for root in gamma_d]
                   + [previous.last_double_index(root) for root in gamma_d_prime])
    require(len(t_values) == len(gamma_d), (roots, t_values))
    require(len(firsts) == len(gamma) and len(lasts) == len(roots),
            (roots, firsts, lasts))
    pairs = list(zip(t_values, lasts[:len(t_values)]))
    return {
        "gamma_d": [rank1.root_label(root) for root in gamma_d],
        "gamma": [rank1.root_label(root) for root in gamma],
        "gamma_prime": [rank1.root_label(root) for root in gamma_prime],
        "gamma_d_prime": [rank1.root_label(root) for root in gamma_d_prime],
        "T_descending": t_values,
        "F_st_ascending": firsts,
        "L_st_ascending": lasts,
        "sum_root_pairs_t_l": [list(pair) for pair in pairs],
        "invalid_pairs_t_must_be_less_than_l": [list(pair) for pair in pairs if pair[0] >= pair[1]],
    }


def embedded_family_replay(n: int) -> dict:
    """Replay the closed family at one order; the proof itself is symbolic."""
    alpha = embedded_antichain(n)
    image = previous.mamede_general(n, alpha)
    expected_image = (
        ("sum", 7, 6), ("difference", 3, 2),
        ("difference", 5, 1), ("difference", 4, 3),
    )
    require(image == expected_image, (n, image))
    w = previous.product_roots(n, image)
    require(w == embedded_permutation(n), (n, w))
    require(kd.is_noncrossing(w) and kd.reflection_length(w) == 4, (n, w))
    roots = previous.canonical_nc_roots(w)
    expected_roots = (
        ("sum", 7, 6), ("difference", 5, 1),
        ("difference", 3, 2), ("difference", 4, 3),
    )
    require(roots == expected_roots, (n, roots))
    trace = literal_index_data(roots)
    require(trace["T_descending"] == [4], trace)
    require(trace["F_st_ascending"] == [2, 3, 4], trace)
    require(trace["L_st_ascending"] == [3, 5, 6, 7], trace)
    require(trace["sum_root_pairs_t_l"] == [[4, 3]], trace)
    require(trace["invalid_pairs_t_must_be_less_than_l"] == [[4, 3]], trace)
    require(rank1.transported_area(w) == previous.antichain_area(alpha) == 33, (n, alpha, w))
    try:
        previous.mamede_inverse_from_nc(w)
    except previous.VerificationError as exc:
        require(exc.args == ((4, 3),), (n, exc.args))
    else:
        raise VerificationError((n, "literal inverse unexpectedly returned"))
    return {
        "order": n,
        "rank": 4,
        "input": [rank1.root_label(root) for root in alpha],
        "forward_output": [rank1.root_label(root) for root in image],
        "w": list(w),
        "fixed_points_added": list(range(8, n + 1)),
        "canonical_positive_cycle_roots": [rank1.root_label(root) for root in roots],
        "literal_trace": trace,
        "forward_image_is_nc": True,
        "input_area_sum": 33,
        "output_area": 33,
        "literal_g_rejected_before_a_positive_root_exists": True,
    }


def verify_roundtrip_order(n: int) -> dict:
    """Finite NN->NC->NN census; this is not the arbitrary-order proof."""
    require(type(n) is int and 1 <= n <= EXHAUSTIVE_MAX_ORDER, n)
    images = set()
    successes = 0
    failures = []
    rank_counts = []
    for rank in range(n + 1):
        antichains = previous.antichains_of_rank(n, rank)
        rank_counts.append([rank, len(antichains)])
        for alpha in antichains:
            image = previous.mamede_general(n, alpha) if alpha else ()
            w = previous.product_roots(n, image) if image else kd.identity(n)
            require(kd.is_noncrossing(w) and kd.reflection_length(w) == rank,
                    (n, alpha, image, w))
            require(w not in images, (n, "duplicate forward image", alpha, w))
            images.add(w)
            try:
                recovered = previous.mamede_inverse_from_nc(w)
            except previous.VerificationError as exc:
                require(n == 7 and w == embedded_permutation(7)
                        and exc.args == ((4, 3),), (n, alpha, w, exc.args))
                failures.append({
                    "rank": rank,
                    "input": [rank1.root_label(root) for root in alpha],
                    "w": list(w),
                    "invalid_pair": [4, 3],
                })
                continue
            require(recovered == alpha, (n, alpha, w, recovered))
            recovered_image = previous.mamede_general(n, recovered) if recovered else ()
            require(recovered_image == image, (n, alpha, recovered, image, recovered_image))
            successes += 1
    total = previous.choose(2 * n, n)
    require(len(images) == successes + len(failures) == total,
            (n, len(images), successes, failures, total))
    require(len(failures) == (1 if n == 7 else 0), (n, failures))
    return {
        "order": n,
        "nn_antichains_checked": total,
        "nc_images_checked": total,
        "distinct_nc_images": len(images),
        "rank_antichain_counts": rank_counts,
        "successful_literal_roundtrips": successes,
        "invalid_literal_inverse_outputs": len(failures),
        "failures": failures,
    }


def metadata() -> dict:
    return {
        "round": 179,
        "date": "2026-12-07",
        "literature": {
            "author": "Ricardo Mamede",
            "formal_version": "A bijection between noncrossing and nonnesting partitions of types A and B, FPSAC 2009, Theorem 3.4",
            "formal_url": "https://dmtcs.episciences.org/2686",
            "extended_version": "A bijection between noncrossing and nonnesting partitions of types A, B and C, 2011, Theorem 4.12",
            "extended_url": "https://cdm.ucalgary.ca/article/view/62092/46719",
            "scope": "Both versions retain the same positive-transposition ordering and literal index formula.",
        },
        "target_file_read": False,
        "saved_target_compared": False,
        "solver_used": False,
        "github_uploaded": False,
        "old_formal_witnesses_modified": False,
    }


def arbitrary_order_theorem() -> dict:
    return {
        "statement": (
            "For every integer n>=7, the fixed-point embedding of the order-seven four-root example "
            "makes Mamede's literal g formula request the non-root pair (t_1,l_1)=(4,3).  Hence the "
            "literal formula is not a well-defined inverse algorithm on NC(B_n) for any n>=7."
        ),
        "fixed_point_embedding": (
            "w_n=(5,3,4,2,1,-7,-6,8,9,...,n).  The added points are fixed and contribute no positive-cycle "
            "transposition; all supports, links, Gamma sets, T, F_st, and L_st are independent of n."
        ),
        "invalid_first_output": (
            "The formula would require 2r_1+...+2r_4+r_5+...+r_3, with an empty terminal interval; "
            "equivalently sum_root(4,3) violates t<l."
        ),
        "proved_without_finite_enumeration": True,
        "literal_inverse_is_well_defined_for_every_order": False,
        "inverse_repair_constructed": False,
        "mamede_forward_bijection_refuted": False,
        "round_178_area_theorem_refuted": False,
        "scope": (
            "This refutes direct arbitrary-order use of the printed literal g formula under the stated "
            "positive-cycle interface.  It does not refute the existence of the NN-NC bijection, its "
            "triple preservation, or the independent round-178 area proof."
        ),
    }


def build_analysis() -> dict:
    orders = [verify_roundtrip_order(n) for n in range(1, EXHAUSTIVE_MAX_ORDER + 1)]
    family = [embedded_family_replay(n) for n in FAMILY_REPLAY_ORDERS]
    total = sum(row["nn_antichains_checked"] for row in orders)
    failures = sum(row["invalid_literal_inverse_outputs"] for row in orders)
    require(total == 4706 and failures == 1, (total, failures))
    require(orders[-1]["failures"][0]["w"] == list(embedded_permutation(7)), orders[-1])
    return {
        "metadata": metadata(),
        "arbitrary_order_theorem": arbitrary_order_theorem(),
        "fixed_point_family_replays": family,
        "finite_roundtrip_census": orders,
        "summary": {
            "arbitrary_order_failure_proved_for_all_n_at_least": 7,
            "finite_exhaustive_order_range": [1, EXHAUSTIVE_MAX_ORDER],
            "nn_antichains_checked": total,
            "nc_images_checked": total,
            "distinct_nc_images_checked": total,
            "successful_literal_roundtrips": total - failures,
            "invalid_literal_inverse_outputs": failures,
            "first_roundtrip_failure_order": 7,
            "order_seven_roundtrip_failures": 1,
            "family_formula_replay_orders": list(FAMILY_REPLAY_ORDERS),
            "literal_inverse_interface_adjudicated_negatively": True,
            "literal_inverse_repair_constructed": False,
            "area_counterexample": False,
            "mamede_forward_bijection_refuted": False,
            "saved_target_coefficients_used": False,
            "natural_area_partner_constructed": False,
            "actual_individual_second_exponent_identified": False,
            "arbitrary_order_saved_target_proved": False,
            "complete_target_decomposition_constructed": False,
            "original_problem_solved": False,
        },
        "evidence_boundary": {
            "arbitrary_order": (
                "The fixed-point extension proves failure at every n>=7 without enumeration.  The replay "
                "at orders 7, 8, and 50 only checks the displayed closed formulas."
            ),
            "finite_computation": (
                "The census covers all 4706 NN antichains of orders 1 through 7, including rank zero.  "
                "It checks NC rank, distinct forward images, and literal inverse round-trip.  It proves "
                "the first round-trip failure occurs at order 7 and is unique among order-seven NN inputs.  "
                "It is not a fresh complete signed-permutation NC census and is not the arbitrary-order proof."
            ),
            "older_results": (
                "Round 178 remains unchanged and its area proof never used the inverse.  The round-177 "
                "inverse-based rank-three area route is no longer needed for the conclusion, which is "
                "unconditionally subsumed by round 178; no rank-three counterexample is claimed here."
            ),
            "not_a_repair": (
                "Alternative root orders or local repairs are not promoted to a general inverse.  No new "
                "bijection, area statistic, second exponent, or target decomposition is constructed."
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
        "status": "ok", "round": 179, "bytes": len(raw),
        "sha256": hashlib.sha256(raw).hexdigest(), "summary": result["summary"],
    }, ensure_ascii=False, sort_keys=True, indent=2))


if __name__ == "__main__":
    main()
