#!/usr/bin/env python3
"""Round 67: defect-preserving string edges and cross-chain rewiring.

For any integer defect d(mu), put s_d(mu)=|mu|-2d(mu).  A one-cell chain
with endpoint sizes v,e realizes a target SL2-string iff d is constantly
(v+e-n^2)/2 on the chain.  Thus a target-string edge must preserve d; constancy
of area+s alone is insufficient without the endpoint-swap equation.

For the simple correction, write r=mu_2+mu_4+..., w=2n-1-mu_1 and
d=min(r,w).  A first-part cover preserves d iff w>r.  A nonfirst odd-position
cover always preserves d.  An even-position cover preserves d iff r>=w.
All nonfirst covers are cross-chain edges between Round-66 first-part chains.

On a chain of length L and high-area defect R, the simple defects are
min(R,L-1-k).  Exactly max(L-R-1,0) original edges preserve d.  If the chain
enters the high area, only |tau|-R of its |tau| post-high vertices remain at
the high defect R; the last R vertices have defects R-1,...,0.

No complete target decomposition or new natural partner is claimed.  The
build and verifier read no saved target and call no solver.  Finite enumeration
only regresses formulas whose arbitrary-order proofs are in Section 73.
"""

from __future__ import annotations

import argparse
import collections
import hashlib
import json
from pathlib import Path

from typeb.rowmotion import boundary_correction_obstruction as bco
from typeb.rowmotion import endpoint_length_obstruction as elo
from typeb.rowmotion import global_first_part_chains as gfc
from typeb.rowmotion import global_strict_partition as gsp
from typeb.rowmotion import high_area_alternating as haa

Partition = tuple[int, ...]
KINDS = ("first_part", "odd_position", "even_position")


class VerificationError(ValueError):
    """A cover, defect, chain, endpoint, or witness check failed."""


def require(condition: bool, message: object) -> None:
    if not condition:
        raise VerificationError(message)


def validate_order(n: int) -> None:
    require(type(n) is int and n >= 1, n)


def validate_fitted(n: int, partition: Partition) -> None:
    validate_order(n)
    haa.validate_partition(partition, strict=True)
    require(elo.shifted_cells(partition) <= gsp.transformed_triangle(n),
            (n, partition, "partition does not fit delta_n"))


def defect_parameters(n: int, partition: Partition) -> dict[str, int]:
    """Return r,w and both the raw and simple size defects."""
    validate_fitted(n, partition)
    r = sum(partition[1::2])
    w = 2 * n - 1 - (partition[0] if partition else 0)
    simple = min(r, w)
    size = sum(partition)
    require(0 <= w <= 2 * n - 1 and 0 <= r, (n, partition, r, w))
    require(size - 2 * r == haa.alternating_sum(partition),
            (n, partition, "raw size-defect identity"))
    require(simple == r - bco.simple_correction(n, partition),
            (n, partition, "simple defect"))
    require(size - 2 * simple ==
            bco.corrected_statistic(n, partition, "simple"),
            (n, partition, "simple statistic"))
    return {
        "size": size,
        "r": r,
        "w": w,
        "raw_defect": r,
        "simple_defect": simple,
        "raw_statistic": size - 2 * r,
        "simple_statistic": size - 2 * simple,
    }


def one_cell_covers(n: int, partition: Partition) -> list[Partition]:
    """Generate all fitted strict partitions obtained by adding one cell."""
    validate_fitted(n, partition)
    out = []
    for index in range(len(partition) + 1):
        if index == len(partition):
            if partition and partition[-1] == 1:
                continue
            child = partition + (1,)
        else:
            if index and partition[index - 1] <= partition[index] + 1:
                continue
            changed = list(partition)
            changed[index] += 1
            child = tuple(changed)
        if len(child) > n:
            continue
        if any(child[row] > 2 * n - 1 - 2 * row
               for row in range(len(child))):
            continue
        validate_fitted(n, child)
        added = elo.shifted_cells(child) - elo.shifted_cells(partition)
        old_part = partition[index] if index < len(partition) else 0
        require(added == {(index, index + old_part)},
                (n, partition, child, "one shifted cell"))
        out.append(child)
    return out


def cover_kind(n: int, parent: Partition, child: Partition) -> dict:
    """Classify a one-cell cover by its changed one-based row parity."""
    validate_fitted(n, parent)
    validate_fitted(n, child)
    require(child in one_cell_covers(n, parent), (n, parent, child, "not a cover"))
    changed = [index for index in range(len(child))
               if index >= len(parent) or parent[index] != child[index]]
    require(len(changed) == 1, (n, parent, child, changed))
    index = changed[0]
    if index == 0:
        kind = "first_part"
    elif index % 2 == 0:
        kind = "odd_position"
    else:
        kind = "even_position"
    return {
        "kind": kind,
        "changed_zero_based_row": index,
        "changed_one_based_position": index + 1,
        "crosses_round66_chains": index != 0,
    }


def simple_transition(n: int, parent: Partition, child: Partition) -> dict:
    """Replay the exact defect transition on one saturated cover."""
    location = cover_kind(n, parent, child)
    before = defect_parameters(n, parent)
    after = defect_parameters(n, child)
    kind = location["kind"]
    r, w, d = before["r"], before["w"], before["simple_defect"]
    rr = after["r"]
    ww = after["w"]
    dd = after["simple_defect"]
    if kind == "first_part":
        require(rr == r and ww == w - 1, (n, parent, child, "first-part parameters"))
        expected_same = w > r
        expected_delta = 0 if expected_same else -1
    elif kind == "odd_position":
        require(rr == r and ww == w, (n, parent, child, "odd-position parameters"))
        expected_same = True
        expected_delta = 0
    else:
        require(rr == r + 1 and ww == w,
                (n, parent, child, "even-position parameters"))
        expected_same = r >= w
        expected_delta = 0 if expected_same else 1
    same = dd == d
    require(same == expected_same, (n, parent, child, "same-defect criterion"))
    require(dd - d == expected_delta, (n, parent, child, "defect delta"))
    require(after["size"] == before["size"] + 1,
            (n, parent, child, "size step"))
    expected_statistic_delta = 1 - 2 * expected_delta
    require(after["simple_statistic"] - before["simple_statistic"] ==
            expected_statistic_delta,
            (n, parent, child, "statistic jump"))
    return {
        "parent": list(parent),
        "child": list(child),
        **location,
        "parent_r_w_defect": [r, w, d],
        "child_r_w_defect": [rr, ww, dd],
        "same_defect": same,
        "defect_delta": dd - d,
        "statistic_delta": after["simple_statistic"] - before["simple_statistic"],
        "target_string_edge_requires_same_defect": True,
        "same_defect_is_only_a_necessary_edge_condition": True,
    }


def string_defect_certificate(n: int, members: list[Partition],
                              defects: list[int]) -> dict:
    """Apply the general endpoint-size criterion to an arbitrary integer d."""
    validate_order(n)
    require(type(members) is list and members, (n, "empty chain"))
    require(type(defects) is list and len(defects) == len(members),
            (n, "defect list length"))
    require(all(type(d) is int for d in defects), (n, "noninteger defect"))
    for member in members:
        validate_fitted(n, member)
    for parent, child in zip(members, members[1:]):
        cover_kind(n, parent, child)
    N = n * n
    v = sum(members[0])
    e = sum(members[-1])
    length = len(members)
    require(e == v + length - 1, (n, "nonconsecutive partition sizes"))
    constant = len(set(defects)) == 1
    numerator = v + e - N
    compatible = constant and numerator % 2 == 0 and defects[0] == numerator // 2
    m = N - e
    top_area = N - v
    actual_terms = [[N - sum(member), sum(member) - 2 * defects[k]]
                    for k, member in enumerate(members)]
    expected_terms = [[top_area - k, m + k] for k in range(length)]
    require((actual_terms == expected_terms) == compatible,
            (n, members, defects, "general string criterion"))
    return {
        "n": n,
        "length": length,
        "entry_size_v": v,
        "end_size_e": e,
        "defects": defects,
        "defect_is_constant": constant,
        "required_defect_numerator_v_plus_e_minus_N": numerator,
        "required_constant_defect": numerator // 2 if numerator % 2 == 0 else None,
        "bottom_area_m": m,
        "top_area_M": top_area,
        "actual_area_statistic_terms": actual_terms,
        "target_form_terms": expected_terms,
        "target_string_compatible": compatible,
        "arbitrary_integer_defects_allowed_by_the_criterion": True,
    }


def chain_profile(n: int, tail: Partition) -> dict:
    """Exact raw/simple defect profiles on one Round-66 first-part chain."""
    members = gfc.chain_members(n, tail)
    parameters = gfc.chain_parameters(n, tail)
    L = parameters["length"]
    R = parameters["r"]
    u = parameters["entry_alpha_u"]
    v = parameters["entry_size_v"]
    N = n * n
    raw_defects = []
    simple_defects = []
    simple_w = []
    same_first_edges = []
    for k, member in enumerate(members):
        row = defect_parameters(n, member)
        expected_w = L - 1 - k
        require(row["r"] == R and row["w"] == expected_w,
                (n, tail, k, row, "chain r,w formulas"))
        require(row["raw_defect"] == R and
                row["raw_statistic"] == u + k,
                (n, tail, k, "raw chain profile"))
        require(row["simple_defect"] == min(R, expected_w),
                (n, tail, k, "simple chain profile"))
        raw_defects.append(R)
        simple_defects.append(row["simple_defect"])
        simple_w.append(expected_w)
        if k + 1 < L:
            transition = simple_transition(n, member, members[k + 1])
            require(transition["kind"] == "first_part" and
                    not transition["crosses_round66_chains"],
                    (n, tail, k, "original edge kind"))
            expected_same = expected_w > R
            require(transition["same_defect"] == expected_same,
                    (n, tail, k, "original edge eligibility"))
            same_first_edges.append(expected_same)
    compatible_edges = max(L - R - 1, 0)
    incompatible_edges = min(R, L - 1)
    require(sum(same_first_edges) == compatible_edges and
            len(same_first_edges) - sum(same_first_edges) == incompatible_edges,
            (n, tail, "first-edge counts"))
    raw = string_defect_certificate(n, members, raw_defects)
    simple = string_defect_certificate(n, members, simple_defects)
    require(raw["target_string_compatible"] == (u == parameters["end_area"]),
            (n, tail, "raw endpoint-swap criterion"))
    expected_simple_whole = n == 1 and not tail
    require(simple["target_string_compatible"] == expected_simple_whole,
            (n, tail, "no whole simple chain for n>=2"))
    high_length = max(0, 2 * n - v)
    require(high_length == len(gfc.high_segment_members(n, tail)),
            (n, tail, "high length"))
    if high_length:
        require(R <= sum(tail), (n, tail, "high-chain R bound"))
        require(all(simple_defects[k] == R for k in range(high_length)),
                (n, tail, "high defect"))
        post_defects = simple_defects[high_length:]
        expected_post = [min(R, sum(tail) - j)
                         for j in range(1, sum(tail) + 1)]
        require(post_defects == expected_post,
                (n, tail, "post-high defect sequence"))
        same_post = sum(tail) - R
        changed_post = R
        require(post_defects[:same_post] == [R] * same_post and
                post_defects[same_post:] == list(range(R - 1, -1, -1)),
                (n, tail, "post-high split"))
        require(compatible_edges - (high_length - 1) == same_post,
                (n, tail, "post-high compatible original edges"))
    else:
        same_post = None
        changed_post = None
    defect_digest = hashlib.sha256(json.dumps(
        [[k, simple_w[k], simple_defects[k], members[k]] for k in range(L)],
        separators=(",", ":")).encode()).hexdigest()
    return {
        "n": n,
        "tail": list(tail),
        "length_L": L,
        "high_defect_R": R,
        "entry_alpha_u": u,
        "entry_size_v": v,
        "end_size_e": parameters["end_size"],
        "end_area": parameters["end_area"],
        "raw_whole_chain_target_string_compatible":
            raw["target_string_compatible"],
        "raw_endpoint_swap_equation_u_equals_end_area":
            u == parameters["end_area"],
        "simple_start_defect": simple_defects[0],
        "simple_end_defect": simple_defects[-1],
        "simple_whole_chain_target_string_compatible":
            simple["target_string_compatible"],
        "simple_compatible_first_edges": compatible_edges,
        "simple_incompatible_first_edges": incompatible_edges,
        "simple_initial_plateau_vertices": max(L - R, 0),
        "simple_remaining_singleton_vertices": min(R, L),
        "high_segment_length": high_length,
        "post_high_vertices": L - high_length if high_length else None,
        "post_high_vertices_retaining_high_defect": same_post,
        "post_high_vertices_in_lower_distinct_defects": changed_post,
        "post_high_compatible_first_edges": same_post,
        "defect_profile_sha256": defect_digest,
    }


def cover_regression(max_n: int = 8) -> dict:
    """Exhaust fitted partitions and all one-cell covers through max_n."""
    require(type(max_n) is int and 1 <= max_n <= 8, max_n)
    orders = []
    totals = collections.Counter()
    raw_symmetric_total = 0
    for n in range(1, max_n + 1):
        partitions = gsp.fitted_strict_partitions(n)
        partition_set = set(partitions)
        tails = [()] if n == 1 else gsp.fitted_strict_partitions(n - 1)
        counts = {kind: collections.Counter() for kind in KINDS}
        digest = hashlib.sha256()
        for parent in partitions:
            for child in one_cell_covers(n, parent):
                require(child in partition_set, (n, parent, child))
                transition = simple_transition(n, parent, child)
                kind = transition["kind"]
                counts[kind]["total"] += 1
                counts[kind]["same_defect"] += transition["same_defect"]
                counts[kind]["changed_defect"] += not transition["same_defect"]
                digest.update(json.dumps(
                    [list(parent), list(child), kind,
                     transition["parent_r_w_defect"],
                     transition["child_r_w_defect"]],
                    separators=(",", ":")).encode())
        profiles = [chain_profile(n, tail) for tail in tails]
        first_total = sum(row["length_L"] - 1 for row in profiles)
        first_same = sum(row["simple_compatible_first_edges"] for row in profiles)
        first_changed = sum(row["simple_incompatible_first_edges"] for row in profiles)
        require(first_total == counts["first_part"]["total"], (n, "first total"))
        require(first_same == counts["first_part"]["same_defect"],
                (n, "first same"))
        require(first_changed == counts["first_part"]["changed_defect"],
                (n, "first changed"))
        raw_tails = [list(row["tail"]) for row in profiles
                     if row["raw_whole_chain_target_string_compatible"]]
        simple_wholes = sum(row["simple_whole_chain_target_string_compatible"]
                            for row in profiles)
        require(simple_wholes == int(n == 1), (n, "simple whole chains"))
        high_profiles = [row for row in profiles if row["high_segment_length"]]
        high_same_post = sum(row["post_high_vertices_retaining_high_defect"]
                             for row in high_profiles)
        high_changed_post = sum(row["post_high_vertices_in_lower_distinct_defects"]
                                for row in high_profiles)
        high_post = sum(row["post_high_vertices"] for row in high_profiles)
        require(high_same_post + high_changed_post == high_post,
                (n, "post-high split totals"))
        order_counts = {kind: dict(sorted(counts[kind].items())) for kind in KINDS}
        total_covers = sum(counts[kind]["total"] for kind in KINDS)
        same_covers = sum(counts[kind]["same_defect"] for kind in KINDS)
        orders.append({
            "n": n,
            "fitted_partitions_checked": len(partitions),
            "chains_checked": len(profiles),
            "one_cell_covers_checked": total_covers,
            "same_simple_defect_covers": same_covers,
            "cover_counts": order_counts,
            "cover_digest_sha256": digest.hexdigest(),
            "raw_whole_chain_target_string_count": len(raw_tails),
            "raw_whole_chain_target_string_tails_finite_list": raw_tails,
            "simple_whole_chain_target_string_count": simple_wholes,
            "simple_compatible_first_edges": first_same,
            "simple_incompatible_first_edges": first_changed,
            "high_post_vertices": high_post,
            "high_post_vertices_retaining_high_defect": high_same_post,
            "high_post_vertices_in_lower_distinct_defects": high_changed_post,
            "chain_profiles": profiles,
            "finite_counts_are_not_general_multiplicity_formulas": True,
        })
        totals["paths"] += len(partitions)
        totals["chains"] += len(profiles)
        totals["covers"] += total_covers
        totals["same_covers"] += same_covers
        totals["first_same"] += first_same
        totals["first_changed"] += first_changed
        totals["high_post"] += high_post
        totals["high_same_post"] += high_same_post
        totals["high_changed_post"] += high_changed_post
        raw_symmetric_total += len(raw_tails)
    return {
        "orders": orders,
        "paths_checked": totals["paths"],
        "chains_checked": totals["chains"],
        "one_cell_covers_checked": totals["covers"],
        "same_simple_defect_covers": totals["same_covers"],
        "simple_compatible_first_edges": totals["first_same"],
        "simple_incompatible_first_edges": totals["first_changed"],
        "high_post_vertices": totals["high_post"],
        "high_post_vertices_retaining_high_defect": totals["high_same_post"],
        "high_post_vertices_in_lower_distinct_defects": totals["high_changed_post"],
        "raw_whole_chain_target_string_count": raw_symmetric_total,
        "target_file_read": False,
        "finite_regression_is_not_general_proof": True,
    }


def build_analysis(max_n: int = 8) -> dict:
    require(type(max_n) is int and 1 <= max_n <= 8, max_n)
    regression = cover_regression(max_n)
    return {
        "metadata": {
            "witness_kind": "defect-preserving-rewiring-round67-v1",
            "round": 67,
            "date": "2026-12-01",
            "construction_reads_target_coefficients": False,
            "target_file_read_by_build_or_verify": False,
            "solver_used_by_build_or_verify": False,
            "general_proof": "文档/定理/尺寸亏量弦边与跨链换接.md",
            "general_integer_defect_string_criterion_proved": True,
            "simple_cover_transition_classification_proved": True,
            "raw_first_part_whole_string_criterion_proved": True,
            "no_whole_simple_first_part_chain_for_n_at_least_2_proved": True,
            "post_high_defect_split_proved": True,
            "all_nonfirst_covers_are_cross_chain_edges": True,
            "same_defect_edge_is_not_sufficient_for_a_target_decomposition": True,
            "complete_target_string_decomposition_constructed": False,
            "actual_cross_chain_rewiring_constructed": False,
            "simple_candidate_global_exclusion_withdrawn": False,
            "C002_proved": False,
            "C002_disproved": False,
            "natural_area_partner_found": False,
            "original_problem_solved": False,
        },
        "generation": {"direct_partition_and_cover_orders": [1, max_n]},
        "general_formulas": {
            "statistic": "s_d=|mu|-2d(mu), d arbitrary integer",
            "whole_chain_criterion":
                "endpoint sizes v,e; target string iff d=(v+e-n^2)/2 throughout",
            "simple_coordinates": "r=mu_2+mu_4+..., w=2n-1-mu_1, d=min(r,w)",
            "first_part_cover": "same d iff w>r; otherwise d decreases by one",
            "odd_position_cover": "same r,w,d always",
            "even_position_cover": "r increases by one; same d iff r>=w",
            "first_chain_simple_defects": "min(R,L-1-k), 0<=k<L",
            "first_chain_compatible_edges": "max(L-R-1,0)",
            "first_chain_incompatible_edges": "min(R,L-1)",
            "raw_whole_chain_criterion": "u=end_area=(n-1)^2-|tau|",
            "post_high_split":
                "if high, |tau|-R vertices retain R, then R vertices have R-1,...,0",
        },
        "cover_regression": regression,
        "summary": {
            "orders_checked": [1, max_n],
            "fitted_partitions_checked": regression["paths_checked"],
            "first_part_chains_checked": regression["chains_checked"],
            "one_cell_covers_checked": regression["one_cell_covers_checked"],
            "same_simple_defect_covers": regression["same_simple_defect_covers"],
            "simple_compatible_first_edges": regression["simple_compatible_first_edges"],
            "simple_incompatible_first_edges": regression["simple_incompatible_first_edges"],
            "high_post_vertices": regression["high_post_vertices"],
            "high_post_vertices_retaining_high_defect":
                regression["high_post_vertices_retaining_high_defect"],
            "high_post_vertices_in_lower_distinct_defects":
                regression["high_post_vertices_in_lower_distinct_defects"],
            "raw_whole_chain_target_string_count_finite_total":
                regression["raw_whole_chain_target_string_count"],
            "complete_target_string_decomposition": False,
            "natural_area_partner_found": False,
            "original_problem_solved": False,
        },
    }


def verify_witness(path: str | Path) -> dict:
    raw = json.loads(Path(path).read_text(encoding="utf-8"))
    generation = raw.get("generation", {})
    maximum = generation.get("direct_partition_and_cover_orders", [None, None])[1]
    rebuilt = build_analysis(maximum)
    require(raw == rebuilt, "saved witness differs from deterministic reconstruction")
    return rebuilt["summary"]


def main() -> None:
    if not __debug__:
        raise VerificationError("optimized mode is refused; explicit checks must remain active")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--max-n", type=int, default=8)
    parser.add_argument("--output")
    parser.add_argument("--verify")
    parser.add_argument("--force", action="store_true")
    args = parser.parse_args()
    if args.verify:
        print(json.dumps(verify_witness(args.verify), ensure_ascii=False, indent=2))
        return
    output = Path(args.output) if args.output else None
    if output is not None and output.exists() and not args.force:
        raise VerificationError("refusing to overwrite an existing output without --force")
    result = build_analysis(args.max_n)
    text = json.dumps(result, ensure_ascii=False, indent=2) + "\n"
    if output is None:
        print(text)
    else:
        output.write_text(text, encoding="utf-8")
        print(json.dumps({"output": str(output),
                          "sha256": hashlib.sha256(text.encode()).hexdigest()}, indent=2))


if __name__ == "__main__":
    main()
