#!/usr/bin/env python3
"""Round 176: Mamede's rank-two fibers and additive Stump area.

For every two-root NN antichain, the NC image has Stump area equal to the sum
of the two singleton-root areas.  Thus only the root types and heights enter:
area = 2*(ht(alpha)+ht(beta))-2-delta, where delta counts sum roots.  The
explicit connected components are union/intersection, sum/short, l-link,
u-link, and sum/sum identity branches; disconnected components multiply their
singleton images.  No rank-three antichain, saved target, or solver is used.
"""
from __future__ import annotations

import argparse
import hashlib
import itertools
import json
import math
import sys
from collections import Counter
from pathlib import Path

from typeb.transport import kreweras_dual_area as kd
from typeb.transport import mamede_rank_one_area as rank1
from typeb.transport import simion_diagonal_boolean_area as sd

ROOT = Path(__file__).resolve().parents[3]
DEFAULT_WITNESS = ROOT / "见证" / "运输" / "mamede-rank-two-area.json"
EXHAUSTIVE_MAX_ORDER = 10
FULL_NC_MAX_ORDER = 5
COUNT_FORMULA_MAX_ORDER = 50

Root = rank1.Root
Pair = tuple[Root, Root]

BRANCHES = (
    "disconnected",
    "short_difference_union",
    "difference_difference_union",
    "sum_short_pi0",
    "sum_difference_l_link",
    "sum_difference_u_link",
    "sum_sum_identity",
)


class VerificationError(ValueError):
    """A rank-two antichain, Mamede image, area, count, or witness check failed."""


def require(condition: bool, message: object) -> None:
    if not condition:
        raise VerificationError(message)


def canonical_bytes(value: object) -> bytes:
    return (json.dumps(value, ensure_ascii=False, sort_keys=True,
                       separators=(",", ":")) + "\n").encode("utf-8")


def choose(n: int, k: int) -> int:
    return math.comb(n, k) if 0 <= k <= n else 0


def support_interval(root: Root) -> tuple[int, int]:
    """First and last simple-root indices, disregarding root multiplicities."""
    kind, i, j = root
    return (1, i) if kind in {"short", "sum"} else (j + 1, i)


def canonical_pair(n: int, pair: Pair) -> Pair:
    rank1.validate_order(n)
    require(type(pair) is tuple and len(pair) == 2, pair)
    a, b = pair
    rank1.validate_root(n, a)
    rank1.validate_root(n, b)
    require(a != b, (n, pair))
    require(not rank1.root_leq(n, a, b) and not rank1.root_leq(n, b, a),
            (n, "not an antichain", pair))
    require(a[1] != b[1], (n, "equal last indices", pair))
    return (a, b) if a[1] < b[1] else (b, a)


def connected(pair: Pair) -> bool:
    a, b = pair
    first_a, last_a = support_interval(a)
    first_b, last_b = support_interval(b)
    return max(first_a, first_b) <= min(last_a, last_b)


def product(n: int, roots: Pair) -> tuple[int, ...]:
    return kd.compose(rank1.reflection(n, roots[0]), rank1.reflection(n, roots[1]))


def mamede_pair(n: int, pair: Pair) -> tuple[Pair, str]:
    """Explicit rank-two specialization of Mamede's Definition 3."""
    a, b = canonical_pair(n, pair)
    if not connected((a, b)):
        return (a, b), "disconnected"
    kinds = (a[0], b[0])
    if kinds == ("short", "difference"):
        # a=e_b, b=e_d-e_j, with j<b<d.
        require(a[2] == 0 and b[2] < a[1] < b[1], (n, a, b))
        return ((("short", b[1], 0), ("difference", a[1], b[2])),
                "short_difference_union")
    if kinds == ("difference", "difference"):
        # a=e_b-e_a0, b=e_d-e_c, with a0<c<b<d.
        require(a[2] < b[2] < a[1] < b[1], (n, a, b))
        return ((("difference", b[1], a[2]), ("difference", a[1], b[2])),
                "difference_difference_union")
    if kinds == ("sum", "short"):
        # a=e_b+e_a0, b=e_d, with a0<b<d; pi_0=e_b.
        require(a[2] < a[1] < b[1] and b[2] == 0, (n, a, b))
        return ((("sum", b[1], a[2]), ("short", a[1], 0)), "sum_short_pi0")
    if kinds == ("sum", "difference"):
        # a=e_b+e_a0, b=e_d-e_j, with j<b<d.
        j = b[2]
        require(a[2] < a[1] < b[1] and j < a[1], (n, a, b))
        if j < a[2]:
            return ((("sum", b[1], a[1]), ("difference", a[2], j)),
                    "sum_difference_l_link")
        require(a[2] <= j, (n, a, b))
        return ((("sum", b[1], a[2]), ("difference", a[1], j)),
                "sum_difference_u_link")
    if kinds == ("sum", "sum"):
        # Both roots have double roots: Definition 3(b) is the identity here.
        require(b[2] < a[2] < a[1] < b[1], (n, a, b))
        return (a, b), "sum_sum_identity"
    raise VerificationError((n, "unclassified connected antichain", a, b))


def interaction_class(pair: Pair, image: Pair, branch: str) -> str:
    """The only four shared-endpoint patterns used in the area proof."""
    a, b = pair
    x, y = image
    if branch == "sum_difference_u_link" and a[2] == b[2]:
        return "u_link_shared_endpoint"
    if branch == "disconnected":
        if (a[0], b[0]) == ("short", "difference") and a[1] == b[2]:
            return "disconnected_short_difference_seam"
        if (a[0], b[0]) == ("difference", "difference") and a[1] == b[2]:
            return "disconnected_difference_difference_seam"
        if (a[0], b[0]) == ("sum", "difference") and a[1] == b[2]:
            return "disconnected_sum_difference_seam"
    dimension = max(x[1], y[1])
    support_x = {i + 1 for i, value in enumerate(rank1.root_vector(dimension, x)) if value}
    support_y = {i + 1 for i, value in enumerate(rank1.root_vector(dimension, y)) if value}
    require(support_x.isdisjoint(support_y), (pair, image, branch))
    return "coordinate_disjoint_table_entry"


def type_height_area(pair: Pair) -> int:
    heights = sum(rank1.height(root) for root in pair)
    sum_roots = sum(root[0] == "sum" for root in pair)
    return 2 * heights - 2 - sum_roots


def singleton_area_sum(roots: Pair) -> int:
    return sum(rank1.area_formula(root) for root in roots)


def branch_count(n: int, branch: str) -> int:
    rank1.validate_order(n)
    require(branch in BRANCHES, branch)
    if branch == "short_difference_union":
        return choose(n, 3)
    if branch == "difference_difference_union":
        return choose(n, 4)
    if branch == "sum_short_pi0":
        return choose(n, 3)
    if branch == "sum_difference_l_link":
        return choose(n, 4)
    if branch == "sum_difference_u_link":
        return choose(n + 1, 4)
    if branch == "sum_sum_identity":
        return choose(n, 4)
    square_sum = sum(d * d for d in range(1, n))
    return square_sum + 2 * choose(n, 4) + choose(n, 3)


def branch_counts(n: int) -> Counter:
    return Counter({branch: branch_count(n, branch) for branch in BRANCHES})


def connected_count(n: int) -> int:
    return 4 * choose(n, 4) + 3 * choose(n, 3)


def total_count(n: int) -> int:
    return choose(n, 2) ** 2


def rows(counter: Counter) -> list[list]:
    return [[key, counter[key]] for key in sorted(counter)]


def pair_record(n: int, pair: Pair) -> dict:
    a, b = canonical_pair(n, pair)
    image, branch = mamede_pair(n, (a, b))
    w = product(n, image)
    area = sd.compact_area(w)
    return {
        "input": [rank1.root_label(a), rank1.root_label(b)],
        "output_reflections": [rank1.root_label(image[0]), rank1.root_label(image[1])],
        "branch": branch,
        "interaction": interaction_class((a, b), image, branch),
        "heights": [rank1.height(a), rank1.height(b)],
        "sum_root_count": sum(root[0] == "sum" for root in (a, b)),
        "singleton_areas": [rank1.area_formula(a), rank1.area_formula(b)],
        "w": list(w),
        "area": area,
    }


def verify_order(n: int) -> dict:
    require(type(n) is int and 2 <= n <= EXHAUSTIVE_MAX_ORDER, n)
    roots = rank1.positive_roots(n)
    branch_seen = Counter()
    interaction_seen = Counter()
    areas = Counter()
    images = set()
    antichains = 0
    connected_seen = 0
    for raw_pair in itertools.combinations(roots, 2):
        a, b = raw_pair
        if rank1.root_leq(n, a, b) or rank1.root_leq(n, b, a):
            continue
        pair = canonical_pair(n, raw_pair)
        image, branch = mamede_pair(n, pair)
        require(branch in BRANCHES, (n, pair, branch))
        for root in image:
            rank1.validate_root(n, root)
        w = product(n, image)
        direct = rank1.transported_area(w)
        compact = sd.compact_area(w)
        expected = singleton_area_sum(pair)
        require(direct == compact == expected == type_height_area(pair),
                (n, pair, image, w, direct, compact, expected, type_height_area(pair)))
        require(singleton_area_sum(image) == expected,
                (n, pair, image, singleton_area_sum(image), expected))
        require(kd.reflection_length(w) == 2, (n, pair, image, w))
        require(kd.is_noncrossing(w), (n, pair, image, w, "not NC"))
        require(w not in images, (n, pair, image, w, "duplicate NC image"))
        images.add(w)
        antichains += 1
        connected_seen += int(connected(pair))
        branch_seen[branch] += 1
        interaction_seen[interaction_class(pair, image, branch)] += 1
        areas[direct] += 1

    require(antichains == total_count(n), (n, antichains, total_count(n)))
    require(len(images) == antichains, (n, len(images), antichains))
    require(connected_seen == connected_count(n), (n, connected_seen, connected_count(n)))
    require(branch_seen == Counter({k: v for k, v in branch_counts(n).items() if v}),
            (n, branch_seen, branch_counts(n)))
    signed_scanned = 0
    nc_scanned = 0
    full_rank_two = 0
    if n <= FULL_NC_MAX_ORDER:
        all_nc = kd.nc_elements(n)
        rank_two = {w for w in all_nc if kd.reflection_length(w) == 2}
        require(rank_two == images, (n, "full rank-two NC mismatch", rank_two ^ images))
        signed_scanned = 2 ** n * math.factorial(n)
        nc_scanned = len(all_nc)
        full_rank_two = len(rank_two)
    return {
        "order": n,
        "unordered_positive_root_pairs_scanned": choose(n * n, 2),
        "rank_two_antichains_checked": antichains,
        "connected_antichains_checked": connected_seen,
        "disconnected_antichains_checked": antichains - connected_seen,
        "mamede_image_root_pairs_checked": antichains,
        "nc_image_reflection_length_two_checks": antichains,
        "nc_image_membership_checks": antichains,
        "distinct_nc_images": len(images),
        "direct_rev_brenti_area_checks": antichains,
        "compact_area_checks": antichains,
        "input_singleton_area_additivity_checks": antichains,
        "output_singleton_area_additivity_checks": antichains,
        "type_height_area_law_checks": antichains,
        "signed_permutations_scanned_for_full_comparison": signed_scanned,
        "nc_elements_scanned_for_full_comparison": nc_scanned,
        "full_rank_two_nc_elements_matched": full_rank_two,
        "branch_counts": [[branch, branch_seen[branch]] for branch in BRANCHES],
        "interaction_counts": rows(interaction_seen),
        "area_histogram": rows(areas),
    }


def verify_count_formula_replay() -> dict:
    orders_checked = 0
    branch_cells_checked = 0
    for n in range(2, COUNT_FORMULA_MAX_ORDER + 1):
        counts = branch_counts(n)
        require(sum(counts.values()) == total_count(n), (n, counts, total_count(n)))
        require(total_count(n) - counts["disconnected"] == connected_count(n),
                (n, counts, connected_count(n)))
        require(counts["sum_difference_u_link"] == choose(n, 4) + choose(n, 3),
                (n, counts["sum_difference_u_link"]))
        require(total_count(n) == choose(n, 2) ** 2, n)
        orders_checked += 1
        branch_cells_checked += len(BRANCHES)
    return {
        "order_range": [2, COUNT_FORMULA_MAX_ORDER],
        "orders_checked": orders_checked,
        "branch_formula_cells_checked": branch_cells_checked,
        "total_and_connected_disconnected_identity_checks": orders_checked,
        "scope": "Counting formulas only; Mamede maps and areas are exhaustively replayed through order 10.",
    }


def mapping_table() -> list[dict]:
    return [
        {
            "branch": "disconnected",
            "input": "(alpha,beta), disjoint underlying simple-root supports",
            "output_product": "alpha beta",
            "count": "sum_(d=1)^(n-1)d^2 + 2*C(n,4) + C(n,3)",
        },
        {
            "branch": "short_difference_union",
            "input": "(e_b,e_d-e_j), j<b<d",
            "output_product": "e_d (e_b-e_j)",
            "count": "C(n,3)",
        },
        {
            "branch": "difference_difference_union",
            "input": "(e_b-e_a,e_d-e_c), a<c<b<d",
            "output_product": "(e_d-e_a)(e_b-e_c)",
            "count": "C(n,4)",
        },
        {
            "branch": "sum_short_pi0",
            "input": "(e_b+e_a,e_d), a<b<d",
            "output_product": "(e_d+e_a)e_b",
            "count": "C(n,3)",
        },
        {
            "branch": "sum_difference_l_link",
            "input": "(e_b+e_a,e_d-e_j), j<a<b<d",
            "output_product": "(e_d+e_b)(e_a-e_j)",
            "count": "C(n,4)",
        },
        {
            "branch": "sum_difference_u_link",
            "input": "(e_b+e_a,e_d-e_j), a<=j<b<d",
            "output_product": "(e_d+e_a)(e_b-e_j)",
            "count": "C(n+1,4)=C(n,4)+C(n,3)",
        },
        {
            "branch": "sum_sum_identity",
            "input": "(e_b+e_a,e_d+e_c), c<a<b<d",
            "output_product": "(e_b+e_a)(e_d+e_c)",
            "count": "C(n,4)",
        },
    ]


def metadata() -> dict:
    return {
        "round": 176,
        "section": 182,
        "title": "Mamede rank-two fibers: complete local map and additive Stump area",
        "target_file_read": False,
        "saved_target_compared": False,
        "solver_used": False,
        "rank_three_or_higher_scanned": False,
        "natural_area_partner_constructed": False,
        "individual_second_exponent_identified": False,
        "original_problem_solved": False,
        "literature_boundary": (
            "Mamede's Definition 3 and Theorem 3.4 are explicit literature reproduction. "
            "Their seven-way rank-two specialization, the endpoint area calculations, the "
            "additive type-height law, and the branch counts are project-internal analyses; "
            "public non-detection is not an external priority claim."
        ),
        "sources": [
            {
                "author": "Ricardo Mamede",
                "title": "A bijection between noncrossing and nonnesting partitions of types A and B",
                "publication": "FPSAC 2009, DMTCS Proceedings AK, 597-610",
                "public_copy": "https://dmtcs.episciences.org/2686",
                "used_for": "Definition 1 support operations; Lemma 2.2 antichains; Definition 3 union/intersection, links, pi0, components, and identity branches; Theorem 3.4 bijection",
            },
            {
                "author": "Christian Stump",
                "title": "More bijective Catalan combinatorics on permutations and on signed permutations",
                "public_copy": "https://arxiv.org/abs/0808.2822",
                "used_for": "Fixed transported-area convention area(w)=l_S(rev(w)); no other statistic is substituted",
            },
        ],
    }


def definitions() -> dict:
    return {
        "root_convention": "r_1=e_1 and r_i=e_i-e_(i-1); positive roots are short e_i, difference e_i-e_j, and sum e_i+e_j",
        "pair_order": "Every rank-two antichain is ordered by strictly increasing last simple-root index",
        "support": "Underlying simple-root support ignores the coefficient 2; support connectivity is not always Euclidean-coordinate disjointness",
        "area": "area(w)=l_S(rev(w)); equivalently inv(w_+)+sum_(p:w_p<0)(p-1-w_p) on NC elements",
        "singleton_area": "A(e_i)=2i-1; A(e_i-e_j)=2(i-j)-1; A(e_i+e_j)=2(i+j-1)",
        "product_notation": "Roots in an output product denote their reflections, composed left to right as functions",
        "l_link": "For (e_b+e_a,e_d-e_j), the connected sum/difference pair is l-linked iff j<a",
        "u_link": "For the same connected pair, it is u-linked iff a<=j<b; equality j=a is the shared-endpoint subcase",
        "type_height_law": "area(f(alpha,beta))=2(ht(alpha)+ht(beta))-2-delta, delta being the number of sum roots",
    }


def arbitrary_order_results() -> dict:
    return {
        "mapping_table": mapping_table(),
        "classification_completeness": (
            "Disconnected pairs use Definition 3(c).  Connected pairs have exactly six type/link "
            "families; no short/short, difference/short, or no-double/double second-root family can "
            "be an ordered antichain.  The listed endpoint inequalities are necessary and sufficient."
        ),
        "area_additivity": (
            "For every n>=2 and every rank-two NN antichain alpha=(alpha1,alpha2), "
            "area(f(alpha))=A(alpha1)+A(alpha2)=A(beta1)+A(beta2), where f(alpha)=s_beta1*s_beta2."
        ),
        "type_height_law": definitions()["type_height_law"],
        "locality_strengthening": (
            "Root types and heights alone determine the area.  Connectivity, root-order details beyond "
            "the antichain condition, link types, and endpoint seams are needed to write the NC image "
            "but do not change its area sum."
        ),
        "connected_count": "4*C(n,4)+3*C(n,3)",
        "disconnected_count": "sum_(d=1)^(n-1)d^2+2*C(n,4)+C(n,3)",
        "total_count": "C(n,2)^2",
        "shared_endpoint_identities": [
            "area(e_b (e_d-e_b))=2d-2=A(e_b)+A(e_d-e_b)",
            "area((e_b-e_a)(e_d-e_b))=2(d-a)-2=A(e_b-e_a)+A(e_d-e_b)",
            "area((e_b+e_a)(e_d-e_b))=2(a+d)-3=A(e_b+e_a)+A(e_d-e_b)",
            "area((e_d+e_a)(e_b-e_a))=2(b+d)-3=A(e_d+e_a)+A(e_b-e_a)",
        ],
        "scope": (
            "The theorem concerns rank two only.  No rank-three antichain is scanned and no recursive "
            "higher-rank area theorem, area partner, or second exponent is inferred."
        ),
    }


def build_analysis() -> dict:
    orders = [verify_order(n) for n in range(2, EXHAUSTIVE_MAX_ORDER + 1)]
    replay = verify_count_formula_replay()
    order_four_pairs = []
    for pair in itertools.combinations(rank1.positive_roots(4), 2):
        a, b = pair
        if not rank1.root_leq(4, a, b) and not rank1.root_leq(4, b, a):
            order_four_pairs.append(pair_record(4, pair))
    require(len(order_four_pairs) == 36, len(order_four_pairs))
    require({row["branch"] for row in order_four_pairs} == set(BRANCHES),
            "order four must exhibit all seven branches")
    require({row["interaction"] for row in order_four_pairs} >= {
        "disconnected_short_difference_seam",
        "disconnected_difference_difference_seam",
        "disconnected_sum_difference_seam",
        "u_link_shared_endpoint",
    }, "order four must exhibit all four shared-endpoint area patterns")
    total_antichains = sum(row["rank_two_antichains_checked"] for row in orders)
    total_connected = sum(row["connected_antichains_checked"] for row in orders)
    return {
        "metadata": metadata(),
        "definitions": definitions(),
        "arbitrary_order_results": arbitrary_order_results(),
        "exhaustive_orders": orders,
        "count_formula_replay": replay,
        "order_four_pair_records": order_four_pairs,
        "summary": {
            "exhaustive_order_range": [2, EXHAUSTIVE_MAX_ORDER],
            "full_nc_order_range": [2, FULL_NC_MAX_ORDER],
            "count_formula_order_range": [2, COUNT_FORMULA_MAX_ORDER],
            "rank_two_antichains_checked": total_antichains,
            "connected_antichains_checked": total_connected,
            "disconnected_antichains_checked": total_antichains - total_connected,
            "nc_image_membership_and_rank_checks": total_antichains,
            "distinct_nc_images_checked": sum(row["distinct_nc_images"] for row in orders),
            "direct_rev_brenti_area_checks": total_antichains,
            "compact_area_checks": total_antichains,
            "area_additivity_checks": total_antichains,
            "type_height_area_law_checks": total_antichains,
            "signed_permutations_scanned_for_full_comparison": sum(
                row["signed_permutations_scanned_for_full_comparison"] for row in orders),
            "nc_elements_scanned_for_full_comparison": sum(
                row["nc_elements_scanned_for_full_comparison"] for row in orders),
            "full_rank_two_nc_elements_matched": sum(
                row["full_rank_two_nc_elements_matched"] for row in orders),
            "count_formula_branch_cells_checked": replay["branch_formula_cells_checked"],
            "rank_two_area_additivity_proved": "every n>=2 and every two-root NN antichain",
            "rank_three_or_higher_scanned": False,
            "saved_target_coefficients_used": False,
            "natural_area_partner_constructed": False,
            "actual_individual_second_exponent_identified": False,
            "arbitrary_order_saved_target_proved": False,
            "complete_target_decomposition_constructed": False,
            "original_problem_solved": False,
        },
        "evidence_boundary": {
            "arbitrary_order_results": [
                "the complete disconnected and six connected rank-two mapping branches",
                "the four shared-endpoint area identities and the remaining endpoint-counting cases",
                "rank-two area additivity and the root-type/root-height formula for every n",
                "the connected, disconnected, branch, and total antichain counting formulas",
            ],
            "finite_computation": (
                "Orders 2 through 10 exhaust all rank-two antichains and their NC images; orders 2 "
                "through 5 additionally scan all signed permutations and match the full rank-two NC "
                "sets.  Orders 2 through 50 replay only the counting formulas, not a higher-order proof."
            ),
            "independent_verification": (
                "The independent entry uses Euclidean roots, recovers simple coordinates, applies "
                "Definition 3 by generic support and link operations, and rebuilds every witness field "
                "without importing typeb or reading a file."
            ),
            "not_a_partner_result": (
                "Rank-two additivity is a fiberwise area-transport theorem.  It does not establish "
                "additivity on higher-rank fibers, identify a path statistic, or solve q-t symmetry."
            ),
            "saved_target_audit": "Not run: no partner statistic or target-matching construction is proposed.",
            "stop_rule": (
                "Do not scan rank three, other Mamede statistics, root weights, or endpoint patches in "
                "this round.  A further round requires separate authorization and a precise question."
            ),
            "natural_area_partner_constructed": False,
            "actual_individual_second_exponent_identified": False,
            "arbitrary_order_saved_target_proved": False,
            "complete_target_decomposition_constructed": False,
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
        "status": "ok", "round": 176, "bytes": len(raw),
        "sha256": hashlib.sha256(raw).hexdigest(), "summary": result["summary"],
    }, ensure_ascii=False, sort_keys=True, indent=2))


if __name__ == "__main__":
    main()
