#!/usr/bin/env python3
"""Round 178: arbitrary-rank Mamede area transport without an inverse interface.

The proof uses one block functional on NN and NC partitions.  On NN antichains
it is the sum of singleton root areas; on NC elements it is Stump's transported
area.  Mamede's preservation of openers, closers, and transients identifies the
two.  The literal inverse algorithm is not used by the theorem or its checks.

No saved q,t target, partner candidate, second exponent, or solver is consulted.
"""
from __future__ import annotations

import argparse
import hashlib
import json
import math
import sys
from collections import Counter
from pathlib import Path

from typeb.transport import kreweras_dual_area as kd
from typeb.transport import mamede_rank_one_area as rank1
from typeb.transport import mamede_rank_three_area as previous
from typeb.transport import simion_diagonal_boolean_area as sd

ROOT = Path(__file__).resolve().parents[3]
DEFAULT_WITNESS = ROOT / "见证" / "运输" / "mamede-arbitrary-rank-area.json"
EXHAUSTIVE_MAX_ORDER = 7
COUNT_FORMULA_MAX_ORDER = 50


class VerificationError(ValueError):
    """An arbitrary-rank area, bijection, regression, or witness check failed."""


def require(condition: bool, message: object) -> None:
    if not condition:
        raise VerificationError(message)


def canonical_bytes(value: object) -> bytes:
    return (json.dumps(value, ensure_ascii=False, sort_keys=True,
                       separators=(",", ":")) + "\n").encode("utf-8")


def choose(n: int, k: int) -> int:
    return math.comb(n, k) if 0 <= k <= n else 0


def mamede_map(n: int, antichain) -> previous.Antichain:
    """The literature forward map, extended by the empty antichain."""
    if antichain == ():
        rank1.validate_order(n)
        return ()
    return previous.mamede_general(n, antichain)


def rows(counter: Counter) -> list[list]:
    return [[key, counter[key]] for key in sorted(counter)]


def verify_order(n: int) -> dict:
    """Check every NN antichain and compare its image with the complete NC set."""
    require(type(n) is int and 1 <= n <= EXHAUSTIVE_MAX_ORDER, n)
    images = set()
    areas = Counter()
    rank_counts = []
    total = 0
    for rank in range(n + 1):
        antichains = previous.antichains_of_rank(n, rank)
        require(len(antichains) == choose(n, rank) ** 2, (n, rank, len(antichains)))
        rank_counts.append([rank, len(antichains)])
        for alpha in antichains:
            nn = previous.product_roots(n, alpha)
            image = mamede_map(n, alpha)
            w = previous.product_roots(n, image)
            expected = previous.antichain_area(alpha)
            direct = rank1.transported_area(w)
            compact = sd.compact_area(w)
            require(expected == previous.height_area(alpha), (n, alpha, "height law"))
            require(previous.diagram_area(nn) == expected,
                    (n, alpha, nn, "NN block functional"))
            require(direct == compact == previous.diagram_area(w) == expected,
                    (n, alpha, image, w, direct, compact, expected))
            require(previous.antichain_area(image) == expected,
                    (n, alpha, image, "output root area sum"))
            require(previous.opener_closer_transient(nn)
                    == previous.opener_closer_transient(w),
                    (n, alpha, w, "triple preservation"))
            require(kd.reflection_length(w) == rank and kd.is_noncrossing(w),
                    (n, rank, alpha, image, w, "NC rank mismatch"))
            require(w not in images, (n, rank, alpha, w, "duplicate NC image"))
            images.add(w)
            areas[direct] += 1
            total += 1
    require(total == choose(2 * n, n), (n, total))
    all_nc = set(kd.nc_elements(n))
    require(images == all_nc,
            (n, "complete NC mismatch", len(images), len(all_nc), images ^ all_nc))
    return {
        "order": n,
        "nn_antichains_checked": total,
        "nc_images_checked": len(images),
        "distinct_nc_images": len(images),
        "direct_rev_brenti_area_checks": total,
        "compact_area_checks": total,
        "nn_block_functional_checks": total,
        "nc_block_functional_checks": total,
        "triple_preservation_checks": total,
        "input_singleton_area_additivity_checks": total,
        "output_singleton_area_additivity_checks": total,
        "type_height_area_law_checks": total,
        "nc_rank_checks": total,
        "signed_permutations_scanned_for_full_comparison": 2 ** n * math.factorial(n),
        "nc_elements_scanned_for_full_comparison": len(all_nc),
        "full_nc_elements_matched": len(all_nc),
        "rank_antichain_counts": rank_counts,
        "area_histogram": rows(areas),
    }


def literal_inverse_seam() -> dict:
    """Isolate the old literal-g anomaly; it is not an area counterexample."""
    alpha = (
        ("sum", 4, 3), ("difference", 5, 1),
        ("difference", 6, 2), ("difference", 7, 3),
    )
    image = previous.mamede_general(7, alpha)
    w = previous.product_roots(7, image)
    roots = previous.canonical_nc_roots(w)
    expected_roots = (
        ("sum", 7, 6), ("difference", 5, 1),
        ("difference", 3, 2), ("difference", 4, 3),
    )
    require(roots == expected_roots, roots)
    gamma_d = [root for root in roots if root[0] == "sum"]
    gamma = [root for root in roots if root[0] != "sum"]
    gamma_bar = list(gamma)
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
    require(t_values == [4] and firsts == [2, 3, 4] and lasts == [3, 5, 6, 7],
            (t_values, firsts, lasts))
    require(t_values[0] >= lasts[0], (t_values, lasts, "expected invalid first pairing"))
    require(kd.is_noncrossing(w) and rank1.transported_area(w)
            == previous.antichain_area(alpha) == 33, (alpha, image, w))
    return {
        "order": 7,
        "rank": 4,
        "input": [rank1.root_label(root) for root in alpha],
        "forward_output": [rank1.root_label(root) for root in image],
        "w": list(w),
        "canonical_positive_cycle_roots": [rank1.root_label(root) for root in roots],
        "literal_T_descending": t_values,
        "literal_F_st_ascending": firsts,
        "literal_L_st_ascending": lasts,
        "invalid_first_sum_root_pair_t_less_than_last_required": [t_values[0], lasts[0]],
        "forward_image_is_nc": True,
        "input_area_sum": 33,
        "output_area": 33,
        "area_counterexample": False,
        "used_by_arbitrary_rank_proof": False,
        "scope": (
            "The formal DMTCS version and the arXiv source contain the same rightmost-contained-root "
            "wording.  This literal trace is retained as an interface anomaly, not as a refutation of "
            "Mamede's bijection theorem and not as a premise of the area proof."
        ),
    }


def published_example_regression() -> dict:
    """Replay the paper's order-nine example using only the forward map."""
    alpha = (
        ("sum", 5, 4), ("sum", 6, 2), ("short", 7, 0),
        ("difference", 8, 2), ("difference", 9, 3),
    )
    expected = (
        ("sum", 9, 2), ("sum", 8, 6), ("short", 7, 0),
        ("difference", 4, 3), ("difference", 5, 2),
    )
    image = mamede_map(9, alpha)
    require(image == expected, (alpha, image, expected))
    nn = previous.product_roots(9, alpha)
    w = previous.product_roots(9, image)
    require(previous.diagram_area(nn) == previous.antichain_area(alpha) == 65, alpha)
    require(rank1.transported_area(w) == previous.diagram_area(w) == 65, w)
    require(previous.opener_closer_transient(nn) == previous.opener_closer_transient(w), w)
    return {
        "source_example": "Mamede, order 9, five roots",
        "input": [rank1.root_label(root) for root in alpha],
        "forward_output": [rank1.root_label(root) for root in image],
        "w": list(w),
        "area": 65,
        "inverse_used": False,
    }


def verify_count_formula_replay() -> dict:
    cells = 0
    for n in range(1, COUNT_FORMULA_MAX_ORDER + 1):
        require(sum(choose(n, k) ** 2 for k in range(n + 1)) == choose(2 * n, n), n)
        cells += 1
    return {
        "order_range": [1, COUNT_FORMULA_MAX_ORDER],
        "orders_checked": cells,
        "formula": "sum_(k=0)^n C(n,k)^2=C(2n,n)",
        "scope": "Counting formula replay only; no finite count is used as the arbitrary-order proof.",
    }


def metadata() -> dict:
    return {
        "round": 178,
        "section": 184,
        "title": "Arbitrary-rank Mamede area transport by the common NN/NC block functional",
        "target_file_read": False,
        "saved_target_compared": False,
        "solver_used": False,
        "natural_area_partner_constructed": False,
        "individual_second_exponent_identified": False,
        "original_problem_solved": False,
        "literature_boundary": (
            "Mamede's forward bijection, root/arc conventions, and preservation of openers, closers, "
            "and transients are literature reproduction.  The common block-area functional, its NN "
            "singleton-area interpretation, its NC Stump-area interpretation, and the resulting "
            "arbitrary-rank type-height law are project-internal analyses; public non-detection is "
            "not a priority claim."
        ),
        "sources": [
            {
                "author": "Ricardo Mamede",
                "title": "A bijection between noncrossing and nonnesting partitions of types A and B",
                "publication": "FPSAC 2009, DMTCS Proceedings AK, 597-610",
                "public_copy": "https://dmtcs.episciences.org/2686",
                "used_for": (
                    "Root/arc conventions, forward NN-to-NC bijection, and preservation of the "
                    "opener/closer/transient triple; the inverse algorithm is not used"
                ),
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
        "area": "area(w)=l_S(rev(w)); equivalently inv(w_+)+sum_(p:w_p<0)(p-1-w_p) on NC elements",
        "singleton_area": "A(e_i)=2i-1; A(e_i-e_j)=2(i-j)-1; A(e_i+e_j)=2(i+j-1)",
        "triple": "op and cl are the block openers and closers; tr is their complement in [n]",
        "block_functional": "Phi(pi)=2(sum cl-sum op)-|tr|-|cl minus op|",
        "nn_blocks": (
            "Arcs join consecutive block elements.  A positive block of size k with endpoints a,b "
            "contributes 2(b-a)-k+1; a nonzero mixed pair contributes 2(c1+c2)-k; a zero block "
            "with largest absolute index c contributes 2c-k"
        ),
        "nc_blocks": (
            "The positive-cycle reflection arcs give the same three formulas.  Negative-negative arcs "
            "paired by central symmetry are not counted twice"
        ),
        "rank_height_law": (
            "For rank k and delta sum roots, sum A(alpha_j)=2 sum ht(alpha_j)-k-delta"
        ),
        "inverse_dependency": "None: neither the theorem nor the exhaustive forward checks call the inverse map",
    }


def arbitrary_order_results() -> dict:
    return {
        "nn_block_area_lemma": (
            "For every type-B NN antichain alpha, the sum of A(alpha_j) equals Phi of its NN partition. "
            "The proof is consecutive-arc telescoping on positive, nonzero mixed, and zero blocks."
        ),
        "nc_block_area_lemma": (
            "For every type-B NC element w, area(w)=Phi(w).  The proof uses the positive-cycle "
            "reflection sequence and the same three block formulas, or equivalently the compact area formula."
        ),
        "arbitrary_rank_area_additivity": (
            "For every n>=1, every rank 0<=k<=n, and every k-root NN antichain alpha, "
            "area(f(alpha))=sum_(j=1)^k A(alpha_j)."
        ),
        "type_height_law": (
            "area(f(alpha))=2 sum_(j=1)^k ht(alpha_j)-k-delta, where delta is the number of sum roots"
        ),
        "proof_mechanism": (
            "Mamede preserves the opener/closer/transient triple, hence Phi.  The NN and NC lemmas "
            "identify Phi with the two sides of the area identity.  No inverse-map calculation is needed."
        ),
        "scope": (
            "This is an arbitrary-order and arbitrary-rank area-transport theorem.  It does not construct "
            "a path statistic, a second exponent, a saved target, or a q-t symmetry mechanism."
        ),
    }


def build_analysis() -> dict:
    orders = [verify_order(n) for n in range(1, EXHAUSTIVE_MAX_ORDER + 1)]
    seam = literal_inverse_seam()
    published = published_example_regression()
    count_replay = verify_count_formula_replay()
    total = sum(row["nn_antichains_checked"] for row in orders)
    require(total == 4706, total)
    return {
        "metadata": metadata(),
        "definitions": definitions(),
        "arbitrary_order_results": arbitrary_order_results(),
        "exhaustive_orders": orders,
        "literal_inverse_interface_diagnostic": seam,
        "published_example_regression": published,
        "count_formula_replay": count_replay,
        "summary": {
            "exhaustive_order_range": [1, EXHAUSTIVE_MAX_ORDER],
            "nn_antichains_checked": total,
            "nc_images_checked": total,
            "distinct_nc_images_checked": total,
            "full_nc_order_range": [1, EXHAUSTIVE_MAX_ORDER],
            "signed_permutations_scanned_for_full_comparison": sum(
                row["signed_permutations_scanned_for_full_comparison"] for row in orders),
            "nc_elements_scanned_for_full_comparison": sum(
                row["nc_elements_scanned_for_full_comparison"] for row in orders),
            "full_nc_elements_matched": sum(row["full_nc_elements_matched"] for row in orders),
            "direct_rev_brenti_area_checks": total,
            "compact_area_checks": total,
            "nn_block_functional_checks": total,
            "nc_block_functional_checks": total,
            "triple_preservation_checks": total,
            "area_additivity_checks": total,
            "type_height_area_law_checks": total,
            "published_five_root_examples_checked": 1,
            "arbitrary_rank_area_additivity_proved": True,
            "arbitrary_rank_type_height_law_proved": True,
            "inverse_algorithm_used_in_proof": False,
            "inverse_algorithm_used_in_area_or_bijection_checks": False,
            "literal_inverse_interface_closed": False,
            "seven_order_four_root_area_counterexample": False,
            "saved_target_coefficients_used": False,
            "natural_area_partner_constructed": False,
            "actual_individual_second_exponent_identified": False,
            "arbitrary_order_saved_target_proved": False,
            "complete_target_decomposition_constructed": False,
            "original_problem_solved": False,
        },
        "evidence_boundary": {
            "arbitrary_order_results": [
                "the common NN/NC block functional Phi",
                "NN singleton-area telescoping and NC Stump-area telescoping for every n",
                "arbitrary-rank Mamede area additivity and its root-type/root-height formula",
            ],
            "finite_computation": (
                "Orders 1 through 7 exhaust all 4706 NN antichains, including rank zero.  Every forward "
                "image has the required NC rank, all images are distinct, and the image set is compared "
                "with a fresh complete signed-permutation NC scan at each order.  Direct, compact, "
                "NN-functional, NC-functional, triple-preservation, input/output singleton-area, and "
                "type-height checks all pass.  These computations are not the arbitrary-order proof."
            ),
            "inverse_interface": (
                "The old literal inverse interface is not closed and is not repaired by this witness. "
                "Its seven-order four-root invalid pairing is recorded separately.  The area theorem "
                "and all finite bijection checks use only the forward map and complete NC comparison."
            ),
            "not_a_partner_result": (
                "Area transport on all NN ranks does not identify a natural path statistic or an "
                "individual second exponent and does not prove any saved-target decomposition."
            ),
            "saved_target_audit": "Not run: no partner statistic or target-matching construction is proposed.",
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
        "status": "ok", "round": 178, "bytes": len(raw),
        "sha256": hashlib.sha256(raw).hexdigest(), "summary": result["summary"],
    }, ensure_ascii=False, sort_keys=True, indent=2))


if __name__ == "__main__":
    main()
