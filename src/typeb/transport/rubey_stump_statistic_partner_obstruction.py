#!/usr/bin/env python3
"""Round 184: the source-fixed RS rank/nesting statistics are not area partners.

The zero-area NC element has rank and nesting zero, whereas every area partner
must have value n^2 there.  Rank also has n^2 rank-one elements, while the
area-one fiber has n elements.  Full and near-full families give exact nesting
formulas through shift arcs and the short-arc exclusion.  NN crossings are
identified with NC nestings by round 183, so changing to the NN side does not
remove the obstruction.  No saved target or solver is consulted.
"""
from __future__ import annotations

import argparse
from collections import Counter
import hashlib
import itertools
import json
import math
import sys
from pathlib import Path

from typeb.transport import kreweras_dual_area as kd
from typeb.transport import mamede_rank_one_area as rank1
from typeb.transport import mamede_rubey_stump_bijection as rs
from typeb.transport import mamede_rubey_stump_explicit_inverse as inverse

ROOT = Path(__file__).resolve().parents[3]
DEFAULT_WITNESS = ROOT / "见证" / "运输" / "rubey-stump-statistic-partner-obstruction.json"
EXHAUSTIVE_MAX_ORDER = 6
FORMULA_REPLAY_ORDERS = tuple(range(1, 11)) + (20, 50)


class VerificationError(ValueError):
    """A statistic, arc formula, marginal, round-trip, or witness check failed."""


def require(condition: bool, message: object) -> None:
    if not condition:
        raise VerificationError(message)


def canonical_bytes(value: object) -> bytes:
    return (json.dumps(value, ensure_ascii=False, sort_keys=True,
                       separators=(",", ":")) + "\n").encode("utf-8")


def validate_order(n: int) -> None:
    require(type(n) is int and n >= 1, n)


def choose(n: int, k: int) -> int:
    return math.comb(n, k) if 0 <= k <= n else 0


def endpoint_permutation(n: int, family: str) -> tuple[int, ...]:
    validate_order(n)
    require(family in ("zero", "full", "high"), family)
    if family == "zero":
        return kd.identity(n)
    if family == "full":
        return kd.reverse_negatives(kd.longest_element(n))
    require(n >= 2, (family, n))
    return (1,) + tuple(range(-n, -1))


def expected_area(n: int, family: str) -> int:
    return {"zero": 0, "full": n * n, "high": n * n - 1}[family]


def expected_rank(n: int, family: str) -> int:
    return {"zero": 0, "full": (n + 1) // 2, "high": n // 2}[family]


def expected_nesting(n: int, family: str) -> int:
    if family == "zero":
        return 0
    if family == "full":
        return (n - 1) // 2 if n % 2 else 0
    require(family == "high" and n >= 2, (family, n))
    return (n - 2) // 2 if n % 2 == 0 else 0


def necessary_partner_value(n: int, family: str) -> int:
    return {"zero": n * n, "full": 0, "high": 1}[family]


def arc_structure(n: int, family: str, partition) -> dict:
    """Verify the shift-arc classification, including every special exclusion."""
    require(family in ("full", "high"), family)
    length = n if family == "full" else n - 1
    label_shift = n + 1 if family == "full" else n
    position_shift = n + 1 if family == "full" else n + 2
    zero_opener = ((n + 1) // 2 if n % 2 else None) if family == "full" else (
        n // 2 if n % 2 == 0 else None)
    expected = []
    for i in range(1, length + 1):
        if i == zero_opener:
            expected.extend(((i, 0), (0, -i)))
        else:
            expected.append((i, i - label_shift))
    arcs = inverse.nesting_arcs(n, partition)
    require(Counter(arcs) == Counter(expected), (n, family, arcs, expected))
    order = list(range(1, n + 1)) + [0] + list(range(-n, 0))
    position = {x: i for i, x in enumerate(order)}
    require(all(position[i - label_shift] - position[i] == position_shift
                for i in range(1, length + 1) if i != zero_opener),
            (n, family, label_shift, position_shift))
    related = []
    counted = []
    excluded = []
    for left, right in itertools.combinations(arcs, 2):
        if inverse.endpoints_related("nesting", n, left, right):
            related.append((left, right))
            if inverse.specially_excluded("nesting", left, right):
                excluded.append((left, right))
            else:
                counted.append((left, right))
    require(len(related) == len(counted) + len(excluded), (n, family))
    require(len(counted) == expected_nesting(n, family),
            (n, family, counted, expected_nesting(n, family)))
    counted_openers = []
    excluded_openers = []
    if zero_opener is None:
        require(not related, (n, family, related))
    else:
        positive_zero_arc = (zero_opener, 0)
        negative_zero_arc = (0, -zero_opener)
        require(all(pair == ((i, i - label_shift), positive_zero_arc)
                    for pair in counted for i in [pair[0][0]]),
                (n, family, counted))
        require(all(pair == (negative_zero_arc, (i, i - label_shift))
                    for pair in excluded for i in [pair[1][0]]),
                (n, family, excluded))
        counted_openers = [pair[0][0] for pair in counted]
        excluded_openers = [pair[1][0] for pair in excluded]
        require(counted_openers == list(range(1, zero_opener)),
                (n, family, counted_openers))
        require(excluded_openers == list(range(zero_opener + 1, length + 1)),
                (n, family, excluded_openers))
    crossings, nestings = inverse.crossings_and_nestings(n, partition)
    require(crossings == 0 and nestings == len(counted),
            (n, family, crossings, nestings, counted))
    return {
        "arc_rule": "arcs (i,i-label_shift), equivalently positional arcs (i,position_shift+i)",
        "label_shift": label_shift,
        "position_shift": position_shift,
        "mixed_arc_index_range": [1, length],
        "zero_opener": zero_opener,
        "nesting_arc_count": len(arcs),
        "geometric_nesting_pair_count": len(related),
        "special_excluded_pair_count": len(excluded),
        "counted_positive_openers": counted_openers,
        "special_excluded_mixed_openers": excluded_openers,
        "counted_nestings": len(counted),
    }


def family_replay(n: int, family: str) -> dict:
    w = endpoint_permutation(n, family)
    require(kd.is_noncrossing(w), (n, family, w))
    alpha, rs_nc, rs_nn, trace = inverse.explicit_inverse_parts(w)
    cr_nc, ne_nc = inverse.crossings_and_nestings(n, rs_nc)
    cr_nn, ne_nn = inverse.crossings_and_nestings(n, rs_nn)
    area = rank1.transported_area(w)
    rank = kd.reflection_length(w)
    require(cr_nc == 0 and ne_nn == 0 and ne_nc == cr_nn,
            (n, family, cr_nc, ne_nc, cr_nn, ne_nn))
    require(rank == len(alpha) == expected_rank(n, family),
            (n, family, rank, len(alpha), expected_rank(n, family)))
    require(area == expected_area(n, family), (n, family, area))
    require(ne_nc == expected_nesting(n, family),
            (n, family, ne_nc, expected_nesting(n, family)))
    necessary = necessary_partner_value(n, family)
    result = {
        "order": n,
        "family": family,
        "w": list(w),
        "area": area,
        "rank": rank,
        "nc_nesting": ne_nc,
        "nn_crossing_after_explicit_inverse": cr_nn,
        "necessary_partner_value": necessary,
        "rank_necessary_endpoint_passes": rank == necessary,
        "nesting_necessary_endpoint_passes": ne_nc == necessary,
        "rs_nc_partition": [list(block) for block in rs_nc],
    }
    if family != "zero":
        result["arc_structure"] = arc_structure(n, family, rs_nc)
    else:
        require(rs_rs_empty(rs_nc), (n, rs_nc))
        result["arc_structure"] = {
            "arc_rule": "singleton blocks only",
            "nesting_arc_count": 0,
            "geometric_nesting_pair_count": 0,
            "special_excluded_pair_count": 0,
            "counted_nestings": 0,
        }
    return result


def rs_rs_empty(partition) -> bool:
    return rs.rs_openers_closers(len(partition) // 2, partition) == (frozenset(), frozenset())


def first_asymmetry(counter: Counter) -> list[int] | None:
    for (area, statistic), multiplicity in sorted(counter.items()):
        if multiplicity != counter[statistic, area]:
            return [area, statistic, multiplicity, counter[statistic, area]]
    return None


def verify_order(n: int) -> dict:
    """Finite full-NC verification; never a substitute for the general proof."""
    validate_order(n)
    require(n <= EXHAUSTIVE_MAX_ORDER, n)
    area_marginal = Counter()
    rank_marginal = Counter()
    nesting_marginal = Counter()
    area_rank = Counter()
    area_nesting = Counter()
    nc = kd.nc_elements(n)
    for w in nc:
        alpha, rs_nc, rs_nn, trace = inverse.explicit_inverse_parts(w)
        area = rank1.transported_area(w)
        rank = kd.reflection_length(w)
        cr_nc, ne_nc = inverse.crossings_and_nestings(n, rs_nc)
        cr_nn, ne_nn = inverse.crossings_and_nestings(n, rs_nn)
        require(cr_nc == 0 and ne_nn == 0 and ne_nc == cr_nn,
                (n, w, cr_nc, ne_nc, cr_nn, ne_nn))
        require(rank == len(alpha), (n, w, rank, alpha))
        require(rank == len(trace["closers"]) +
                (len(trace["openers"]) - len(trace["closers"]) +
                 (len(trace["openers"]) - len(trace["closers"])) % 2) // 2,
                (n, w, rank, trace))
        area_marginal[area] += 1
        rank_marginal[rank] += 1
        nesting_marginal[ne_nc] += 1
        area_rank[area, rank] += 1
        area_nesting[area, ne_nc] += 1
    require(len(nc) == math.comb(2 * n, n), (n, len(nc)))
    require([rank_marginal[k] for k in range(n + 1)] ==
            [choose(n, k) ** 2 for k in range(n + 1)], (n, rank_marginal))
    require(area_marginal[1] == n and rank_marginal[1] == n * n,
            (n, area_marginal, rank_marginal))
    rank_marginal_match = rank_marginal == area_marginal
    require(rank_marginal_match == (n == 1), (n, rank_marginal_match))
    return {
        "order": n,
        "nc_elements_checked": len(nc),
        "signed_permutations_scanned": 2 ** n * math.factorial(n),
        "nc_nesting_to_nn_crossing_checks": len(nc),
        "rank_reflection_and_configuration_checks": len(nc),
        "rank_configuration_formula_checks": len(nc),
        "area_marginal": [[k, area_marginal[k]] for k in range(n * n + 1)],
        "rank_marginal": [[k, rank_marginal[k]] for k in range(n + 1)],
        "nesting_marginal": [[k, nesting_marginal[k]] for k in sorted(nesting_marginal)],
        "area_one_coefficient": area_marginal[1],
        "rank_one_coefficient": rank_marginal[1],
        "rank_marginal_equals_area_marginal": rank_marginal_match,
        "area_rank_joint_is_symmetric": first_asymmetry(area_rank) is None,
        "area_rank_first_asymmetry": first_asymmetry(area_rank),
        "area_nesting_joint_is_symmetric": first_asymmetry(area_nesting) is None,
        "area_nesting_first_asymmetry": first_asymmetry(area_nesting),
    }


def metadata() -> dict:
    return {
        "round": 184,
        "section": 190,
        "date": "2026-12-07",
        "title": "Rubey--Stump source-fixed statistic partner obstruction",
        "scope": (
            "Only reflection rank and the source-fixed NC nesting / NN crossing statistic are audited. "
            "No weighted, complemented, rank-adjusted, or endpoint-patched variant is proposed."
        ),
        "literature": [
            {
                "authors": "Martin Rubey and Christian Stump",
                "work": "Crossings and nestings in set partitions of classical types",
                "used_for": "Type B nesting/crossing definitions, short-arc exclusion, and NC-to-NN ne-to-cr transport",
                "url": "https://arxiv.org/abs/0904.1097v2",
            },
            {
                "author": "Christos A. Athanasiadis",
                "work": "On noncrossing and nonnesting partitions for classical reflection groups",
                "used_for": "Rank-stratified NN antichain model and binomial-square rank counts",
                "url": "https://www.combinatorics.org/ojs/index.php/eljc/article/view/v5i1r42",
            },
        ],
        "target_file_read": False,
        "saved_target_compared": False,
        "solver_used": False,
        "printed_inverse_g_called": False,
        "printed_inverse_g_repaired": False,
        "third_party_full_text_added_to_repository": False,
        "github_uploaded": False,
        "old_formal_witnesses_modified": False,
    }


def arbitrary_order_theorem() -> dict:
    return {
        "necessary_values": (
            "Unique zero-area, full-area, and (for n>=2) near-full paths force any area partner s to satisfy "
            "s(Z_n)=n^2, s(F_n)=0, and s(H_n)=1. These follow from uniqueness and q,t symmetry, not a saved target."
        ),
        "zero_endpoint_obstruction": (
            "For every n>=1, the zero-area NC representative is the identity. Its RS partition has only singleton "
            "blocks, its reflection rank is zero, and its nesting number is zero. Hence neither rank nor nesting "
            "has the forced value n^2. The same nesting values occur for NN crossings after the explicit inverse."
        ),
        "rank_marginal_obstruction": (
            "The rank-k NN antichains and their NC images number binom(n,k)^2. Thus the rank marginal is "
            "sum_k binom(n,k)^2 t^k. If rank were an area partner, q,t symmetry would equate this with the area "
            "marginal. But the t^1 coefficients are n^2 and n respectively, a contradiction for every n>=2."
        ),
        "full_nesting_formula": (
            "For the full-area NC representative, ne_NC=0 for even n and (n-1)/2 for odd n; rank=(n+1)//2. "
            "In nesting order the mixed arcs are (i,i-(n+1)); at odd n the middle arc is replaced by (a,0),(0,-a), "
            "a=(n+1)/2. Mixed-mixed pairs do not nest. Exactly the a-1 positive-side zero-arc pairs count, while "
            "the negative-side geometric pairs are short-arc exclusions."
        ),
        "near_full_nesting_formula": (
            "For n>=2 and the unique near-full representative w=(1,-n,...,-2), ne_NC=0 for odd n and (n-2)/2 "
            "for even n; rank=n//2. Here mixed arcs are (i,i-n), with positional shift n+2; at even n the middle arc is replaced by "
            "(a,0),(0,-a), a=n/2. Exactly a-1 positive-side pairs count and the negative-side pairs are excluded."
        ),
        "conclusion": (
            "For every n>=1, neither reflection rank nor source-fixed NC nesting is an area partner; transporting "
            "nesting to NN crossing gives the same exclusion. The full and near-full formulas are additional "
            "closed-form certificates, not repairs or candidate adjustments."
        ),
        "proved_for_all_n_at_least": 1,
        "finite_enumeration_used_in_proof": False,
        "uses_printed_inverse_g": False,
        "repairs_printed_inverse_g": False,
    }


def build_analysis() -> dict:
    finite = [verify_order(n) for n in range(1, EXHAUSTIVE_MAX_ORDER + 1)]
    families = [family_replay(n, family)
                for n in FORMULA_REPLAY_ORDERS for family in ("zero", "full")]
    families.extend(family_replay(n, "high")
                    for n in FORMULA_REPLAY_ORDERS if n >= 2)
    total = sum(row["nc_elements_checked"] for row in finite)
    require(total == 1274, total)
    require(all(not row["area_nesting_joint_is_symmetric"] for row in finite), finite)
    require(all(row["area_rank_joint_is_symmetric"] == (row["order"] == 1)
                for row in finite), finite)
    zero = [family_replay(n, "zero") for n in (1, 2, 3, 20, 50)]
    require(all(row["rank"] == row["nc_nesting"] == 0 and
                not row["rank_necessary_endpoint_passes"] and
                not row["nesting_necessary_endpoint_passes"] for row in zero), zero)
    return {
        "metadata": metadata(),
        "arbitrary_order_theorem": arbitrary_order_theorem(),
        "finite_verification": finite,
        "closed_form_family_replays": families,
        "summary": {
            "source_fixed_rank_and_nesting_excluded_for_all_n_at_least": 1,
            "nn_crossing_excluded_by_exact_transport": True,
            "rank_marginal_obstruction_for_all_n_at_least": 2,
            "exhaustive_orders": list(range(1, EXHAUSTIVE_MAX_ORDER + 1)),
            "nc_elements_checked_per_order_sum": total,
            "signed_permutations_scanned_for_nc": sum(
                row["signed_permutations_scanned"] for row in finite),
            "nc_nesting_to_nn_crossing_checks": total,
            "rank_reflection_and_configuration_checks": total,
            "rank_configuration_formula_checks": total,
            "closed_form_family_replay_orders": list(FORMULA_REPLAY_ORDERS),
            "closed_form_family_records": len(families),
            "saved_target_coefficients_used": False,
            "solver_used": False,
            "printed_inverse_g_used": False,
            "printed_inverse_g_repaired": False,
            "natural_area_partner_constructed": False,
            "actual_individual_second_exponent_identified": False,
            "arbitrary_order_saved_target_proved": False,
            "complete_target_decomposition_constructed": False,
            "original_problem_solved": False,
        },
        "evidence_boundary": {
            "arbitrary_order": (
                "The exclusions use unique path endpoints, q,t symmetry, explicit cycle partitions, the shift-arc "
                "classification, and binomial-square rank counts. Exhaustion through order six and family replays "
                "through order fifty are checks, not the proof."
            ),
            "scope": (
                "Only the named source-fixed statistics are excluded. No statement excludes every function of the "
                "complete RS configuration, every nonlinear functional, or every future independent construction."
            ),
            "original_problem": (
                "No natural area partner, individual second exponent, saved-target decomposition, or q,t symmetry "
                "mechanism is constructed. The original problem remains unsolved."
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
        "status": "ok", "round": 184, "bytes": len(raw),
        "sha256": hashlib.sha256(raw).hexdigest(), "summary": result["summary"],
    }, ensure_ascii=False, sort_keys=True, indent=2))


if __name__ == "__main__":
    main()
