#!/usr/bin/env python3
"""Round 174: Stump area on Simion's diagonal Boolean piece.

Simion encodes NC(B_n) by equal-cardinality pairs (L,R).  The fundamental
Boolean piece is {(S,S): S subset [n]}.  Writing T as the complement of S, its element is the
identity on S and has the signed cycle t_1 -> t_2 -> ... -> t_m -> -t_1 on
T={t_1<...<t_m}.  Its rank is m and its Stump area is 0 if T is empty, and
2*max(T)-|T| otherwise.  The area/rank generating function on this piece is

  1 + sum_{m=1}^n t^m sum_{h=m}^n binom(h-1,m-1) q^(2h-m).

A common-element cover changes rank by one but need not change area by one:
from the top S=empty, the fine-minus-coarse area delta is +1 for i<n and -1
for i=n.  The general parent-block local law explored in this round is NOT
promoted to a theorem here.  No partner candidate, saved target, or solver is
used.
"""
from __future__ import annotations

import argparse
import hashlib
import itertools
import json
import math
import sys
from collections import Counter, defaultdict
from pathlib import Path

from typeb.transport import kreweras_dual_area as kd

ROOT = Path(__file__).resolve().parents[3]
DEFAULT_WITNESS = ROOT / "见证" / "运输" / "simion-diagonal-boolean-area.json"
EXHAUSTIVE_MAX_ORDER = 6
DIAGONAL_EXHAUSTIVE_MAX_ORDER = 10
FORMULA_MAX_ORDER = 50


class VerificationError(ValueError):
    """A bracket, pair, area, rank, enumeration, or witness check failed."""


def require(condition: bool, message: object) -> None:
    if not condition:
        raise VerificationError(message)


def canonical_bytes(value: object) -> bytes:
    return (json.dumps(value, ensure_ascii=False, sort_keys=True,
                       separators=(",", ":")) + "\n").encode("utf-8")


def validate_order(n: int) -> None:
    require(type(n) is int and n >= 1, n)


def validate_subset(n: int, values, name: str = "subset") -> frozenset[int]:
    validate_order(n)
    result = frozenset(values)
    require(all(type(x) is int and 1 <= x <= n for x in result), (name, values))
    require(len(result) == len(tuple(values)), (name, "duplicate entries", values))
    return result


def validate_pair(n: int, L, R) -> tuple[frozenset[int], frozenset[int]]:
    left = validate_subset(n, L, "L")
    right = validate_subset(n, R, "R")
    require(len(left) == len(right), (n, L, R))
    return left, right


def transported_area(w: tuple[int, ...]) -> int:
    """Direct Stump transport: Brenti length after reversing negatives."""
    kd.validate_signed_permutation(w)
    return kd.coxeter_length(kd.reverse_negatives(w))


def compact_area(w: tuple[int, ...]) -> int:
    """Positive-subsequence inversions plus sum(p-1-w_p) over w_p<0."""
    kd.validate_signed_permutation(w)
    positive = [x for x in w if x > 0]
    inversions = sum(positive[i] > positive[j]
                     for i in range(len(positive))
                     for j in range(i + 1, len(positive)))
    return inversions + sum(p - 1 - w[p - 1]
                            for p in range(1, len(w) + 1) if w[p - 1] < 0)


def negative_absolute_values(w: tuple[int, ...]) -> tuple[int, ...]:
    kd.validate_signed_permutation(w)
    return tuple(-x for x in w if x < 0)


def pair_to_element(n: int, L, R) -> tuple[int, ...]:
    """Circular balanced-parenthesis realization of Simion's pair (L,R).

    At a point p, abs(p) in L opens a block and abs(p) in R closes the most
    recent open block.  A cut after a minimum prefix balance turns the circular
    word into an ordinary balanced word.  Signed opening locations, rather than
    absolute values, are the stack keys.
    """
    left, right = validate_pair(n, L, R)
    points = list(range(1, n + 1)) + list(range(-1, -n - 1, -1))
    balances = []
    balance = 0
    for point in points:
        balance += int(abs(point) in left) - int(abs(point) in right)
        balances.append(balance)
    require(balance == 0, (n, L, R, balance))
    cut = min(range(2 * n), key=lambda i: balances[i]) + 1
    sequence = points[cut:] + points[:cut]

    stack = [None]
    grouped = defaultdict(list)
    for point in sequence:
        value = abs(point)
        if value in left:
            stack.append(point)
        grouped[stack[-1]].append(point)
        if value in right:
            require(len(stack) > 1, (n, L, R, "unmatched right bracket", point))
            stack.pop()
    require(stack == [None], (n, L, R, "unclosed left brackets", stack))

    circular_order = {point: i for i, point in enumerate(points)}
    # The root key None can hold the unique zero block; it is not a sentinel
    # to discard.  Empty groups, if any, contribute no cycle.
    blocks = [sorted(block, key=circular_order.get)
              for block in grouped.values() if block]
    one_line = [0] * n
    for block in blocks:
        require(block, (n, L, R))
        for x, y in zip(block, block[1:] + block[:1]):
            if x > 0:
                one_line[x - 1] = y
            else:
                one_line[-x - 1] = -y
    result = tuple(one_line)
    kd.validate_signed_permutation(result)
    return result


def diagonal_element_from_complement(n: int, T) -> tuple[int, ...]:
    """The eta(S,S) element, parameterized by the complement T of S."""
    complement = sorted(validate_subset(n, T, "T"))
    one_line = list(range(1, n + 1))
    for x, y in zip(complement, complement[1:]):
        one_line[x - 1] = y
    if complement:
        one_line[complement[-1] - 1] = -complement[0]
    result = tuple(one_line)
    kd.validate_signed_permutation(result)
    return result


def diagonal_element(n: int, S) -> tuple[int, ...]:
    singles = validate_subset(n, S, "S")
    return diagonal_element_from_complement(n, set(range(1, n + 1)) - singles)


def diagonal_area_from_complement(T) -> int:
    values = tuple(sorted(T))
    require(len(values) == len(set(values)), T)
    require(all(type(x) is int and x >= 1 for x in values), T)
    return 0 if not values else 2 * values[-1] - len(values)


def diagonal_cover_delta(T, i: int) -> int:
    """Fine-minus-coarse area when common i is added to (S,S).

    Here T is the coarse complement and i must belong to T.  If T={i}, the
    delta is 1-2i.  If i is not max(T), it is +1.  If i=max(T) and |T|>=2,
    it is 1-2*(i-max(T minus {i})).
    """
    values = frozenset(T)
    require(values and i in values, (T, i))
    require(len(values) == len(tuple(T)), (T, "duplicate entries"))
    require(all(type(x) is int and x >= 1 for x in values), T)
    if len(values) == 1:
        return 1 - 2 * i
    maximum = max(values)
    if i < maximum:
        return 1
    require(i == maximum, (T, i))
    previous = max(values - {i})
    return 1 - 2 * (i - previous)


def all_subsets(n: int):
    validate_order(n)
    universe = tuple(range(1, n + 1))
    for size in range(n + 1):
        yield from itertools.combinations(universe, size)


def joint_formula_histogram(n: int) -> Counter:
    validate_order(n)
    result = Counter({(0, 0): 1})
    for rank in range(1, n + 1):
        for maximum in range(rank, n + 1):
            result[(2 * maximum - rank, rank)] += math.comb(maximum - 1, rank - 1)
    return result


def histogram_rows(histogram: Counter) -> list[list[int]]:
    return [[area, rank, histogram[(area, rank)]]
            for area, rank in sorted(histogram)]


def verify_order(n: int) -> dict:
    require(type(n) is int and 1 <= n <= EXHAUSTIVE_MAX_ORDER, n)
    elements = kd.nc_elements(n)
    expected_count = math.comb(2 * n, n)
    require(len(elements) == expected_count, (n, len(elements)))
    element_set = set(elements)
    for w in elements:
        negatives = negative_absolute_values(w)
        require(all(negatives[i] > negatives[i + 1] for i in range(len(negatives) - 1)),
                (n, w, negatives))
        require(compact_area(w) == transported_area(w), (n, w))
        require(kd.reflection_length(w) >= 0, (n, w))

    pair_images = {}
    diagonal_seen = 0
    universe = tuple(range(1, n + 1))
    for size in range(n + 1):
        for L_tuple in itertools.combinations(universe, size):
            for R_tuple in itertools.combinations(universe, size):
                w = pair_to_element(n, L_tuple, R_tuple)
                require(kd.is_noncrossing(w), (n, L_tuple, R_tuple, w))
                require(kd.reflection_length(w) == n - size,
                        (n, L_tuple, R_tuple, w))
                require((L_tuple, R_tuple) not in pair_images, (n, L_tuple, R_tuple))
                pair_images[(L_tuple, R_tuple)] = w
                if L_tuple == R_tuple:
                    diagonal_seen += 1
                    require(w == diagonal_element(n, L_tuple), (n, L_tuple, w))
                    T = tuple(sorted(set(universe) - set(L_tuple)))
                    require(transported_area(w) == diagonal_area_from_complement(T),
                            (n, L_tuple, w))
    require(len(pair_images) == expected_count, (n, len(pair_images)))
    require(set(pair_images.values()) == element_set, (n, "pair/NC mismatch"))
    require(diagonal_seen == 2 ** n, (n, diagonal_seen))
    return {
        "order": n,
        "signed_permutations_scanned": 2 ** n * math.factorial(n),
        "nc_count": len(elements),
        "pair_nc_bijection_checks": len(pair_images),
        "pair_rank_checks": len(pair_images),
        "negative_absolute_value_strict_descent_checks": len(elements),
        "compact_area_matches_direct_rev_checks": len(elements),
        "diagonal_pair_interface_checks": diagonal_seen,
    }


def verify_diagonal_order(n: int) -> dict:
    require(type(n) is int and 1 <= n <= DIAGONAL_EXHAUSTIVE_MAX_ORDER, n)
    histogram = Counter()
    universe = frozenset(range(1, n + 1))
    for T_tuple in all_subsets(n):
        T = frozenset(T_tuple)
        S = universe - T
        w = diagonal_element(n, S)
        require(kd.is_noncrossing(w), (n, S, w))
        require(compact_area(w) == transported_area(w), (n, S, w))
        area = transported_area(w)
        rank = kd.reflection_length(w)
        require(area == diagonal_area_from_complement(T), (n, S, T, area))
        require(rank == len(T), (n, S, T, rank))
        histogram[(area, rank)] += 1
    require(histogram == joint_formula_histogram(n), (n, histogram))

    cover_edges = 0
    delta_histogram = Counter()
    for T_tuple in all_subsets(n):
        if not T_tuple:
            continue
        T = frozenset(T_tuple)
        S = universe - T
        coarse = diagonal_element(n, S)
        coarse_area = transported_area(coarse)
        for i in sorted(T):
            fine = diagonal_element(n, S | {i})
            direct_delta = transported_area(fine) - coarse_area
            formula_delta = diagonal_cover_delta(T, i)
            require(direct_delta == formula_delta, (n, S, i, direct_delta, formula_delta))
            require(kd.reflection_length(fine) == kd.reflection_length(coarse) - 1,
                    (n, S, i))
            delta_histogram[direct_delta] += 1
            cover_edges += 1
    require(cover_edges == n * 2 ** (n - 1), (n, cover_edges))
    return {
        "order": n,
        "diagonal_elements_checked": 2 ** n,
        "cover_edges_checked": cover_edges,
        "joint_histogram": histogram_rows(histogram),
        "joint_formula_matches": True,
        "cover_delta_histogram": [[delta, delta_histogram[delta]]
                                  for delta in sorted(delta_histogram)],
        "zero_delta_cover_edges": delta_histogram[0],
    }


def verify_formula_replay() -> dict:
    representatives = 0
    top_edges = 0
    total_identities = 0
    rank_marginal_identities = 0
    for n in range(1, FORMULA_MAX_ORDER + 1):
        for rank in range(1, n + 1):
            for maximum in range(rank, n + 1):
                T = tuple(range(maximum - rank + 1, maximum + 1))
                w = diagonal_element_from_complement(n, T)
                expected = 2 * maximum - rank
                require(diagonal_area_from_complement(T) == expected, (n, T))
                require(transported_area(w) == expected, (n, T, w))
                require(compact_area(w) == expected, (n, T, w))
                require(kd.reflection_length(w) == rank, (n, T, w))
                representatives += 1
        coarse_T = frozenset(range(1, n + 1))
        coarse = diagonal_element_from_complement(n, coarse_T)
        coarse_area = transported_area(coarse)
        require(coarse_area == n, (n, coarse, coarse_area))
        for i in range(1, n + 1):
            fine = diagonal_element(n, {i})
            actual_delta = transported_area(fine) - coarse_area
            expected_delta = 1 if i < n else -1
            require(actual_delta == expected_delta, (n, i, actual_delta))
            require(diagonal_cover_delta(coarse_T, i) == expected_delta, (n, i))
            top_edges += 1
        formula = joint_formula_histogram(n)
        require(sum(formula.values()) == 2 ** n, (n, "total"))
        total_identities += 1
        for rank in range(n + 1):
            coefficient = sum(count for (area, r), count in formula.items() if r == rank)
            require(coefficient == math.comb(n, rank), (n, rank, coefficient))
            rank_marginal_identities += 1
    return {
        "order_range": [1, FORMULA_MAX_ORDER],
        "representative_cells_checked": representatives,
        "top_edges_checked": top_edges,
        "joint_total_identity_checks": total_identities,
        "rank_marginal_identity_checks": rank_marginal_identities,
        "representative_cell_rule": "T={h-m+1,...,h}, for 1<=m<=h<=n",
    }


def diagonal_record(n: int, S) -> dict:
    singles = frozenset(validate_subset(n, S, "S"))
    T = frozenset(range(1, n + 1)) - singles
    w = diagonal_element(n, singles)
    return {
        "S": sorted(singles),
        "T": sorted(T),
        "w": list(w),
        "area": transported_area(w),
        "rank": kd.reflection_length(w),
        "area_formula": diagonal_area_from_complement(T),
    }


def metadata() -> dict:
    return {
        "round": 174,
        "section": 180,
        "title": "Stump area on Simion's diagonal Boolean piece",
        "target_file_read": False,
        "saved_target_compared": False,
        "solver_used": False,
        "natural_area_partner_constructed": False,
        "individual_second_exponent_identified": False,
        "original_problem_solved": False,
        "literature_boundary": (
            "Simion's equal-cardinality (L,R) encoding, rank formula, common-element "
            "Boolean covers, and symmetric Boolean decomposition are explicit literature "
            "reproduction.  The compact NC area formula, diagonal area/rank formulas, "
            "joint generating function, and cover delta are project-internal analyses; "
            "public non-detection is not an external priority claim."
        ),
        "sources": [
            {
                "author": "Rodica Simion",
                "title": "Combinatorial statistics on type-B analogues of noncrossing partitions and restricted permutations",
                "publication": "Electronic Journal of Combinatorics 7 (2000), R9",
                "doi": "10.37236/1487",
                "public_copy": "https://www.combinatorics.org/ojs/index.php/eljc/article/view/v7i1r9",
                "used_for": "Equal-cardinality pairs, rank, common-element deletion, and Boolean pieces",
            },
            {
                "authors": ["Saul A. Blanco", "T. Kyle Petersen"],
                "title": "Counting Dyck paths by area and rank",
                "publication": "Annals of Combinatorics 18 (2014), 171-197; arXiv:1206.0803",
                "public_copy": "https://arxiv.org/abs/1206.0803",
                "used_for": "Type-A area/rank context and the distinction from Type-B simple length without rev",
            },
            {
                "author": "Christian Stump",
                "title": "More bijective Catalan combinatorics on permutations and on signed permutations",
                "public_copy": "https://arxiv.org/abs/0808.2822",
                "used_for": "Fixed transported-area convention area(w)=l_S(rev(w))",
            },
        ],
    }


def definitions() -> dict:
    return {
        "nc": "NC(B_n,c) for c=(2,3,...,n,-1), with K(w)=c w^(-1)",
        "transported_area": "l_S(rev(w)); rev reverses only the negative one-line subsequence",
        "compact_area": "inv(w_+) + sum_{p:w_p<0}(p-1-w_p)",
        "negative_entry_lemma": "On NC, the absolute values of negative one-line entries strictly decrease with position",
        "pair_model": "Equal-cardinality L,R subsets of [n]; circular L-open/R-close parentheses after a minimum-balance cut",
        "rank": "rk(eta(L,R))=n-|L|",
        "diagonal_piece": "B(empty,empty)={eta(S,S): S subset [n]}; T=[n]\\S",
        "diagonal_element": "w(i)=i on S; on T={t_1<...<t_m}, w(t_r)=t_(r+1) for r<m and w(t_m)=-t_1",
        "diagonal_area": "0 if T is empty; otherwise 2*max(T)-|T|",
        "diagonal_rank": "|T|",
        "joint_generating_function": "1+sum_{m=1}^n t^m sum_{h=m}^n binom(h-1,m-1)q^(2h-m)",
        "cover_direction": "delta is fine eta(S∪{i},S∪{i}) minus coarse eta(S,S), for i in T",
    }


def arbitrary_order_results() -> dict:
    return {
        "compact_area_formula": "area(w)=inv(w_+)+sum_{p:w_p<0}(p-1-w_p) for every NC element w",
        "diagonal_area_and_rank": "area=0,rank=0 if T=empty; otherwise area=2*max(T)-|T| and rank=|T|",
        "joint_generating_function": "1+sum_{m=1}^n t^m sum_{h=m}^n binom(h-1,m-1)q^(2h-m)",
        "cover_delta_fine_minus_coarse": (
            "For nonempty T and i in T: 1-2i if T={i}; +1 if i<max(T); "
            "and 1-2*(max(T)-max(T\\{i})) if i=max(T) and |T|>=2"
        ),
        "top_edge_deltas": "At S=empty, delta=+1 for every i<n and delta=-1 for i=n, for every n>=2",
        "scope": "Only the diagonal Boolean piece is a theorem; the general parent-block local law is not promoted",
    }


def build_analysis() -> dict:
    orders = [verify_order(n) for n in range(1, EXHAUSTIVE_MAX_ORDER + 1)]
    diagonal_orders = [verify_diagonal_order(n)
                       for n in range(1, DIAGONAL_EXHAUSTIVE_MAX_ORDER + 1)]
    replay = verify_formula_replay()
    order_three = [diagonal_record(3, S) for S in all_subsets(3)]
    top_four = []
    coarse = diagonal_element(4, set())
    for i in range(1, 5):
        fine = diagonal_element(4, {i})
        top_four.append({
            "i": i,
            "coarse_w": list(coarse),
            "fine_w": list(fine),
            "coarse_area": transported_area(coarse),
            "fine_area": transported_area(fine),
            "fine_minus_coarse": transported_area(fine) - transported_area(coarse),
        })
    require([row["fine_minus_coarse"] for row in top_four] == [1, 1, 1, -1], top_four)
    return {
        "metadata": metadata(),
        "definitions": definitions(),
        "arbitrary_order_results": arbitrary_order_results(),
        "exhaustive_nc_orders": orders,
        "diagonal_exhaustive_orders": diagonal_orders,
        "formula_replay": replay,
        "order_three_diagonal_records": order_three,
        "order_four_top_cover_records": top_four,
        "summary": {
            "exhaustive_order_range": [1, EXHAUSTIVE_MAX_ORDER],
            "diagonal_exhaustive_order_range": [1, DIAGONAL_EXHAUSTIVE_MAX_ORDER],
            "formula_order_range": [1, FORMULA_MAX_ORDER],
            "signed_permutations_scanned": sum(row["signed_permutations_scanned"] for row in orders),
            "nc_elements_checked": sum(row["nc_count"] for row in orders),
            "pair_nc_bijection_checks": sum(row["pair_nc_bijection_checks"] for row in orders),
            "compact_area_checks": sum(row["compact_area_matches_direct_rev_checks"] for row in orders),
            "diagonal_elements_checked": sum(row["diagonal_elements_checked"] for row in diagonal_orders),
            "diagonal_cover_edges_checked": sum(row["cover_edges_checked"] for row in diagonal_orders),
            "representative_cells_checked": replay["representative_cells_checked"],
            "top_edges_checked": replay["top_edges_checked"],
            "diagonal_area_formula_proved": "every n>=1 and every S subset [n]",
            "diagonal_joint_formula_proved": "every n>=1",
            "diagonal_cover_delta_proved": "every diagonal common-element cover",
            "general_parent_block_law_promoted_to_theorem": False,
            "saved_target_coefficients_used": False,
            "natural_area_partner_constructed": False,
            "actual_individual_second_exponent_identified": False,
            "arbitrary_order_saved_target_proved": False,
            "complete_target_decomposition_constructed": False,
            "original_problem_solved": False,
        },
        "evidence_boundary": {
            "arbitrary_order_results": [
                "strict descent of negative absolute values on NC",
                "the compact positive-subsequence area formula on all NC elements",
                "the diagonal area and rank formulas",
                "the diagonal joint area/rank generating function",
                "the diagonal common-element cover delta and its two signs at the top",
            ],
            "finite_computation": (
                "Orders 1 through 6 exhaust all 50362 signed permutations and 1274 NC "
                "elements, and check the pair bijection and compact area formula.  The "
                "diagonal piece is exhausted through order 10.  Formula replay through "
                "order 50 is computational verification, not a substitute for proof."
            ),
            "scope_refinement": (
                "A general parent-block formula observed during exploration is excluded "
                "from the theorem and witness checks because its two-point and symmetric "
                "degeneracies were not needed for the proved diagonal statement."
            ),
            "not_a_partner_result": (
                "The diagonal piece has only 2^n of the binom(2n,n) NC elements.  Its "
                "joint polynomial is an exact local transport formula, not a full "
                "area-partner candidate or a target-matching claim."
            ),
            "saved_target_audit": "Not run: no partner statistic or target-matching construction is proposed.",
            "stop_rule": (
                "Do not scan Simion's other statistics, parent-block patches, or endpoint "
                "repairs to manufacture a candidate from this local closed form."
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
        "status": "ok", "round": 174, "bytes": len(raw),
        "sha256": hashlib.sha256(raw).hexdigest(), "summary": result["summary"],
    }, ensure_ascii=False, sort_keys=True, indent=2))


if __name__ == "__main__":
    main()
