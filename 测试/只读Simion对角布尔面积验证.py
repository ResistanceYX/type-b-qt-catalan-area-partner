#!/usr/bin/env python3
"""Round 174 independent, standard-library-only, no-file-I/O verifier.

The forward bracket construction is deliberately not used.  Instead, NC
elements are enumerated from signed permutations and Simion/Reiner pairs are
recovered by repeatedly removing an outermost contiguous nonzero block.  The
printed canonical JSON is the complete witness object, rebuilt independently.
"""
from __future__ import annotations

import itertools
import json
import math
import sys
from collections import Counter

EXHAUSTIVE_MAX_ORDER = 6
DIAGONAL_EXHAUSTIVE_MAX_ORDER = 10
FORMULA_MAX_ORDER = 50


class VerificationError(ValueError):
    pass


def require(condition: bool, message: object) -> None:
    if not condition:
        raise VerificationError(message)


def canonical_bytes(value: object) -> bytes:
    return (json.dumps(value, ensure_ascii=False, sort_keys=True,
                       separators=(",", ":")) + "\n").encode("utf-8")


def validate_order(n: int) -> None:
    require(type(n) is int and n >= 1, n)


def validate_subset(n: int, values, name="subset") -> frozenset[int]:
    validate_order(n)
    items = tuple(values)
    result = frozenset(items)
    require(len(result) == len(items), (name, "duplicate entries", items))
    require(all(type(x) is int and 1 <= x <= n for x in result), (name, items))
    return result


def validate_w(w: tuple[int, ...]) -> int:
    require(type(w) is tuple and len(w) >= 1, w)
    require(all(type(x) is int and x != 0 for x in w), w)
    require(sorted(abs(x) for x in w) == list(range(1, len(w) + 1)), w)
    return len(w)


def apply_w(w: tuple[int, ...], i: int) -> int:
    n = validate_w(w)
    require(type(i) is int and 1 <= abs(i) <= n, (w, i))
    return w[i - 1] if i > 0 else -w[-i - 1]


def signed_permutations(n: int):
    validate_order(n)
    for values in itertools.permutations(range(1, n + 1)):
        for signs in itertools.product((1, -1), repeat=n):
            yield tuple(x * sign for x, sign in zip(values, signs))


def inverse(w: tuple[int, ...]) -> tuple[int, ...]:
    n = validate_w(w)
    result = []
    for i in range(1, n + 1):
        j = next(j for j in range(1, n + 1) if abs(apply_w(w, j)) == i)
        result.append(j if apply_w(w, j) == i else -j)
    return tuple(result)


def compose(w: tuple[int, ...], v: tuple[int, ...]) -> tuple[int, ...]:
    require(validate_w(w) == validate_w(v), (w, v))
    return tuple(apply_w(w, apply_w(v, i)) for i in range(1, len(w) + 1))


def coxeter(n: int) -> tuple[int, ...]:
    validate_order(n)
    return tuple(range(2, n + 1)) + (-1,)


def reflection_length(w: tuple[int, ...]) -> int:
    n = validate_w(w)
    seen = set()
    paired = 0
    for start in range(1, n + 1):
        if start in seen:
            continue
        x = start
        while x not in seen:
            seen.add(x)
            seen.add(-x)
            x = apply_w(w, x)
        require(x in (start, -start), (w, start, x))
        paired += int(x == start)
    return n - paired


def kreweras(w: tuple[int, ...]) -> tuple[int, ...]:
    return compose(coxeter(len(w)), inverse(w))


def is_nc(w: tuple[int, ...]) -> bool:
    n = validate_w(w)
    return reflection_length(w) + reflection_length(kreweras(w)) == n


def nc_elements(n: int) -> list[tuple[int, ...]]:
    return [w for w in signed_permutations(n) if is_nc(w)]


def rev(w: tuple[int, ...]) -> tuple[int, ...]:
    validate_w(w)
    negative = iter([x for x in w if x < 0][::-1])
    return tuple(next(negative) if x < 0 else x for x in w)


def inversions(w: tuple[int, ...]) -> int:
    validate_w(w)
    return sum(w[i] > w[j] for i in range(len(w)) for j in range(i + 1, len(w)))


def area(w: tuple[int, ...]) -> int:
    image = rev(w)
    return inversions(image) - sum(x for x in image if x < 0)


def compact_area(w: tuple[int, ...]) -> int:
    validate_w(w)
    positive = [x for x in w if x > 0]
    return (sum(positive[i] > positive[j]
                for i in range(len(positive)) for j in range(i + 1, len(positive)))
            + sum(p - 1 - w[p - 1] for p in range(1, len(w) + 1) if w[p - 1] < 0))


def negative_absolute_values(w: tuple[int, ...]) -> tuple[int, ...]:
    validate_w(w)
    return tuple(-x for x in w if x < 0)


def diagonal_element_from_complement(n: int, T) -> tuple[int, ...]:
    values = sorted(validate_subset(n, T, "T"))
    result = list(range(1, n + 1))
    for x, y in zip(values, values[1:]):
        result[x - 1] = y
    if values:
        result[values[-1] - 1] = -values[0]
    answer = tuple(result)
    validate_w(answer)
    return answer


def diagonal_element(n: int, S) -> tuple[int, ...]:
    singles = validate_subset(n, S, "S")
    return diagonal_element_from_complement(n, set(range(1, n + 1)) - singles)


def diagonal_area_from_complement(T) -> int:
    items = tuple(T)
    values = tuple(sorted(items))
    require(len(values) == len(set(values)), T)
    require(all(type(x) is int and x >= 1 for x in values), T)
    return 0 if not values else 2 * values[-1] - len(values)


def diagonal_cover_delta(T, i: int) -> int:
    items = tuple(T)
    values = frozenset(items)
    require(len(values) == len(items), (T, "duplicate entries"))
    require(all(type(x) is int and x >= 1 for x in values), T)
    require(values and i in values, (T, i))
    if len(values) == 1:
        return 1 - 2 * i
    maximum = max(values)
    if i < maximum:
        return 1
    require(i == maximum, (T, i))
    return 1 - 2 * (i - max(values - {i}))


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
    return [[a, r, histogram[(a, r)]] for a, r in sorted(histogram)]


def orbit_blocks(w: tuple[int, ...]) -> list[tuple[int, ...]]:
    n = validate_w(w)
    unseen = set(range(1, n + 1)) | set(range(-n, 0))
    result = []
    while unseen:
        start = min(unseen, key=lambda x: (abs(x), x))
        block = []
        x = start
        while x not in block:
            require(x in unseen, (w, start, x))
            block.append(x)
            unseen.remove(x)
            x = apply_w(w, x)
        require(x == start, (w, start, x))
        result.append(tuple(block))
    return result


def extract_pair(w: tuple[int, ...]) -> tuple[tuple[int, ...], tuple[int, ...]]:
    """Recover (L,R) by Reiner's outermost-block deletion, without brackets."""
    n = validate_w(w)
    points = list(range(1, n + 1)) + list(range(-1, -n - 1, -1))
    order = {point: i for i, point in enumerate(points)}
    blocks = [tuple(sorted(block, key=order.get)) for block in orbit_blocks(w)]
    remaining = set(points)
    left = []
    right = []
    while True:
        current = sorted(remaining, key=order.get)
        candidates = []
        for block in blocks:
            if not block or not set(block) <= remaining:
                continue
            if frozenset(-x for x in block) == frozenset(block):
                continue
            size = len(block)
            starts = [order[x] for x in block]
            # Indices in current and in the original circle have the same order.
            position = {x: j for j, x in enumerate(current)}
            for first in block:
                start = position[first]
                k = block.index(first)
                rotated = block[k:] + block[:k]
                if all(current[(start + j) % len(current)] == rotated[j]
                       for j in range(size)):
                    candidates.append((start, block))
                    break
        if not candidates:
            break
        _, chosen = min(candidates, key=lambda item: (item[0], item[1]))
        left.append(abs(chosen[0]))
        right.append(abs(chosen[-1]))
        remaining.difference_update(chosen)
        remaining.difference_update(-x for x in chosen)
    require(all(frozenset(-x for x in block) == frozenset(block)
                or not (set(block) & remaining) for block in blocks),
            (w, "nonzero block remains"))
    require(not remaining or len(remaining) % 2 == 0, (w, remaining))
    require(len(left) == len(right), (w, left, right))
    return tuple(sorted(left)), tuple(sorted(right))


def verify_order(n: int) -> dict:
    require(type(n) is int and 1 <= n <= EXHAUSTIVE_MAX_ORDER, n)
    elements = nc_elements(n)
    expected_count = math.comb(2 * n, n)
    require(len(elements) == expected_count, (n, len(elements)))
    recovered = {}
    diagonal_seen = 0
    universe = tuple(range(1, n + 1))
    for w in elements:
        negatives = negative_absolute_values(w)
        require(all(negatives[i] > negatives[i + 1] for i in range(len(negatives) - 1)),
                (n, w, negatives))
        require(compact_area(w) == area(w), (n, w))
        L, R = extract_pair(w)
        require(len(L) == len(R), (n, w, L, R))
        require(set(L) <= set(universe) and set(R) <= set(universe), (n, w, L, R))
        require((L, R) not in recovered, (n, w, L, R))
        recovered[(L, R)] = w
        require(reflection_length(w) == n - len(L), (n, w, L, R))
        if L == R:
            diagonal_seen += 1
            require(w == diagonal_element(n, L), (n, L, w))
            T = tuple(sorted(set(universe) - set(L)))
            require(area(w) == diagonal_area_from_complement(T), (n, L, w))
    expected_pairs = {
        (L, R)
        for size in range(n + 1)
        for L in itertools.combinations(universe, size)
        for R in itertools.combinations(universe, size)
    }
    require(set(recovered) == expected_pairs, (n, "Recovered pairs are not exhaustive"))
    require(diagonal_seen == 2 ** n, (n, diagonal_seen))
    return {
        "order": n,
        "signed_permutations_scanned": 2 ** n * math.factorial(n),
        "nc_count": len(elements),
        "pair_nc_bijection_checks": len(recovered),
        "pair_rank_checks": len(recovered),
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
        require(is_nc(w), (n, S, w))
        direct_area = area(w)
        require(compact_area(w) == direct_area, (n, S, w))
        require(direct_area == diagonal_area_from_complement(T), (n, S, T, direct_area))
        rank = reflection_length(w)
        require(rank == len(T), (n, S, T, rank))
        histogram[(direct_area, rank)] += 1
    require(histogram == joint_formula_histogram(n), (n, histogram))

    cover_edges = 0
    delta_histogram = Counter()
    for T_tuple in all_subsets(n):
        if not T_tuple:
            continue
        T = frozenset(T_tuple)
        S = universe - T
        coarse = diagonal_element(n, S)
        coarse_area = area(coarse)
        for i in sorted(T):
            fine = diagonal_element(n, S | {i})
            direct_delta = area(fine) - coarse_area
            require(direct_delta == diagonal_cover_delta(T, i), (n, S, i, direct_delta))
            require(reflection_length(fine) == reflection_length(coarse) - 1, (n, S, i))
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
                require(area(w) == expected, (n, T, w))
                require(compact_area(w) == expected, (n, T, w))
                require(reflection_length(w) == rank, (n, T, w))
                representatives += 1
        coarse_T = frozenset(range(1, n + 1))
        coarse = diagonal_element_from_complement(n, coarse_T)
        coarse_area = area(coarse)
        require(coarse_area == n, (n, coarse, coarse_area))
        for i in range(1, n + 1):
            fine = diagonal_element(n, {i})
            actual_delta = area(fine) - coarse_area
            expected_delta = 1 if i < n else -1
            require(actual_delta == expected_delta, (n, i, actual_delta))
            require(diagonal_cover_delta(coarse_T, i) == expected_delta, (n, i))
            top_edges += 1
        formula = joint_formula_histogram(n)
        require(sum(formula.values()) == 2 ** n, (n, "total"))
        total_identities += 1
        for rank in range(n + 1):
            coefficient = sum(count for (a, r), count in formula.items() if r == rank)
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
    singles = validate_subset(n, S, "S")
    T = frozenset(range(1, n + 1)) - singles
    w = diagonal_element(n, singles)
    return {
        "S": sorted(singles),
        "T": sorted(T),
        "w": list(w),
        "area": area(w),
        "rank": reflection_length(w),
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
            "coarse_area": area(coarse),
            "fine_area": area(fine),
            "fine_minus_coarse": area(fine) - area(coarse),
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


def main() -> None:
    result = build_analysis()
    sys.stdout.buffer.write(canonical_bytes(result))


if __name__ == "__main__":
    main()
