#!/usr/bin/env python3
"""Round 175 independent, standard-library-only, no-file-I/O verifier.

Roots are Euclidean vectors.  Simple coordinates are recovered from the right
by v_k=c_k-c_(k+1), rather than by the main entry's type table.  Reflections
are computed by the Euclidean reflection formula.  Covers are generated both
by adding one simple root and by transitive reduction of coordinate order.
The canonical JSON on stdout is the complete independently rebuilt witness.
"""
from __future__ import annotations

import itertools
import json
import math
import sys
from collections import Counter

ROOT_EXHAUSTIVE_MAX_ORDER = 10
FULL_NC_MAX_ORDER = 5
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


def positive_root_vectors(n: int) -> list[tuple[int, ...]]:
    validate_order(n)
    roots = []
    for i in range(1, n + 1):
        v = [0] * n
        v[i - 1] = 1
        roots.append(tuple(v))
    for i in range(1, n + 1):
        for j in range(1, i):
            difference = [0] * n
            difference[i - 1] = 1
            difference[j - 1] = -1
            roots.append(tuple(difference))
            total = [0] * n
            total[i - 1] = 1
            total[j - 1] = 1
            roots.append(tuple(total))
    require(len(roots) == n * n and len(set(roots)) == n * n, n)
    return roots


def recover_coordinates(n: int, vector: tuple[int, ...]) -> tuple[int, ...]:
    validate_order(n)
    require(len(vector) == n, (n, vector))
    coordinates = [0] * n
    coordinates[-1] = vector[-1]
    for k in range(n - 2, -1, -1):
        coordinates[k] = vector[k] + coordinates[k + 1]
    require(all(type(x) is int and x >= 0 for x in coordinates), (n, vector))
    rebuilt = tuple(coordinates[k] - coordinates[k + 1]
                    for k in range(n - 1)) + (coordinates[-1],)
    require(rebuilt == vector, (n, vector, coordinates, rebuilt))
    return tuple(coordinates)


def classify(vector: tuple[int, ...]) -> tuple[str, int, int]:
    support = [k for k, x in enumerate(vector) if x]
    if len(support) == 1:
        i = support[0]
        require(vector[i] == 1, vector)
        return "short", i + 1, 0
    require(len(support) == 2, vector)
    j, i = support
    if (vector[j], vector[i]) == (-1, 1):
        return "difference", i + 1, j + 1
    require((vector[j], vector[i]) == (1, 1), vector)
    return "sum", i + 1, j + 1


def root_key(vector: tuple[int, ...]) -> tuple[int, int, int]:
    kind, i, j = classify(vector)
    return i, j, {"short": 0, "difference": 1, "sum": 2}[kind]


def root_label(vector: tuple[int, ...]) -> str:
    kind, i, j = classify(vector)
    if kind == "short":
        return f"e{i}"
    return f"e{i}{'-' if kind == 'difference' else '+'}e{j}"


def height(vector: tuple[int, ...]) -> int:
    return sum(recover_coordinates(len(vector), vector))


def area_formula(vector: tuple[int, ...]) -> int:
    kind, i, j = classify(vector)
    if kind == "short":
        return 2 * i - 1
    if kind == "difference":
        return 2 * (i - j) - 1
    return 2 * (i + j - 1)


def area_from_height(vector: tuple[int, ...]) -> int:
    h = height(vector)
    return 2 * h - 2 if classify(vector)[0] == "sum" else 2 * h - 1


def reflection(n: int, vector: tuple[int, ...]) -> tuple[int, ...]:
    """Apply s_alpha(x)=x-2<x,alpha>/<alpha,alpha>alpha to every e_p."""
    require(len(vector) == n and vector in set(positive_root_vectors(n)), (n, vector))
    norm = sum(x * x for x in vector)
    result = []
    for p in range(n):
        numerator = 2 * vector[p]
        require(numerator % norm == 0, (n, vector, p))
        factor = numerator // norm
        image = [int(k == p) - factor * vector[k] for k in range(n)]
        support = [k for k, x in enumerate(image) if x]
        require(len(support) == 1 and abs(image[support[0]]) == 1,
                (n, vector, p, image))
        k = support[0]
        result.append(image[k] * (k + 1))
    answer = tuple(result)
    validate_w(answer)
    return answer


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


def transported_area(w: tuple[int, ...]) -> int:
    image = rev(w)
    inversions = sum(image[i] > image[j]
                     for i in range(len(image)) for j in range(i + 1, len(image)))
    return inversions - sum(x for x in image if x < 0)


def compact_area(w: tuple[int, ...]) -> int:
    validate_w(w)
    positive = [x for x in w if x > 0]
    positive_inversions = sum(positive[i] > positive[j]
                              for i in range(len(positive))
                              for j in range(i + 1, len(positive)))
    negative_part = sum(p - 1 - w[p - 1]
                        for p in range(1, len(w) + 1) if w[p - 1] < 0)
    return positive_inversions + negative_part


def simple_root_vectors(n: int) -> list[tuple[int, ...]]:
    validate_order(n)
    result = []
    for k in range(1, n + 1):
        vector = [0] * n
        vector[k - 1] = 1
        if k > 1:
            vector[k - 2] = -1
        result.append(tuple(vector))
    return result


def addition_covers(n: int, roots: list[tuple[int, ...]]) -> list[tuple[tuple[int, ...], tuple[int, ...]]]:
    """Generate covers by alpha -> alpha+r_k when the sum remains positive."""
    root_set = set(roots)
    edges = set()
    for lower in roots:
        for simple in simple_root_vectors(n):
            upper = tuple(a + b for a, b in zip(lower, simple))
            if upper in root_set:
                require(height(upper) == height(lower) + 1, (n, lower, upper))
                edges.add((lower, upper))
    return sorted(edges, key=lambda edge: (root_key(edge[0]), root_key(edge[1])))


def coordinate_leq(n: int, lower: tuple[int, ...], upper: tuple[int, ...]) -> bool:
    a = recover_coordinates(n, lower)
    b = recover_coordinates(n, upper)
    return all(x <= y for x, y in zip(a, b))


def transitive_reduction_covers(n: int, roots: list[tuple[int, ...]]) -> list[tuple[tuple[int, ...], tuple[int, ...]]]:
    below = [{i for i, lower in enumerate(roots) if coordinate_leq(n, lower, upper)}
             for upper in roots]
    edges = []
    for upper_index, upper in enumerate(roots):
        for lower_index in below[upper_index] - {upper_index}:
            intermediate = any(lower_index in below[middle] and
                               middle in below[upper_index] and
                               middle not in {lower_index, upper_index}
                               for middle in range(len(roots)))
            if not intermediate:
                edges.append((roots[lower_index], upper))
    return sorted(edges, key=lambda edge: (root_key(edge[0]), root_key(edge[1])))


def sum_root_multiplicity(n: int, r: int) -> int:
    validate_order(n)
    require(type(r) is int and 2 <= r <= 2 * n - 2, (n, r))
    return min(r // 2, n - (r + 1) // 2)


def formula_histogram(n: int) -> Counter:
    validate_order(n)
    result = Counter()
    for distance in range(1, n):
        result[2 * distance - 1] = n - distance + 1
    result[2 * n - 1] += 1
    for r in range(2, 2 * n - 1):
        multiplicity = sum_root_multiplicity(n, r)
        if multiplicity:
            result[2 * r] = multiplicity
    return result


def cover_delta_formula(n: int) -> Counter:
    validate_order(n)
    if n == 1:
        return Counter()
    return Counter({1: n - 1, 2: 2 * (n - 1) ** 2})


def total_area_formula(n: int) -> int:
    validate_order(n)
    numerator = n * (8 * n * n - 3 * n + 1)
    require(numerator % 6 == 0, (n, numerator))
    return numerator // 6


def histogram_rows(histogram: Counter) -> list[list[int]]:
    return [[key, histogram[key]] for key in sorted(histogram)]


def verify_root_order(n: int) -> dict:
    require(type(n) is int and 1 <= n <= ROOT_EXHAUSTIVE_MAX_ORDER, n)
    roots = positive_root_vectors(n)
    images = set()
    areas = Counter()
    heights = Counter()
    total_area = 0
    for root in roots:
        coordinates = recover_coordinates(n, root)
        require(sum(coordinates) == height(root), (n, root))
        require(area_formula(root) == area_from_height(root), (n, root))
        require(area_formula(root) // 2 == height(root) - 1, (n, root))
        w = reflection(n, root)
        require(w not in images, (n, root, "duplicate reflection"))
        images.add(w)
        require(is_nc(w), (n, root, w))
        require(reflection_length(w) == 1, (n, root, w))
        direct = transported_area(w)
        require(direct == area_formula(root), (n, root, w, direct))
        require(compact_area(w) == direct, (n, root, w))
        areas[direct] += 1
        heights[height(root)] += 1
        total_area += direct
    require(areas == formula_histogram(n), (n, areas, formula_histogram(n)))
    require(areas[1] == n, (n, areas[1]))
    require(max(areas) == max(2 * n - 1, 4 * n - 4), (n, max(areas)))
    require(total_area == total_area_formula(n), (n, total_area))

    exhaustive_rank_one = 0
    signed_scanned = 0
    nc_count = 0
    if n <= FULL_NC_MAX_ORDER:
        all_nc = nc_elements(n)
        rank_one = {w for w in all_nc if reflection_length(w) == 1}
        require(rank_one == images, (n, "rank-one NC mismatch", rank_one ^ images))
        exhaustive_rank_one = len(rank_one)
        signed_scanned = 2 ** n * math.factorial(n)
        nc_count = len(all_nc)

    edges = addition_covers(n, roots)
    require(edges == transitive_reduction_covers(n, roots), (n, "cover mismatch"))
    deltas = Counter()
    for lower, upper in edges:
        require(coordinate_leq(n, lower, upper), (n, lower, upper))
        require(height(upper) == height(lower) + 1, (n, lower, upper))
        delta = area_formula(upper) - area_formula(lower)
        direct_delta = transported_area(reflection(n, upper)) - \
            transported_area(reflection(n, lower))
        require(delta == direct_delta and delta in {1, 2},
                (n, lower, upper, delta, direct_delta))
        deltas[delta] += 1
    require(len(edges) == (n - 1) * (2 * n - 1), (n, len(edges)))
    require(deltas == cover_delta_formula(n), (n, deltas))
    return {
        "order": n,
        "positive_roots_checked": len(roots),
        "reflection_nc_rank_one_checks": len(images),
        "direct_rev_brenti_area_checks": len(images),
        "compact_area_checks": len(images),
        "signed_permutations_scanned_for_full_rank_one_comparison": signed_scanned,
        "nc_elements_scanned_for_full_rank_one_comparison": nc_count,
        "full_rank_one_nc_elements_matched": exhaustive_rank_one,
        "area_histogram": histogram_rows(areas),
        "height_histogram": histogram_rows(heights),
        "root_poset_covers_checked": len(edges),
        "cover_delta_histogram": histogram_rows(deltas),
        "total_area": total_area,
        "total_area_formula_matches": True,
    }


def verify_formula_replay() -> dict:
    roots_checked = 0
    covers_checked = 0
    histogram_checks = 0
    total_area_checks = 0
    cover_delta_checks = 0
    for n in range(1, FORMULA_MAX_ORDER + 1):
        roots = positive_root_vectors(n)
        areas = Counter()
        total_area = 0
        for root in roots:
            area = area_formula(root)
            require(area == area_from_height(root), (n, root))
            require(area // 2 == height(root) - 1, (n, root))
            areas[area] += 1
            total_area += area
            roots_checked += 1
        require(areas == formula_histogram(n), (n, "area histogram"))
        require(sum(areas.values()) == n * n and areas[1] == n, (n, "area marginal"))
        histogram_checks += 1
        require(total_area == total_area_formula(n), (n, "total area"))
        total_area_checks += 1
        deltas = Counter()
        for lower, upper in addition_covers(n, roots):
            require(height(upper) == height(lower) + 1, (n, lower, upper))
            deltas[area_formula(upper) - area_formula(lower)] += 1
            covers_checked += 1
        require(deltas == cover_delta_formula(n), (n, "cover delta"))
        require(sum(deltas.values()) == (n - 1) * (2 * n - 1), (n, "cover total"))
        cover_delta_checks += 1
    return {
        "order_range": [1, FORMULA_MAX_ORDER],
        "root_formula_cells_checked": roots_checked,
        "formula_cover_edges_checked": covers_checked,
        "area_histogram_identity_checks": histogram_checks,
        "total_area_identity_checks": total_area_checks,
        "cover_delta_identity_checks": cover_delta_checks,
        "height_floor_identity_checks": roots_checked,
    }


def root_record(n: int, root: tuple[int, ...]) -> dict:
    w = reflection(n, root)
    return {
        "root": root_label(root),
        "kind": classify(root)[0],
        "i": classify(root)[1],
        "j": classify(root)[2],
        "simple_coordinates": list(recover_coordinates(n, root)),
        "height": height(root),
        "w": list(w),
        "reflection_length": reflection_length(w),
        "area": transported_area(w),
        "area_formula": area_formula(root),
        "floor_area_over_two_plus_one": transported_area(w) // 2 + 1,
    }


def cover_record(n: int, edge: tuple[tuple[int, ...], tuple[int, ...]]) -> dict:
    lower, upper = edge
    lower_area = transported_area(reflection(n, lower))
    upper_area = transported_area(reflection(n, upper))
    return {
        "lower": root_label(lower),
        "upper": root_label(upper),
        "lower_height": height(lower),
        "upper_height": height(upper),
        "lower_area": lower_area,
        "upper_area": upper_area,
        "area_delta": upper_area - lower_area,
    }


def metadata() -> dict:
    return {
        "round": 175,
        "section": 181,
        "title": "Mamede rank-one root fiber: Stump area, height, and covers",
        "target_file_read": False,
        "saved_target_compared": False,
        "solver_used": False,
        "natural_area_partner_constructed": False,
        "individual_second_exponent_identified": False,
        "original_problem_solved": False,
        "literature_boundary": (
            "Mamede's NN/NC bijection, its singleton-root fixed-point rule, the B_n root "
            "system, and root order are explicit literature reproduction.  The reflection "
            "area classification, height formula, area polynomial, and complete cover delta "
            "law are project-internal analyses; public non-detection is not external priority."
        ),
        "sources": [
            {
                "author": "Ricardo Mamede",
                "title": "A bijection between noncrossing and nonnesting partitions of types A and B",
                "publication": "FPSAC 2009, DMTCS Proceedings AK, 597-610",
                "public_copy": "https://dmtcs.episciences.org/2686",
                "used_for": "Definition 3 fixes singleton roots; Theorem 3.4 gives the NN/NC bijection; type-B root coordinates and root order",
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
        "nc": "NC(B_n,c) for the fixed c=(2,3,...,n,-1); all reflections belong to every Coxeter NC interval",
        "mamede_singleton_rule": "f(alpha)=alpha for every singleton positive-root antichain",
        "simple_roots": "r_1=e_1 and r_i=e_i-e_(i-1) for i>=2",
        "positive_roots": "e_i for 1<=i<=n; e_i-e_j and e_i+e_j for 1<=j<i<=n",
        "root_order": "alpha<=beta iff every simple-root coordinate of beta-alpha is nonnegative",
        "reflections": "e_i -> sign change at i; e_i-e_j -> positive swap of i,j; e_i+e_j -> w(j)=-i,w(i)=-j",
        "transported_area": "l_S(rev(w)); rev reverses only the negative one-line subsequence",
        "area_formulas": "2i-1; 2(i-j)-1; 2(i+j-1), respectively",
        "height": "sum of simple-root coordinates: i, i-j, i+j, respectively",
        "height_area_identity": "floor(area(s_alpha)/2)=height(alpha)-1 for every positive root alpha",
        "cover_direction": "delta=area(s_beta)-area(s_alpha) for alpha covered by beta in the root poset",
        "area_polynomial": "q^(2n-1)+sum_(d=1)^(n-1)(n-d+1)q^(2d-1)+sum_(r=2)^(2n-2)m_(n,r)q^(2r)",
        "sum_root_multiplicity": "m_(n,r)=min(floor(r/2),n-ceil(r/2))",
    }


def arbitrary_order_results() -> dict:
    return {
        "rank_one_fiber": "Mamede fixes all n^2 singleton roots; their images are exactly the n^2 rank-one NC reflections",
        "area_height_formula": "area=2*height-1 for short/difference roots and 2*height-2 for sum roots; equivalently floor(area/2)=height-1",
        "area_polynomial": definitions()["area_polynomial"] + ", with " + definitions()["sum_root_multiplicity"],
        "area_marginal_checks": "R_n(1)=n^2, [q]R_n(q)=n, and sum_alpha area(s_alpha)=n(8n^2-3n+1)/6",
        "cover_classification": "short e_i->e_(i+1); difference e_i-e_1->e_i; short e_i->e_i+e_1; one-step extensions within difference and sum families",
        "cover_count_and_deltas": "(n-1)(2n-1) covers; n-1 have delta 1 and 2(n-1)^2 have delta 2",
        "monotonicity": "Stump area strictly increases along every Mamede root-poset cover: every delta is 1 or 2",
        "scope": "Only rank one is classified; no higher-rank fiber or other Mamede statistic is promoted",
    }


def build_analysis() -> dict:
    orders = [verify_root_order(n) for n in range(1, ROOT_EXHAUSTIVE_MAX_ORDER + 1)]
    replay = verify_formula_replay()
    order_three = [root_record(3, root) for root in positive_root_vectors(3)]
    order_four_covers = [cover_record(4, edge)
                         for edge in addition_covers(4, positive_root_vectors(4))]
    require([row["area"] for row in order_three] == [1, 3, 5, 1, 4, 3, 6, 1, 8],
            order_three)
    require(Counter(row["area_delta"] for row in order_four_covers) == Counter({1: 3, 2: 18}),
            order_four_covers)
    return {
        "metadata": metadata(),
        "definitions": definitions(),
        "arbitrary_order_results": arbitrary_order_results(),
        "root_exhaustive_orders": orders,
        "formula_replay": replay,
        "order_three_root_records": order_three,
        "order_four_cover_records": order_four_covers,
        "summary": {
            "root_exhaustive_order_range": [1, ROOT_EXHAUSTIVE_MAX_ORDER],
            "full_nc_rank_one_order_range": [1, FULL_NC_MAX_ORDER],
            "formula_order_range": [1, FORMULA_MAX_ORDER],
            "positive_roots_checked": sum(row["positive_roots_checked"] for row in orders),
            "reflection_nc_rank_one_checks": sum(row["reflection_nc_rank_one_checks"] for row in orders),
            "direct_rev_brenti_area_checks": sum(row["direct_rev_brenti_area_checks"] for row in orders),
            "root_poset_covers_checked": sum(row["root_poset_covers_checked"] for row in orders),
            "signed_permutations_scanned_for_full_rank_one_comparison": sum(
                row["signed_permutations_scanned_for_full_rank_one_comparison"] for row in orders),
            "nc_elements_scanned_for_full_rank_one_comparison": sum(
                row["nc_elements_scanned_for_full_rank_one_comparison"] for row in orders),
            "full_rank_one_nc_elements_matched": sum(row["full_rank_one_nc_elements_matched"] for row in orders),
            "formula_root_cells_checked": replay["root_formula_cells_checked"],
            "formula_cover_edges_checked": replay["formula_cover_edges_checked"],
            "area_height_formula_proved": "every n>=1 and every positive B_n root",
            "root_cover_delta_law_proved": "every n>=1 and every Mamede root-poset cover",
            "saved_target_coefficients_used": False,
            "natural_area_partner_constructed": False,
            "actual_individual_second_exponent_identified": False,
            "arbitrary_order_saved_target_proved": False,
            "complete_target_decomposition_constructed": False,
            "original_problem_solved": False,
        },
        "evidence_boundary": {
            "arbitrary_order_results": [
                "Mamede's singleton fixed-point rule and the three reflection types",
                "the three area formulas and the floor(area/2)=height-1 identity",
                "the rank-one area polynomial, total area, and q-coefficient",
                "the complete root-poset cover list and its delta 1/2 distribution",
            ],
            "finite_computation": (
                "Orders 1 through 10 check all 385 roots, reflections, direct rev+Brenti "
                "areas, and 615 brute-force transitive-reduction covers.  Orders 1 through 5 "
                "also scan 4282 signed permutations and 350 NC elements to match all 55 "
                "rank-one NC elements.  Formula replay through order 50 checks 42925 root "
                "cells and 82075 formula covers; these computations do not replace proof."
            ),
            "coordinate_correction": (
                "Mamede uses r_1=e_1 and r_i=e_i-e_(i-1).  A decreasing-cover proposal in "
                "the opposite common convention was rejected rather than mixed into this root order."
            ),
            "not_a_partner_result": (
                "The rank-one fiber has n^2 elements and is not the full NC set or the original "
                "path set.  Root-height monotonicity is a local transport theorem, not a natural "
                "integer area partner or a target-decomposition claim."
            ),
            "saved_target_audit": "Not run: no partner statistic or target-matching construction is proposed.",
            "stop_rule": (
                "Do not scan higher ranks, other Mamede statistics, root weights, or endpoint "
                "patches to manufacture a candidate from the rank-one height formula."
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
