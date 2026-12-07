#!/usr/bin/env python3
"""Round 176 independent standard-library verifier with no file I/O.

Euclidean roots are converted to simple coordinates from the right.  The map
is reconstructed from generic support intersections and l/u-link instructions,
not from the main entry's seven endpoint formulas.  Every witness field is
rebuilt independently; canonical JSON is written only to stdout.
"""
from __future__ import annotations

import itertools
import json
import math
import sys
from collections import Counter

EXHAUSTIVE_MAX_ORDER = 10
FULL_NC_MAX_ORDER = 5
COUNT_FORMULA_MAX_ORDER = 50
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
    pass


def require(condition: bool, message: object) -> None:
    if not condition:
        raise VerificationError(message)


def canonical_bytes(value: object) -> bytes:
    return (json.dumps(value, ensure_ascii=False, sort_keys=True,
                       separators=(",", ":")) + "\n").encode("utf-8")


def choose(n: int, k: int) -> int:
    return math.comb(n, k) if 0 <= k <= n else 0


def positive_roots(n: int) -> list[tuple[int, ...]]:
    require(type(n) is int and n >= 1, n)
    roots = []
    for i in range(1, n + 1):
        vector = [0] * n
        vector[i - 1] = 1
        roots.append(tuple(vector))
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


def coordinates(vector: tuple[int, ...]) -> tuple[int, ...]:
    n = len(vector)
    result = [0] * n
    result[-1] = vector[-1]
    for k in range(n - 2, -1, -1):
        result[k] = vector[k] + result[k + 1]
    require(all(type(x) is int and x >= 0 for x in result), vector)
    rebuilt = tuple(result[k] - result[k + 1] for k in range(n - 1)) + (result[-1],)
    require(rebuilt == vector, (vector, result, rebuilt))
    return tuple(result)


def from_coordinates(values: tuple[int, ...]) -> tuple[int, ...]:
    require(values and all(type(x) is int and x >= 0 for x in values), values)
    vector = tuple(values[k] - values[k + 1] for k in range(len(values) - 1)) + (values[-1],)
    require(vector in set(positive_roots(len(values))), (values, vector))
    require(coordinates(vector) == values, (values, vector))
    return vector


def classify(vector: tuple[int, ...]) -> tuple[str, int, int]:
    support = [k for k, value in enumerate(vector) if value]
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


def root_label(vector: tuple[int, ...]) -> str:
    kind, i, j = classify(vector)
    if kind == "short":
        return f"e{i}"
    return f"e{i}{'-' if kind == 'difference' else '+'}e{j}"


def height(vector: tuple[int, ...]) -> int:
    return sum(coordinates(vector))


def area_formula(vector: tuple[int, ...]) -> int:
    kind, i, j = classify(vector)
    if kind == "short":
        return 2 * i - 1
    if kind == "difference":
        return 2 * (i - j) - 1
    return 2 * (i + j - 1)


def root_leq(a: tuple[int, ...], b: tuple[int, ...]) -> bool:
    require(len(a) == len(b), (a, b))
    return all(x <= y for x, y in zip(coordinates(a), coordinates(b)))


def canonical_pair(pair) -> tuple[tuple[int, ...], tuple[int, ...]]:
    require(type(pair) is tuple and len(pair) == 2, pair)
    a, b = pair
    require(len(a) == len(b) and a != b, pair)
    require(not root_leq(a, b) and not root_leq(b, a), pair)
    last_a = max(i for i, x in enumerate(coordinates(a)) if x)
    last_b = max(i for i, x in enumerate(coordinates(b)) if x)
    require(last_a != last_b, pair)
    return (a, b) if last_a < last_b else (b, a)


def support(vector: tuple[int, ...]) -> set[int]:
    return {i + 1 for i, value in enumerate(coordinates(vector)) if value}


def reflection(vector: tuple[int, ...]) -> tuple[int, ...]:
    n = len(vector)
    require(vector in set(positive_roots(n)), vector)
    norm = sum(x * x for x in vector)
    result = []
    for p in range(n):
        numerator = 2 * vector[p]
        require(numerator % norm == 0, (vector, p))
        factor = numerator // norm
        image = [int(k == p) - factor * vector[k] for k in range(n)]
        nonzero = [k for k, value in enumerate(image) if value]
        require(len(nonzero) == 1 and abs(image[nonzero[0]]) == 1, (vector, p, image))
        k = nonzero[0]
        result.append(image[k] * (k + 1))
    answer = tuple(result)
    validate_w(answer)
    return answer


def validate_w(w: tuple[int, ...]) -> int:
    require(type(w) is tuple and w, w)
    require(all(type(x) is int and x != 0 for x in w), w)
    require(sorted(abs(x) for x in w) == list(range(1, len(w) + 1)), w)
    return len(w)


def apply_w(w: tuple[int, ...], i: int) -> int:
    n = validate_w(w)
    require(type(i) is int and 1 <= abs(i) <= n, (w, i))
    return w[i - 1] if i > 0 else -w[-i - 1]


def compose(w: tuple[int, ...], v: tuple[int, ...]) -> tuple[int, ...]:
    require(validate_w(w) == validate_w(v), (w, v))
    return tuple(apply_w(w, apply_w(v, i)) for i in range(1, len(w) + 1))


def inverse(w: tuple[int, ...]) -> tuple[int, ...]:
    n = validate_w(w)
    result = []
    for i in range(1, n + 1):
        j = next(j for j in range(1, n + 1) if abs(apply_w(w, j)) == i)
        result.append(j if apply_w(w, j) == i else -j)
    return tuple(result)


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


def is_nc(w: tuple[int, ...]) -> bool:
    n = validate_w(w)
    c = tuple(range(2, n + 1)) + (-1,)
    dual = compose(c, inverse(w))
    return reflection_length(w) + reflection_length(dual) == n


def signed_permutations(n: int):
    for values in itertools.permutations(range(1, n + 1)):
        for signs in itertools.product((1, -1), repeat=n):
            yield tuple(value * sign for value, sign in zip(values, signs))


def rev(w: tuple[int, ...]) -> tuple[int, ...]:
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
    inversions = sum(positive[i] > positive[j]
                     for i in range(len(positive)) for j in range(i + 1, len(positive)))
    return inversions + sum(p - 1 - w[p - 1]
                            for p in range(1, len(w) + 1) if w[p - 1] < 0)


def interval_root(n: int, indices: set[int]) -> tuple[int, ...]:
    require(indices, (n, indices))
    first, last = min(indices), max(indices)
    require(indices == set(range(first, last + 1)), (n, indices))
    return from_coordinates(tuple(int(first <= k + 1 <= last) for k in range(n)))


def sum_root(n: int, last_double: int, last: int) -> tuple[int, ...]:
    require(1 <= last_double < last <= n, (n, last_double, last))
    return from_coordinates(tuple(2 if k < last_double else 1 if k < last else 0
                                  for k in range(n)))


def mamede_pair(pair):
    """Generic Definition 3 specialization, without the main endpoint table."""
    a, b = canonical_pair(pair)
    n = len(a)
    ca, cb = coordinates(a), coordinates(b)
    sa, sb = support(a), support(b)
    if sa.isdisjoint(sb):
        return (a, b), "disconnected"
    double_a = {i + 1 for i, value in enumerate(ca) if value == 2}
    double_b = {i + 1 for i, value in enumerate(cb) if value == 2}
    if not double_a and not double_b:
        union = from_coordinates(tuple(max(x, y) for x, y in zip(ca, cb)))
        intersection = from_coordinates(tuple(min(x, y) for x, y in zip(ca, cb)))
        branch = ("short_difference_union" if classify(a)[0] == "short"
                  else "difference_difference_union")
        return (union, intersection), branch
    if double_a and double_b:
        # With Gamma empty, the two pi roots are the original roots in reverse
        # order; their Euclidean supports are disjoint, so the product is alpha beta.
        return (a, b), "sum_sum_identity"
    require(double_a and not double_b, (a, b, ca, cb))
    first_b = min(sb)
    last_a, last_b = max(sa), max(sb)
    last_double_a = max(double_a)
    l_linked = first_b != 1 and ca[first_b - 1] == 2
    u_linked = not l_linked and first_b != 1 and ca[first_b - 1] > 0
    T = []
    if not l_linked:
        T.append(last_double_a)
    if not u_linked:
        T.append(last_a)
    T.append(last_b)
    T = sorted(set(T))
    if l_linked:
        require(len(T) == 2, (a, b, T))
        pi = sum_root(n, T[0], T[1])
        double_indices = {i for i in double_a if i >= 2}
        theta = interval_root(n, double_indices & sb)
        return (pi, theta), "sum_difference_l_link"
    if u_linked:
        require(len(T) == 2, (a, b, T))
        pi = sum_root(n, T[0], T[1])
        theta = interval_root(n, sa & sb)
        return (pi, theta), "sum_difference_u_link"
    require(first_b == 1 and len(T) == 3, (a, b, T))
    pi = sum_root(n, T[0], T[2])
    pi0 = interval_root(n, set(range(1, T[1] + 1)))
    return (pi, pi0), "sum_short_pi0"


def interaction_class(pair, image, branch: str) -> str:
    a, b = pair
    kind_a, last_a, lower_a = classify(a)
    kind_b, last_b, lower_b = classify(b)
    if branch == "sum_difference_u_link" and lower_a == lower_b:
        return "u_link_shared_endpoint"
    if branch == "disconnected":
        if (kind_a, kind_b) == ("short", "difference") and last_a == lower_b:
            return "disconnected_short_difference_seam"
        if (kind_a, kind_b) == ("difference", "difference") and last_a == lower_b:
            return "disconnected_difference_difference_seam"
        if (kind_a, kind_b) == ("sum", "difference") and last_a == lower_b:
            return "disconnected_sum_difference_seam"
    euclidean_a = {i for i, value in enumerate(image[0]) if value}
    euclidean_b = {i for i, value in enumerate(image[1]) if value}
    require(euclidean_a.isdisjoint(euclidean_b), (pair, image, branch))
    return "coordinate_disjoint_table_entry"


def type_height_area(pair) -> int:
    heights = sum(height(root) for root in pair)
    sum_roots = sum(classify(root)[0] == "sum" for root in pair)
    return 2 * heights - 2 - sum_roots


def singleton_area_sum(roots) -> int:
    return sum(area_formula(root) for root in roots)


def product(roots) -> tuple[int, ...]:
    require(len(roots[0]) == len(roots[1]), roots)
    return compose(reflection(roots[0]), reflection(roots[1]))


def pair_record(pair) -> dict:
    a, b = canonical_pair(pair)
    image, branch = mamede_pair((a, b))
    w = product(image)
    return {
        "input": [root_label(a), root_label(b)],
        "output_reflections": [root_label(image[0]), root_label(image[1])],
        "branch": branch,
        "interaction": interaction_class((a, b), image, branch),
        "heights": [height(a), height(b)],
        "sum_root_count": sum(classify(root)[0] == "sum" for root in (a, b)),
        "singleton_areas": [area_formula(a), area_formula(b)],
        "w": list(w),
        "area": compact_area(w),
    }


def branch_count(n: int, branch: str) -> int:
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
    return sum(d * d for d in range(1, n)) + 2 * choose(n, 4) + choose(n, 3)


def branch_counts(n: int) -> Counter:
    return Counter({branch: branch_count(n, branch) for branch in BRANCHES})


def connected_count(n: int) -> int:
    return 4 * choose(n, 4) + 3 * choose(n, 3)


def total_count(n: int) -> int:
    return choose(n, 2) ** 2


def rows(counter: Counter) -> list[list]:
    return [[key, counter[key]] for key in sorted(counter)]


def verify_order(n: int) -> dict:
    require(type(n) is int and 2 <= n <= EXHAUSTIVE_MAX_ORDER, n)
    roots = positive_roots(n)
    branch_seen = Counter()
    interaction_seen = Counter()
    areas = Counter()
    images = set()
    antichains = 0
    connected_seen = 0
    for raw_pair in itertools.combinations(roots, 2):
        a, b = raw_pair
        if root_leq(a, b) or root_leq(b, a):
            continue
        pair = canonical_pair(raw_pair)
        image, branch = mamede_pair(pair)
        w = product(image)
        direct = transported_area(w)
        compact = compact_area(w)
        expected = singleton_area_sum(pair)
        require(direct == compact == expected == type_height_area(pair),
                (n, pair, image, w, direct, compact, expected))
        require(singleton_area_sum(image) == expected, (n, pair, image))
        require(reflection_length(w) == 2 and is_nc(w), (n, pair, image, w))
        require(w not in images, (n, pair, image, w))
        images.add(w)
        antichains += 1
        connected_seen += int(not support(pair[0]).isdisjoint(support(pair[1])))
        branch_seen[branch] += 1
        interaction_seen[interaction_class(pair, image, branch)] += 1
        areas[direct] += 1
    require(antichains == total_count(n) and len(images) == antichains, n)
    require(connected_seen == connected_count(n), (n, connected_seen))
    require(branch_seen == Counter({k: v for k, v in branch_counts(n).items() if v}),
            (n, branch_seen, branch_counts(n)))
    signed_scanned = nc_scanned = full_rank_two = 0
    if n <= FULL_NC_MAX_ORDER:
        all_nc = [w for w in signed_permutations(n) if is_nc(w)]
        rank_two = {w for w in all_nc if reflection_length(w) == 2}
        require(rank_two == images, (n, rank_two ^ images))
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
    orders_checked = branch_cells_checked = 0
    for n in range(2, COUNT_FORMULA_MAX_ORDER + 1):
        counts = branch_counts(n)
        require(sum(counts.values()) == total_count(n), (n, counts))
        require(total_count(n) - counts["disconnected"] == connected_count(n), n)
        require(counts["sum_difference_u_link"] == choose(n, 4) + choose(n, 3), n)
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
    for pair in itertools.combinations(positive_roots(4), 2):
        a, b = pair
        if not root_leq(a, b) and not root_leq(b, a):
            order_four_pairs.append(pair_record(pair))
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


def main() -> None:
    result = build_analysis()
    require(sum(result["summary"][key] for key in (
        "rank_two_antichains_checked",)) == 4917, result["summary"])
    sys.stdout.buffer.write(canonical_bytes(result))


if __name__ == "__main__":
    main()
