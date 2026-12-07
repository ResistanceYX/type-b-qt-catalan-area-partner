#!/usr/bin/env python3
"""Round 177 independent standard-library verifier with no file I/O.

Roots are Euclidean vectors, not the main entry's (kind, i, j) triples.  Simple
coordinates, both support intersections, forward links, positive cycles, and
the inverse g are reconstructed directly.  Every witness field is rebuilt and
canonical JSON is written only to stdout.
"""
from __future__ import annotations

import itertools
import json
import math
import sys
from collections import Counter

EXHAUSTIVE_MAX_ORDER = 7
FULL_NC_MAX_ORDER = 6
PAIR_REGRESSION_MAX_ORDER = 7
COUNT_FORMULA_MAX_ORDER = 50


class VerificationError(ValueError):
    pass


def require(condition, message):
    if not condition:
        raise VerificationError(message)


def canonical_bytes(value):
    return (json.dumps(value, ensure_ascii=False, sort_keys=True,
                       separators=(",", ":")) + "\n").encode("utf-8")


def choose(n, k):
    return math.comb(n, k) if 0 <= k <= n else 0


def coordinates(vector):
    n = len(vector)
    result = [0] * n
    result[-1] = vector[-1]
    for k in range(n - 2, -1, -1):
        result[k] = vector[k] + result[k + 1]
    require(all(type(x) is int and 0 <= x <= 2 for x in result), vector)
    rebuilt = tuple(result[k] - result[k + 1] for k in range(n - 1)) + (result[-1],)
    require(rebuilt == vector, (vector, result, rebuilt))
    return tuple(result)


def from_coordinates(values):
    require(values and all(type(x) is int and 0 <= x <= 2 for x in values), values)
    vector = tuple(values[k] - values[k + 1] for k in range(len(values) - 1)) + (values[-1],)
    require(coordinates(vector) == values, (values, vector))
    require(classify(vector)[0] in {"short", "difference", "sum"}, vector)
    return vector


def classify(vector):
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


def make_root(n, kind, i, j=0):
    vector = [0] * n
    if kind == "short":
        require(j == 0 and 1 <= i <= n, (n, kind, i, j))
        vector[i - 1] = 1
    elif kind == "difference":
        require(1 <= j < i <= n, (n, kind, i, j))
        vector[i - 1], vector[j - 1] = 1, -1
    else:
        require(kind == "sum" and 1 <= j < i <= n, (n, kind, i, j))
        vector[i - 1], vector[j - 1] = 1, 1
    return tuple(vector)


def root_label(vector):
    kind, i, j = classify(vector)
    if kind == "short":
        return f"e{i}"
    return f"e{i}{'-' if kind == 'difference' else '+'}e{j}"


def height(vector):
    return sum(coordinates(vector))


def area_formula(vector):
    kind, i, j = classify(vector)
    if kind == "short":
        return 2 * i - 1
    if kind == "difference":
        return 2 * (i - j) - 1
    return 2 * (i + j - 1)


def root_leq(a, b):
    require(len(a) == len(b), (a, b))
    return all(x <= y for x, y in zip(coordinates(a), coordinates(b)))


def support(vector):
    return frozenset(i + 1 for i, value in enumerate(coordinates(vector)) if value)


def first_index(vector):
    return min(support(vector))


def last_index(vector):
    return max(support(vector))


def last_double_index(vector):
    values = [i + 1 for i, value in enumerate(coordinates(vector)) if value == 2]
    require(values and classify(vector)[0] == "sum", vector)
    return max(values)


def interval_root(n, first, last):
    require(1 <= first <= last <= n, (n, first, last))
    return from_coordinates(tuple(int(first <= k + 1 <= last) for k in range(n)))


def interval_from_indices(n, indices):
    values = set(indices)
    require(values, (n, indices))
    first, last = min(values), max(values)
    require(values == set(range(first, last + 1)), (n, indices))
    return interval_root(n, first, last)


def sum_root(n, last_double, last):
    require(1 <= last_double < last <= n, (n, last_double, last))
    return from_coordinates(tuple(2 if k < last_double else 1 if k < last else 0
                                  for k in range(n)))


def canonical_antichain(antichain):
    require(type(antichain) is tuple and antichain, antichain)
    n = len(antichain[0])
    require(all(len(root) == n for root in antichain), antichain)
    require(len(set(antichain)) == len(antichain), antichain)
    answer = tuple(sorted(antichain, key=last_index))
    require(all(last_index(a) < last_index(b) for a, b in zip(answer, answer[1:])), antichain)
    for i, a in enumerate(answer):
        for b in answer[i + 1:]:
            require(not root_leq(a, b) and not root_leq(b, a), (a, b))
    return answer


def antichains_of_rank(n, rank):
    require(type(n) is int and n >= 1 and 0 <= rank <= n, (n, rank))
    sums = [(t, last) for last in range(2, n + 1) for t in range(1, last)]
    plain = [(first, last) for last in range(1, n + 1) for first in range(1, last + 1)]

    def sequences(items, size, sum_side, minimum_last=1):
        if size == 0:
            yield ()
            return
        def visit(chosen, start):
            if len(chosen) == size:
                yield tuple(chosen)
                return
            for index in range(start, len(items)):
                a, b = items[index]
                if b < minimum_last:
                    continue
                if chosen:
                    pa, pb = chosen[-1]
                    if not (b > pb and (a < pa if sum_side else a > pa)):
                        continue
                yield from visit(chosen + [(a, b)], index + 1)
        yield from visit([], 0)

    answer = []
    for double_count in range(rank + 1):
        for chosen_sums in sequences(sums, double_count, True):
            minimum = chosen_sums[-1][1] + 1 if chosen_sums else 1
            for chosen_plain in sequences(plain, rank - double_count, False, minimum):
                candidate = tuple(sum_root(n, t, last) for t, last in chosen_sums)
                candidate += tuple(interval_root(n, first, last) for first, last in chosen_plain)
                answer.append(canonical_antichain(candidate) if candidate else ())
    require(len(answer) == choose(n, rank) ** 2, (n, rank, len(answer)))
    require(len(set(answer)) == len(answer), (n, rank, "duplicate"))
    return answer


def connected_components(antichain):
    alpha = canonical_antichain(antichain)
    components = []
    current = [alpha[0]]
    union = set(support(alpha[0]))
    for root in alpha[1:]:
        root_support = set(support(root))
        if union.isdisjoint(root_support):
            components.append(tuple(current))
            current = [root]
            union = root_support
        else:
            current.append(root)
            union |= root_support
    components.append(tuple(current))
    return components


def ordinary_intersection(left, right):
    return interval_from_indices(len(left), set(support(left)) & set(support(right)))


def d_intersection(left, right):
    doubles = {i + 1 for i, value in enumerate(coordinates(left)) if value == 2 and i > 0}
    require(doubles and not any(x == 2 for x in coordinates(right)), (left, right))
    return interval_from_indices(len(left), doubles & set(support(right)))


def validate_w(w):
    require(type(w) is tuple and w, w)
    require(all(type(x) is int and x != 0 for x in w), w)
    require(sorted(abs(x) for x in w) == list(range(1, len(w) + 1)), w)
    return len(w)


def apply_w(w, i):
    n = validate_w(w)
    require(type(i) is int and 1 <= abs(i) <= n, (w, i))
    return w[i - 1] if i > 0 else -w[-i - 1]


def identity(n):
    return tuple(range(1, n + 1))


def compose(w, v):
    require(validate_w(w) == validate_w(v), (w, v))
    return tuple(apply_w(w, apply_w(v, i)) for i in range(1, len(w) + 1))


def inverse(w):
    n = validate_w(w)
    result = []
    for i in range(1, n + 1):
        j = next(j for j in range(1, n + 1) if abs(apply_w(w, j)) == i)
        result.append(j if apply_w(w, j) == i else -j)
    return tuple(result)


def reflection_length(w):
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


def is_nc(w):
    n = validate_w(w)
    c = tuple(range(2, n + 1)) + (-1,)
    dual = compose(c, inverse(w))
    return reflection_length(w) + reflection_length(dual) == n


def signed_permutations(n):
    for values in itertools.permutations(range(1, n + 1)):
        for signs in itertools.product((1, -1), repeat=n):
            yield tuple(value * sign for value, sign in zip(values, signs))


def rev(w):
    negative = iter([x for x in w if x < 0][::-1])
    return tuple(next(negative) if x < 0 else x for x in w)


def transported_area(w):
    image = rev(w)
    inversions = sum(image[i] > image[j]
                     for i in range(len(image)) for j in range(i + 1, len(image)))
    return inversions - sum(x for x in image if x < 0)


def compact_area(w):
    validate_w(w)
    positive = [x for x in w if x > 0]
    inversions = sum(positive[i] > positive[j]
                     for i in range(len(positive)) for j in range(i + 1, len(positive)))
    return inversions + sum(p - 1 - w[p - 1]
                            for p in range(1, len(w) + 1) if w[p - 1] < 0)


def reflection(vector):
    n = len(vector)
    coordinates(vector)
    classify(vector)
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


def product_roots(roots):
    require(roots, roots)
    result = identity(len(roots[0]))
    for root in roots:
        result = compose(result, reflection(root))
    return result


def mamede_general(antichain):
    alpha = canonical_antichain(antichain)
    n = len(alpha[0])
    if len(alpha) == 1:
        return alpha
    components = connected_components(alpha)
    if len(components) > 1:
        return tuple(root for component in components for root in mamede_general(component))
    m = len(alpha)
    if all(not any(x == 2 for x in coordinates(root)) for root in alpha):
        union = interval_from_indices(n, set().union(*(set(support(root)) for root in alpha)))
        bars = tuple(ordinary_intersection(alpha[k - 1], alpha[k]) for k in range(1, m))
        return (union,) + mamede_general(bars)
    ell = max(i for i, root in enumerate(alpha) if 2 in coordinates(root)) + 1
    if ell == m:
        return alpha
    remaining_d = list(range(ell))
    remaining_gamma = list(range(ell, m))
    lower_links = []
    lower_d = set()
    lower_gamma = set()
    while True:
        candidates = []
        for right in remaining_gamma:
            first = first_index(alpha[right])
            if first != 1 and any(coordinates(alpha[left])[first - 1] == 2
                                  for left in remaining_d):
                candidates.append(right)
        if not candidates:
            break
        right = max(candidates)
        first = first_index(alpha[right])
        left = max(left for left in remaining_d if coordinates(alpha[left])[first - 1] == 2)
        lower_links.append((left, right))
        lower_d.add(left)
        lower_gamma.add(right)
        remaining_d.remove(left)
        remaining_gamma.remove(right)
    admissible = [right for right in range(ell, m)
                  if first_index(alpha[right]) != 1 and right not in lower_gamma]
    upper_links = []
    upper_left = set()
    while True:
        chosen = None
        for right in admissible:
            first = first_index(alpha[right])
            possible = [left for left in range(right)
                        if left not in upper_left and first in support(alpha[left])]
            if possible:
                chosen = (min(possible), right)
                break
        if chosen is None:
            break
        left, right = chosen
        upper_links.append((left, right))
        upper_left.add(left)
        admissible.remove(right)
    indices = [last_double_index(alpha[left]) for left in range(ell) if left not in lower_d]
    indices += [last_index(root) for i, root in enumerate(alpha) if i not in upper_left]
    require(len(indices) == len(set(indices)), (alpha, indices))
    indices.sort()
    require((len(indices) % 2 == 1) == (first_index(alpha[ell]) == 1),
            (alpha, indices, lower_links, upper_links))
    pi = []
    for _ in range(ell):
        low, high = indices[0], indices[-1]
        indices = indices[1:-1]
        pi.append(sum_root(n, low, high))
    pi0 = [interval_root(n, 1, indices[0])] if indices else []
    theta_lower = [d_intersection(alpha[left], alpha[right])
                   for left, right in sorted(lower_links, reverse=True)]
    theta_upper = [ordinary_intersection(alpha[left], alpha[right])
                   for left, right in sorted(upper_links, key=lambda pair: pair[1])]
    tail = mamede_general(tuple(theta_upper)) if theta_upper else ()
    answer = tuple(pi + pi0 + theta_lower) + tail
    require(len(answer) == m, (alpha, answer))
    return answer


def mamede_rank_three(alpha):
    require(len(canonical_antichain(alpha)) == 3, alpha)
    return mamede_general(alpha)


def positive_cycles(w):
    n = validate_w(w)
    seen = set()
    cycles = []
    for start in range(1, n + 1):
        if start in seen:
            continue
        cycle = [start]
        value = apply_w(w, start)
        while value != start:
            cycle.append(value)
            value = apply_w(w, value)
            require(len(cycle) <= 2 * n, (w, start, cycle))
        for entry in cycle:
            seen.add(abs(entry))
        cycles.append(cycle)
    return cycles


def transposition_root(n, a, b):
    if a < 0 and b < 0:
        a, b = -a, -b
    if a > 0 and b < 0:
        x, y = a, -b
        return make_root(n, "short", x) if x == y else make_root(n, "sum", max(x, y), min(x, y))
    require(a > 0 and b > 0 and a != b, (a, b))
    return make_root(n, "difference", max(a, b), min(a, b))


def cycle_roots(n, cycle):
    if len(cycle) == 1:
        require(cycle[0] > 0, cycle)
        return []
    prefix = 0
    while prefix < len(cycle) and cycle[prefix] > 0:
        prefix += 1
    require(prefix >= 1, cycle)
    zero = -cycle[0] in cycle
    if prefix == len(cycle):
        pairs = list(zip(cycle, cycle[1:]))
    elif zero:
        pairs = [(cycle[0], cycle[prefix])] + list(zip(cycle[:prefix], cycle[1:prefix]))
    else:
        pairs = ([(cycle[0], cycle[prefix])]
                 + list(zip(cycle[:prefix], cycle[1:prefix]))
                 + list(zip(cycle[prefix:], cycle[prefix + 1:])))
    return [transposition_root(n, a, b) for a, b in pairs]


def canonical_nc_roots(w):
    n = validate_w(w)
    require(is_nc(w), w)
    mixed = []
    positive = []
    for cycle in positive_cycles(w):
        for root in cycle_roots(n, cycle):
            (mixed if classify(root)[0] in {"sum", "short"} else positive).append(root)
    def least_positive(root):
        return min(i + 1 for i, value in enumerate(root) if value != 0)
    mixed.sort(key=least_positive)
    positive.sort(key=least_positive)
    roots = tuple(mixed + positive)
    if not roots:
        require(w == identity(n), w)
        return roots
    require(product_roots(roots) == w, (w, roots, product_roots(roots)))
    return roots


def root_sequence_components(roots):
    require(type(roots) is tuple and roots, roots)
    components = []
    current = [roots[0]]
    union = set(support(roots[0]))
    for root in roots[1:]:
        root_support = set(support(root))
        if union.isdisjoint(root_support):
            components.append(tuple(current))
            current = [root]
            union = root_support
        else:
            current.append(root)
            union |= root_support
    components.append(tuple(current))
    return components


def inverse_component(roots):
    n = len(roots[0])
    k = len(roots)
    gamma_d = [root for root in roots if classify(root)[0] == "sum"]
    gamma = [root for root in roots if classify(root)[0] != "sum"]
    require(tuple(gamma_d + gamma) == tuple(roots), roots)
    gamma_bar = list(gamma)
    if gamma_bar and first_index(gamma_bar[0]) == 1:
        gamma_bar.pop(0)
    gamma_prime = []
    gamma_d_prime = []
    while gamma_bar:
        alpha_i = gamma_bar[0]
        alpha_support = set(support(alpha_i))
        eligible = []
        for root in gamma_d:
            if root in gamma_d_prime:
                continue
            doubles = set(range(2, last_double_index(root) + 1))
            if alpha_support <= doubles:
                eligible.append(root)
        if eligible:
            alpha_j = eligible[-1]
            contained = [root for root in gamma_bar if set(support(root)) <= alpha_support]
            require(contained, (roots, alpha_i))
            selected = contained[-1]
            gamma_prime.append(selected)
            gamma_d_prime.append(alpha_j)
            gamma_bar.remove(selected)
        else:
            gamma_bar.pop(0)
    descending_t = sorted(
        [last_double_index(root) for root in gamma_d if root not in gamma_d_prime]
        + [last_index(root) for root in gamma_prime], reverse=True)
    require(len(descending_t) == len(gamma_d), (roots, descending_t))
    firsts = sorted(first_index(root) for root in gamma)
    lasts = sorted([last_index(root) for root in gamma if root not in gamma_prime]
                   + [last_index(root) for root in gamma_d]
                   + [last_double_index(root) for root in gamma_d_prime])
    require(len(firsts) == len(gamma) and len(lasts) == k, (roots, firsts, lasts))
    answer = [sum_root(n, descending_t[i], lasts[i]) for i in range(len(gamma_d))]
    answer += [interval_root(n, firsts[i], lasts[len(gamma_d) + i]) for i in range(len(gamma))]
    return tuple(answer)


def mamede_inverse_from_nc(w):
    roots = canonical_nc_roots(w)
    if not roots:
        return ()
    answer = tuple(root for component in root_sequence_components(roots)
                   for root in inverse_component(component))
    require(len(answer) == len(roots), (w, roots, answer))
    return canonical_antichain(answer) if answer else ()


def inverse_rank_three(w):
    require(is_nc(w) and reflection_length(w) == 3, w)
    answer = mamede_inverse_from_nc(w)
    require(len(answer) == 3, (w, answer))
    return answer


def opener_closer_transient(w):
    n = validate_w(w)
    openers = set()
    closers = set()
    seen = set()
    for start in range(1, n + 1):
        if start in seen:
            continue
        block = {start}
        value = apply_w(w, start)
        while value != start:
            block.add(value)
            value = apply_w(w, value)
        for entry in block:
            seen.add(abs(entry))
        if all(entry > 0 for entry in block):
            openers.add(min(block))
            closers.add(max(block))
        else:
            require(any(entry > 0 for entry in block) and any(entry < 0 for entry in block), block)
            closers.add(abs(min(block)))
            closers.add(abs(max(block)))
    transients = set(range(1, n + 1)) - openers - closers
    return frozenset(openers), frozenset(closers), frozenset(transients)


def diagram_area(w):
    op, cl, tr = opener_closer_transient(w)
    return 2 * (sum(cl) - sum(op)) - len(tr) - len(cl - op)


def antichain_area(roots):
    return sum(area_formula(root) for root in roots)


def height_area(roots):
    return (2 * sum(height(root) for root in roots) - len(roots)
            - sum(classify(root)[0] == "sum" for root in roots))


def pair_table(pair):
    """Independent rank-two endpoint table used only for the old-image regression."""
    a, b = canonical_antichain(pair)
    n = len(a)
    if set(support(a)).isdisjoint(support(b)):
        return a, b
    kind_a, i_a, j_a = classify(a)
    kind_b, i_b, j_b = classify(b)
    kinds = (kind_a, kind_b)
    if kinds == ("short", "difference"):
        return make_root(n, "short", i_b), make_root(n, "difference", i_a, j_b)
    if kinds == ("difference", "difference"):
        return make_root(n, "difference", i_b, j_a), make_root(n, "difference", i_a, j_b)
    if kinds == ("sum", "short"):
        return make_root(n, "sum", i_b, j_a), make_root(n, "short", i_a)
    if kinds == ("sum", "sum"):
        return a, b
    require(kinds == ("sum", "difference"), (a, b))
    if j_b < j_a:
        return make_root(n, "sum", i_b, i_a), make_root(n, "difference", j_a, j_b)
    return make_root(n, "sum", i_b, j_a), make_root(n, "difference", i_a, j_b)


def rows(counter):
    return [[key, counter[key]] for key in sorted(counter)]


def verify_order(n):
    require(type(n) is int and 3 <= n <= EXHAUSTIVE_MAX_ORDER, n)
    images = set()
    areas = Counter()
    sum_root_counts = Counter()
    double_prefix_counts = Counter()
    antichains = antichains_of_rank(n, 3)
    for alpha in antichains:
        image = mamede_rank_three(alpha)
        require(len(image) == 3, (n, alpha, image))
        w = product_roots(image)
        direct = transported_area(w)
        compact = compact_area(w)
        expected = antichain_area(alpha)
        require(direct == compact == expected == antichain_area(image) == height_area(alpha),
                (n, alpha, image, w, direct, compact, expected))
        require(reflection_length(w) == 3 and is_nc(w), (n, alpha, w))
        require(inverse_rank_three(w) == alpha, (n, alpha, w, inverse_rank_three(w)))
        require(diagram_area(w) == direct, (n, w, diagram_area(w), direct))
        require(w not in images, (n, alpha, w))
        images.add(w)
        areas[direct] += 1
        sum_root_counts[sum(classify(root)[0] == "sum" for root in alpha)] += 1
        double_prefix_counts[sum(classify(root)[0] == "sum" for root in image)] += 1
    expected_count = choose(n, 3) ** 2
    require(len(antichains) == len(images) == expected_count, n)
    signed_scanned = 0
    nc_scanned = 0
    full_rank_three = 0
    if n <= FULL_NC_MAX_ORDER:
        all_nc = [w for w in signed_permutations(n) if is_nc(w)]
        rank_three = {w for w in all_nc if reflection_length(w) == 3}
        require(rank_three == images, (n, rank_three ^ images))
        signed_scanned = 2 ** n * math.factorial(n)
        nc_scanned = len(all_nc)
        full_rank_three = len(rank_three)
    return {
        "order": n,
        "rank_three_antichains_checked": len(antichains),
        "rank_three_nc_images_checked": len(images),
        "distinct_nc_images": len(images),
        "inverse_reconstruction_checks": len(antichains),
        "direct_rev_brenti_area_checks": len(antichains),
        "compact_area_checks": len(antichains),
        "input_singleton_area_additivity_checks": len(antichains),
        "output_singleton_area_additivity_checks": len(antichains),
        "type_height_area_law_checks": len(antichains),
        "diagram_area_formula_checks": len(antichains),
        "signed_permutations_scanned_for_full_comparison": signed_scanned,
        "nc_elements_scanned_for_full_comparison": nc_scanned,
        "full_rank_three_nc_elements_matched": full_rank_three,
        "input_sum_root_counts": rows(sum_root_counts),
        "output_sum_root_counts": rows(double_prefix_counts),
        "area_histogram": rows(areas),
    }


def verify_pair_regression():
    checked = 0
    for n in range(2, PAIR_REGRESSION_MAX_ORDER + 1):
        for pair in antichains_of_rank(n, 2):
            general = mamede_general(pair)
            explicit = pair_table(pair)
            require(general == explicit, (n, pair, general, explicit))
            checked += 1
    require(checked == 812, checked)
    return {
        "order_range": [2, PAIR_REGRESSION_MAX_ORDER],
        "rank_two_antichains_checked": checked,
        "old_formal_witness_modified": False,
        "result": "The corrected general map reproduces every round-176 endpoint-table image.",
    }


def verify_count_formula_replay():
    cells = 0
    for n in range(3, COUNT_FORMULA_MAX_ORDER + 1):
        require(choose(n, 3) ** 2 == (n * (n - 1) * (n - 2) // 6) ** 2, n)
        cells += 1
    return {
        "order_range": [3, COUNT_FORMULA_MAX_ORDER],
        "orders_checked": cells,
        "formula": "N_3(n)=C(n,3)^2",
        "scope": "Counting formula replay only; no finite count is used as the arbitrary-order proof.",
    }


def interface_regressions():
    first = (make_root(6, "sum", 4, 3), make_root(6, "difference", 5, 1),
             make_root(6, "difference", 6, 2))
    second = (make_root(6, "sum", 4, 3), make_root(6, "difference", 5, 2),
              make_root(6, "difference", 6, 3))
    expected_w = ((4, 3, 2, 1, -6, -5), (1, 3, 4, 2, -6, -5))
    records = []
    for alpha, expected in zip((first, second), expected_w):
        image = mamede_rank_three(alpha)
        w = product_roots(image)
        require(w == expected and inverse_rank_three(w) == alpha, (alpha, image, w))
        require(transported_area(w) == antichain_area(alpha), (alpha, w))
        records.append({
            "input": [root_label(root) for root in alpha],
            "output_reflections": [root_label(root) for root in image],
            "w": list(w),
            "input_singleton_area_sum": antichain_area(alpha),
            "output_area": transported_area(w),
        })
    require(records[0]["w"] != records[1]["w"], records)
    require(ordinary_intersection(make_root(6, "sum", 4, 3), make_root(6, "difference", 5, 1))
            == make_root(6, "difference", 4, 1), "ordinary intersection")
    return {
        "order": 6,
        "ordinary_intersection_rule": (
            "(e4+e3) cap (e5-e1) = e4-e1; using coefficient-one support would wrongly give e4-e3"
        ),
        "old_provisional_collision_was_not_a_counterexample": True,
        "records": records,
    }


def published_example_regression():
    alpha = (
        make_root(9, "sum", 5, 4), make_root(9, "sum", 6, 2), make_root(9, "short", 7),
        make_root(9, "difference", 8, 2), make_root(9, "difference", 9, 3),
    )
    expected = (
        make_root(9, "sum", 9, 2), make_root(9, "sum", 8, 6), make_root(9, "short", 7),
        make_root(9, "difference", 4, 3), make_root(9, "difference", 5, 2),
    )
    image = mamede_general(alpha)
    require(image == expected, (alpha, image, expected))
    w = product_roots(image)
    require(mamede_inverse_from_nc(w) == alpha, (alpha, w))
    require(transported_area(w) == antichain_area(alpha) == 65, (alpha, w))
    return {
        "source_example": "Mamede, Example 3, order 9, five roots",
        "input": [root_label(root) for root in alpha],
        "output_reflections": [root_label(root) for root in image],
        "w": list(w),
        "area": 65,
        "inverse_reconstruction": True,
        "scope": "Literature interface regression only; not an arbitrary-rank theorem claim.",
    }


def metadata():
    return {
        "round": 177,
        "section": 183,
        "title": "Mamede rank-three fibers: corrected support interface and additive Stump area",
        "target_file_read": False,
        "saved_target_compared": False,
        "solver_used": False,
        "natural_area_partner_constructed": False,
        "individual_second_exponent_identified": False,
        "original_problem_solved": False,
        "literature_boundary": (
            "Mamede's support operations, forward bijection, positive-cycle inverse construction, "
            "and opener/closer/transient preservation are literature reproduction.  The positive-cycle "
            "area identity, inverse index-sum area identity, rank-three type-height law, and their "
            "assembly are project-internal analyses; public non-detection is not a priority claim."
        ),
        "sources": [
            {
                "author": "Ricardo Mamede",
                "title": "A bijection between noncrossing and nonnesting partitions of types A and B",
                "publication": "FPSAC 2009, DMTCS Proceedings AK, 597-610",
                "public_copy": "https://dmtcs.episciences.org/2686",
                "used_for": "Definitions 2 and 3 support operations and links; Theorem 3.4 bijection, positive cycles, inverse g, and preserved triples",
            },
            {
                "author": "Christian Stump",
                "title": "More bijective Catalan combinatorics on permutations and on signed permutations",
                "public_copy": "https://arxiv.org/abs/0808.2822",
                "used_for": "Fixed transported-area convention area(w)=l_S(rev(w)); no other statistic is substituted",
            },
        ],
    }


def definitions():
    return {
        "root_convention": "r_1=e_1 and r_i=e_i-e_(i-1); positive roots are short e_i, difference e_i-e_j, and sum e_i+e_j",
        "antichain_order": "All antichains are ordered by strictly increasing last simple-root index",
        "underlying_support": "For alpha=2r_1+...+2r_t+r_(t+1)+...+r_l, underlying support is {r_1,...,r_l}",
        "ordinary_intersection": "supp(alpha cap beta)=underlying_supp(alpha) intersection supp(beta)",
        "d_intersection": "supp(alpha cap^d beta)=D_alpha intersection supp(beta), D_alpha={r_2,...,r_t}",
        "area": "area(w)=l_S(rev(w)); equivalently inv(w_+)+sum_(p:w_p<0)(p-1-w_p) on NC elements",
        "singleton_area": "A(e_i)=2i-1; A(e_i-e_j)=2(i-j)-1; A(e_i+e_j)=2(i+j-1)",
        "product_notation": "Reflection products are composed left to right in product_roots; functions act on the right",
        "diagram_area": "2(sum closers-sum openers)-|transients|-|closers minus openers|",
    }


def arbitrary_order_results():
    return {
        "rank_three_area_additivity": (
            "For every n>=3 and every three-root NN antichain alpha=(alpha1,alpha2,alpha3), "
            "area(f(alpha))=A(alpha1)+A(alpha2)+A(alpha3)."
        ),
        "type_height_law": (
            "area(f(alpha))=2(ht(alpha1)+ht(alpha2)+ht(alpha3))-3-delta, "
            "where delta is the number of sum roots in alpha"
        ),
        "positive_cycle_area_lemma": (
            "For a rank-three NC element, the canonical positive-cycle reflection sequence R satisfies "
            "area(w)=sum_(rho in R) A(rho). Positive, mixed, and zero cycles are counted separately; "
            "negative-negative arcs in a zero cycle are not counted twice."
        ),
        "inverse_index_repairing_lemma": (
            "If g repairs a canonical NC reflection sequence with double subsequence Gamma_d and plain "
            "subsequence Gamma, then sum L_st+sum T=sum last(Gamma)+sum last(Gamma_d)+sum last_double(Gamma_d). "
            "Consequently the total singleton area is unchanged by g."
        ),
        "inverse_area_identity": (
            "sum A(g(R)) = 2 sum L_st + 2 sum T - 2 sum F_st - 2|Gamma_d| + |Gamma| = sum A(R)"
        ),
        "diagram_area_formula": (
            "On rank-three NC images, area(w)=2(sum cl-sum op)-|tr|-|cl minus op|; "
            "this is an independent cross-check, not a replacement for Stump area"
        ),
        "scope": (
            "The registered arbitrary-order theorem is rank three.  No arbitrary-rank Mamede transport "
            "theorem is claimed from the present implementation, and no higher-rank interface anomaly "
            "is used as a mathematical counterexample."
        ),
    }


def build_analysis():
    orders = [verify_order(n) for n in range(3, EXHAUSTIVE_MAX_ORDER + 1)]
    pair_regression = verify_pair_regression()
    count_replay = verify_count_formula_replay()
    interface = interface_regressions()
    published = published_example_regression()
    total = sum(row["rank_three_antichains_checked"] for row in orders)
    require(total == 1742, total)
    return {
        "metadata": metadata(),
        "definitions": definitions(),
        "arbitrary_order_results": arbitrary_order_results(),
        "exhaustive_orders": orders,
        "rank_two_regression": pair_regression,
        "count_formula_replay": count_replay,
        "support_interface_regression": interface,
        "published_example_regression": published,
        "summary": {
            "exhaustive_order_range": [3, EXHAUSTIVE_MAX_ORDER],
            "full_nc_order_range": [3, FULL_NC_MAX_ORDER],
            "rank_three_antichains_checked": total,
            "rank_three_nc_images_checked": total,
            "distinct_nc_images_checked": total,
            "inverse_reconstruction_checks": total,
            "direct_rev_brenti_area_checks": total,
            "compact_area_checks": total,
            "area_additivity_checks": total,
            "type_height_area_law_checks": total,
            "diagram_area_formula_checks": total,
            "signed_permutations_scanned_for_full_comparison": sum(
                row["signed_permutations_scanned_for_full_comparison"] for row in orders),
            "nc_elements_scanned_for_full_comparison": sum(
                row["nc_elements_scanned_for_full_comparison"] for row in orders),
            "full_rank_three_nc_elements_matched": sum(
                row["full_rank_three_nc_elements_matched"] for row in orders),
            "rank_two_regressions_checked": pair_regression["rank_two_antichains_checked"],
            "support_collision_regressions_checked": 2,
            "published_five_root_examples_checked": 1,
            "rank_three_area_additivity_proved": "every n>=3 and every three-root NN antichain",
            "arbitrary_rank_area_additivity_proved": False,
            "saved_target_coefficients_used": False,
            "natural_area_partner_constructed": False,
            "actual_individual_second_exponent_identified": False,
            "arbitrary_order_saved_target_proved": False,
            "complete_target_decomposition_constructed": False,
            "original_problem_solved": False,
        },
        "evidence_boundary": {
            "arbitrary_order_results": [
                "rank-three area additivity for every n",
                "the positive-cycle area and inverse index-repairing lemmas used in the proof",
                "the rank-three root-type/root-height formula",
            ],
            "finite_computation": (
                "Orders 3 through 7 exhaust 1742 rank-three NN antichains.  Each image is rank-three NC, "
                "has distinct output, returns to its input under the independently constructed g, and "
                "passes direct, compact, singleton-sum, type-height, and diagram-area checks.  Orders 3 "
                "through 6 additionally match the full rank-three NC fibers by signed-permutation scan."
            ),
            "independent_verification": (
                "The independent entry uses Euclidean root vectors, reconstructs support operations and "
                "the forward and inverse maps with the standard library alone, and rebuilds every witness "
                "field without importing typeb or reading a file."
            ),
            "interface_correction": (
                "The earlier coefficient-one ordinary intersection was an implementation error.  The two "
                "apparent order-six collisions are distinct under Definition 2 and are retained as regressions."
            ),
            "higher_rank_boundary": (
                "No arbitrary-rank theorem or higher-rank counterexample is registered.  Exploratory "
                "higher-rank inverse-interface behavior remains outside this witness."
            ),
            "not_a_partner_result": (
                "The theorem transports area on rank-three fibers.  It does not identify a path statistic, "
                "a second exponent, or a q-t symmetry mechanism."
            ),
            "saved_target_audit": "Not run: no partner statistic or target-matching construction is proposed.",
            "natural_area_partner_constructed": False,
            "actual_individual_second_exponent_identified": False,
            "arbitrary_order_saved_target_proved": False,
            "complete_target_decomposition_constructed": False,
            "original_problem_solved": False,
        },
    }


def main():
    sys.stdout.buffer.write(canonical_bytes(build_analysis()))


if __name__ == "__main__":
    main()
