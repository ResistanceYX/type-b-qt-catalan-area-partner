#!/usr/bin/env python3
"""Round 178 independent standard-library verifier with no file I/O.

Roots are Euclidean vectors rather than the main entry's root triples.  The
forward links, signed permutations, NC test, areas, block triples, and complete
NC scans are reconstructed directly.  No inverse map, project import, saved
q,t target, partner candidate, solver, or file input/output is used.  Canonical
JSON is written only to stdout.
"""
from __future__ import annotations

import itertools
import json
import math
import sys
from collections import Counter

EXHAUSTIVE_MAX_ORDER = 7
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

def rows(counter):
    return [[key, counter[key]] for key in sorted(counter)]


def roots_from_triples(n, specifications):
    return tuple(make_root(n, *specification) for specification in specifications)


def product(n, roots):
    return identity(n) if not roots else product_roots(roots)


def mamede_map(n, antichain):
    if antichain == ():
        return ()
    image = mamede_general(antichain)
    require(all(len(root) == n for root in image), (n, antichain, image))
    return image


def verify_order(n):
    require(type(n) is int and 1 <= n <= EXHAUSTIVE_MAX_ORDER, n)
    images = set()
    areas = Counter()
    rank_counts = []
    total = 0
    for rank in range(n + 1):
        antichains = antichains_of_rank(n, rank)
        require(len(antichains) == choose(n, rank) ** 2, (n, rank))
        rank_counts.append([rank, len(antichains)])
        for alpha in antichains:
            nn = product(n, alpha)
            image = mamede_map(n, alpha)
            w = product(n, image)
            expected = antichain_area(alpha)
            direct = transported_area(w)
            compact = compact_area(w)
            require(expected == height_area(alpha), (n, alpha))
            require(diagram_area(nn) == expected, (n, alpha, nn))
            require(direct == compact == diagram_area(w) == expected,
                    (n, alpha, image, w, direct, compact, expected))
            require(antichain_area(image) == expected, (n, alpha, image))
            require(opener_closer_transient(nn) == opener_closer_transient(w), (n, alpha, w))
            require(reflection_length(w) == rank and is_nc(w), (n, rank, alpha, w))
            require(w not in images, (n, rank, alpha, w))
            images.add(w)
            areas[direct] += 1
            total += 1
    require(total == choose(2 * n, n), (n, total))
    signed_count = 0
    all_nc = set()
    for w in signed_permutations(n):
        signed_count += 1
        if is_nc(w):
            all_nc.add(w)
    require(signed_count == 2 ** n * math.factorial(n), (n, signed_count))
    require(images == all_nc, (n, len(images), len(all_nc), images ^ all_nc))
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
        "signed_permutations_scanned_for_full_comparison": signed_count,
        "nc_elements_scanned_for_full_comparison": len(all_nc),
        "full_nc_elements_matched": len(all_nc),
        "rank_antichain_counts": rank_counts,
        "area_histogram": rows(areas),
    }


def literal_inverse_seam():
    alpha = roots_from_triples(7, (
        ("sum", 4, 3), ("difference", 5, 1),
        ("difference", 6, 2), ("difference", 7, 3),
    ))
    image = mamede_map(7, alpha)
    w = product(7, image)
    roots = canonical_nc_roots(w)
    expected_roots = roots_from_triples(7, (
        ("sum", 7, 6), ("difference", 5, 1),
        ("difference", 3, 2), ("difference", 4, 3),
    ))
    require(roots == expected_roots, roots)
    gamma_d = [root for root in roots if classify(root)[0] == "sum"]
    gamma = [root for root in roots if classify(root)[0] != "sum"]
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
            if alpha_support <= set(range(2, last_double_index(root) + 1)):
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
    t_values = sorted(
        [last_double_index(root) for root in gamma_d if root not in gamma_d_prime]
        + [last_index(root) for root in gamma_prime], reverse=True)
    firsts = sorted(first_index(root) for root in gamma)
    lasts = sorted([last_index(root) for root in gamma if root not in gamma_prime]
                   + [last_index(root) for root in gamma_d]
                   + [last_double_index(root) for root in gamma_d_prime])
    require(t_values == [4] and firsts == [2, 3, 4] and lasts == [3, 5, 6, 7],
            (t_values, firsts, lasts))
    require(t_values[0] >= lasts[0], (t_values, lasts))
    require(is_nc(w) and transported_area(w) == antichain_area(alpha) == 33, (alpha, image, w))
    return {
        "order": 7,
        "rank": 4,
        "input": [root_label(root) for root in alpha],
        "forward_output": [root_label(root) for root in image],
        "w": list(w),
        "canonical_positive_cycle_roots": [root_label(root) for root in roots],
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


def published_example_regression():
    alpha = roots_from_triples(9, (
        ("sum", 5, 4), ("sum", 6, 2), ("short", 7, 0),
        ("difference", 8, 2), ("difference", 9, 3),
    ))
    expected = roots_from_triples(9, (
        ("sum", 9, 2), ("sum", 8, 6), ("short", 7, 0),
        ("difference", 4, 3), ("difference", 5, 2),
    ))
    image = mamede_map(9, alpha)
    require(image == expected, (alpha, image, expected))
    nn = product(9, alpha)
    w = product(9, image)
    require(diagram_area(nn) == antichain_area(alpha) == 65, alpha)
    require(transported_area(w) == diagram_area(w) == 65, w)
    require(opener_closer_transient(nn) == opener_closer_transient(w), w)
    return {
        "source_example": "Mamede, order 9, five roots",
        "input": [root_label(root) for root in alpha],
        "forward_output": [root_label(root) for root in image],
        "w": list(w),
        "area": 65,
        "inverse_used": False,
    }


def verify_count_formula_replay():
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


def main():
    result = build_analysis()
    sys.stdout.buffer.write(canonical_bytes(result))


if __name__ == "__main__":
    main()
