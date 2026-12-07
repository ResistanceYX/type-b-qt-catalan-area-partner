#!/usr/bin/env python3
"""Round 181 independent standard-library verifier with no file I/O.

Roots are Euclidean vectors. The forward map, positive-cycle interface, literal
index construction, and formal non-root expression are reconstructed without
importing the project. No saved target, partner statistic, solver, or file input
is used. Canonical JSON is written only to stdout.
"""
from __future__ import annotations

import itertools
import json
import math
import sys
from collections import Counter

FAMILY_REPLAY_ORDERS = (7, 8, 50)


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


def literal_index_data(roots):
    gamma_d = [root for root in roots if classify(root)[0] == "sum"]
    gamma = [root for root in roots if classify(root)[0] != "sum"]
    require(tuple(gamma_d + gamma) == tuple(roots), ("double-root prefix", roots))
    gamma_bar = list(gamma)
    if gamma_bar and first_index(gamma_bar[0]) == 1:
        gamma_bar.pop(0)
    gamma_prime = []
    gamma_d_prime = []
    while gamma_bar:
        alpha_i = gamma_bar[0]
        alpha_support = set(support(alpha_i))
        eligible = [root for root in gamma_d if root not in gamma_d_prime
                    and alpha_support <= set(range(2, last_double_index(root) + 1))]
        if eligible:
            alpha_j = eligible[-1]
            contained = [root for root in gamma_bar
                         if set(support(root)) <= alpha_support]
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
    require(len(t_values) == len(gamma_d), (roots, t_values))
    require(len(firsts) == len(gamma) and len(lasts) == len(roots), (roots, firsts, lasts))
    pairs = list(zip(t_values, lasts[:len(t_values)]))
    return {
        "gamma_d": [root_label(root) for root in gamma_d],
        "gamma": [root_label(root) for root in gamma],
        "gamma_prime": [root_label(root) for root in gamma_prime],
        "gamma_d_prime": [root_label(root) for root in gamma_d_prime],
        "T_descending": t_values,
        "F_st_ascending": firsts,
        "L_st_ascending": lasts,
        "sum_root_pairs_t_l": [list(pair) for pair in pairs],
        "invalid_pairs_t_must_be_less_than_l": [list(pair) for pair in pairs if pair[0] >= pair[1]],
    }


def inverse_component(roots):
    n = len(roots[0])
    data = literal_index_data(roots)
    d = len(data["T_descending"])
    answer = []
    for t, last in data["sum_root_pairs_t_l"]:
        if t >= last:
            raise VerificationError((n, t, last))
        answer.append(sum_root(n, t, last))
    answer += [interval_root(n, first, last)
               for first, last in zip(data["F_st_ascending"], data["L_st_ascending"][d:])]
    return tuple(answer)


def mamede_inverse_from_nc(w):
    n = validate_w(w)
    roots = canonical_nc_roots(w)
    if not roots:
        require(w == identity(n), (n, w))
        return ()
    answer = tuple(root for component in root_sequence_components(roots)
                   for root in inverse_component(component))
    require(len(answer) == len(roots), (n, w, roots, answer))
    return canonical_antichain(answer) if answer else ()




def embedded_antichain(n):
    require(type(n) is int and n >= 7, n)
    return (
        make_root(n, "sum", 4, 3), make_root(n, "difference", 5, 1),
        make_root(n, "difference", 6, 2), make_root(n, "difference", 7, 3),
    )


def embedded_permutation(n):
    require(type(n) is int and n >= 7, n)
    return (5, 3, 4, 2, 1, -7, -6) + tuple(range(8, n + 1))


def formal_sum_coordinates(n, t, last):
    require(type(n) is int and n >= 1, n)
    require(type(t) is int and type(last) is int and 1 <= t <= n and 1 <= last <= n,
            (n, t, last))
    return tuple(2 if k + 1 <= t else 1 if t < k + 1 <= last else 0
                 for k in range(n))


def sparse(values):
    return [[index + 1, value] for index, value in enumerate(values) if value]


def euclidean_from_simple(values):
    require(values and all(type(value) is int for value in values), values)
    vector = tuple(values[k] - values[k + 1] for k in range(len(values) - 1)) + (values[-1],)
    suffix = [0] * len(values)
    suffix[-1] = vector[-1]
    for k in range(len(values) - 2, -1, -1):
        suffix[k] = vector[k] + suffix[k + 1]
    require(tuple(suffix) == values, (values, vector))
    return vector


def positive_root_label_or_none(vector):
    try:
        coordinates(vector)
        classify(vector)
    except VerificationError:
        return None
    return root_label(vector)


def family_replay(n):
    require(type(n) is int and n >= 7, n)
    alpha = embedded_antichain(n)
    image = mamede_general(alpha)
    require(tuple(root_label(root) for root in image)
            == ("e7+e6", "e3-e2", "e5-e1", "e4-e3"), (n, image))
    w = product_roots(image)
    require(w == embedded_permutation(n), (n, w))
    require(is_nc(w) and reflection_length(w) == 4, (n, w))
    roots = canonical_nc_roots(w)
    require(tuple(root_label(root) for root in roots)
            == ("e7+e6", "e5-e1", "e3-e2", "e4-e3"), (n, roots))
    trace = literal_index_data(roots)
    require(trace["T_descending"] == [4], trace)
    require(trace["F_st_ascending"] == [2, 3, 4], trace)
    require(trace["L_st_ascending"] == [3, 5, 6, 7], trace)
    require(trace["sum_root_pairs_t_l"] == [[4, 3]], trace)

    simple = formal_sum_coordinates(n, 4, 3)
    vector = euclidean_from_simple(simple)
    require(vector == tuple(2 if index == 3 else 0 for index in range(n)), (n, vector))
    require(positive_root_label_or_none(vector) is None, (n, vector))
    require(sum(abs(value) for value in vector) == 2, (n, vector))
    double_count = len(trace["T_descending"])
    remaining = tuple(interval_root(n, first, last)
                      for first, last in zip(trace["F_st_ascending"],
                                             trace["L_st_ascending"][double_count:]))
    require(tuple(root_label(root) for root in remaining)
            == ("e5-e1", "e6-e2", "e7-e3"), (n, remaining))
    require(transported_area(w) == compact_area(w)
            == sum(area_formula(root) for root in alpha) == 33, (n, w))
    require(root_label(sum_root(n, 3, 4)) == "e4+e3", n)
    cycles = ["(" + ",".join(str(entry) for entry in cycle) + ")"
              for cycle in positive_cycles(w) if len(cycle) > 1]
    require(cycles == ["(1,5)", "(2,3,4)", "(6,-7)"], (n, cycles))
    return {
        "order": n,
        "rank": 4,
        "input": [root_label(root) for root in alpha],
        "forward_output": [root_label(root) for root in image],
        "w": list(w),
        "fixed_points_added": list(range(8, n + 1)),
        "forward_image_is_nc": True,
        "input_area_sum": 33,
        "output_area": 33,
        "nontrivial_positive_cycles": cycles,
        "canonical_positive_cycle_roots": [root_label(root) for root in roots],
        "literal_trace": trace,
        "printed_pair_t_1_l_1": [4, 3],
        "intended_positive_sum_inequality_t_1_less_than_l_1": False,
        "printed_first_sum_expression": {
            "written_prefix_end_t_1": 4,
            "written_terminal_interval_start_and_end": [5, 3],
            "terminal_interval_is_empty": True,
            "simple_root_coordinates": list(simple),
            "nonzero_simple_root_coordinates": sparse(simple),
            "euclidean_vector": list(vector),
            "nonzero_euclidean_coordinates": sparse(vector),
            "formal_value": "2e4",
            "positive_root_label": None,
            "is_positive_root": False,
        },
        "remaining_printed_output_roots": [root_label(root) for root in remaining],
        "printed_output_is_a_positive_root_antichain": False,
        "contradicts_printed_antichain_assertion": True,
        "local_coordinate_swap_would_give": "e4+e3",
        "local_coordinate_swap_is_a_printed_rule": False,
        "general_coordinate_swap_repair_proved": False,
    }


def metadata():
    return {
        "round": 181,
        "date": "2026-12-07",
        "literature": {
            "author": "Ricardo Mamede",
            "formal_version": (
                "A bijection between noncrossing and nonnesting partitions of types A and B, "
                "FPSAC 2009, Theorem 3.4"
            ),
            "formal_url": "https://dmtcs.episciences.org/2686",
            "formal_source_url": "https://arxiv.org/e-print/0810.1422",
            "extended_version": (
                "A bijection between noncrossing and nonnesting partitions of types A, B and C, "
                "2011, Theorem 4.12, pages 86-87"
            ),
            "extended_url": "https://cdm.ucalgary.ca/article/view/62092/46719",
            "versions_directly_compared": 2,
            "shared_scope": (
                "Both versions define T in descending order and L_st in ascending order, pair t_i "
                "with l_i, and assign the doubled simple-root prefix using t_i before l_i."
            ),
        },
        "targeted_public_correction_search": {
            "performed_on": "2026-12-07",
            "formal_correction_for_this_inverse_construction_located": False,
            "scope": (
                "Targeted title, author, arXiv, erratum, corrigendum, and correction searches only. "
                "Not locating a correction is not a proof that none exists."
            ),
        },
        "target_file_read": False,
        "saved_target_compared": False,
        "solver_used": False,
        "github_uploaded": False,
        "old_formal_witnesses_modified": False,
    }


def coordinate_orientation_audit():
    return {
        "root_convention": "r_1=e_1 and r_i=e_i-e_(i-1) for i>=2",
        "paper_positive_sum_identity": (
            "For i>j, e_i+e_j=2r_1+...+2r_j+r_(j+1)+...+r_i; hence the doubled-prefix "
            "coordinate is the smaller Euclidean subscript."
        ),
        "paper_output_order": (
            "The first r printed outputs use t_i as the doubled-prefix endpoint and l_i as the "
            "terminal endpoint, paired from descending T and ascending L_st."
        ),
        "code_output_order_matches_paper": True,
        "previous_rounds_transposed_t_and_l": False,
        "coordinate_transposition_explains_round_179_failure": False,
        "rounds_179_and_180_require_correction_for_this_reason": False,
        "local_swap_observation": (
            "Replacing (4,3) by (3,4) in this single example would give e4+e3, but that is an "
            "additional unprinted rule. It is not attributed to Mamede and is not promoted to a "
            "general repair."
        ),
        "editorial_inequality_note": {
            "F_st_defines_only": "f_(r+1),...,f_k",
            "printed_first_inequality_uses": "f_i<l_i for i=1,...,r",
            "natural_sum_root_reading_would_require": "t_i<l_i",
            "used_to_establish_the_counterexample": False,
            "scope": (
                "This is a separate possible typo in an inequality. The counterexample uses the "
                "explicit root formula and the explicit final antichain assertion, not a preferred "
                "repair of that typo."
            ),
        },
    }


def arbitrary_order_theorem():
    return {
        "statement": (
            "For every integer n>=7, w_n=(5,3,4,2,1,-7,-6,8,...,n) is an NC(B_n) element for "
            "which the printed inverse construction gives T={4}, F_st={2,3,4}, and "
            "L_st={3,5,6,7}. Its first sum-root expression has (t_1,l_1)=(4,3), an empty "
            "terminal interval, and formal value 2r_1+2r_2+2r_3+2r_4=2e4. This is not a positive "
            "root, so the printed assertion that the construction outputs a root-poset antichain "
            "fails for this valid input."
        ),
        "source_assertion_counterexample": True,
        "fixed_point_embedding": (
            "Every added point is a positive singleton cycle. It adds no reflection or root and "
            "leaves the positive-cycle word, supports, Gamma sets, T, F_st, L_st, and the formal "
            "output expression unchanged. Thus the proof is symbolic and valid for every n>=7."
        ),
        "proved_without_finite_enumeration": True,
        "coordinate_transposition_of_previous_implementation_detected": False,
        "printed_inverse_proof_gap_located": True,
        "inverse_repair_constructed": False,
        "mamede_forward_bijection_refuted": False,
        "round_178_area_theorem_refuted": False,
        "scope": (
            "The counterexample concerns the printed inverse proof under its explicit root and "
            "ordering rules. It does not exhibit two NN inputs with the same forward image, an NN "
            "input outside NC, or a failed forward round-trip by a corrected inverse. Consequently "
            "it does not refute the forward bijection statement, triple preservation, or the "
            "independent round-178 area proof."
        ),
    }


def build_analysis():
    family = [family_replay(n) for n in FAMILY_REPLAY_ORDERS]
    require(all(row["printed_first_sum_expression"]["formal_value"] == "2e4" for row in family),
            family)
    require(all(not row["printed_first_sum_expression"]["is_positive_root"] for row in family),
            family)
    require(all(row["contradicts_printed_antichain_assertion"] for row in family), family)
    return {
        "metadata": metadata(),
        "coordinate_orientation_audit": coordinate_orientation_audit(),
        "arbitrary_order_theorem": arbitrary_order_theorem(),
        "fixed_point_family_replays": family,
        "summary": {
            "source_assertion_counterexample_proved_for_all_n_at_least": 7,
            "source_versions_directly_compared": 2,
            "family_formula_replay_orders": list(FAMILY_REPLAY_ORDERS),
            "printed_pair_t_l": [4, 3],
            "printed_first_formal_value": "2e4",
            "printed_first_expression_is_positive_root": False,
            "coordinate_transposition_of_previous_rounds_detected": False,
            "rounds_179_180_require_correction_for_coordinate_orientation": False,
            "printed_inverse_proof_gap_located": True,
            "formal_correction_located_in_targeted_search": False,
            "inverse_repair_constructed": False,
            "area_counterexample": False,
            "mamede_forward_bijection_refuted": False,
            "round_178_area_theorem_refuted": False,
            "saved_target_coefficients_used": False,
            "natural_area_partner_constructed": False,
            "actual_individual_second_exponent_identified": False,
            "arbitrary_order_saved_target_proved": False,
            "complete_target_decomposition_constructed": False,
            "original_problem_solved": False,
        },
        "evidence_boundary": {
            "arbitrary_order": (
                "The fixed-point functoriality lemma proves the assertion-level counterexample for "
                "every n>=7. Replays at orders 7, 8, and 50 only check the displayed closed formulas."
            ),
            "source_search": (
                "The 2009 conference and 2011 extended versions were directly compared at the relevant "
                "construction. The targeted public search did not locate a formal correction, but this "
                "negative search result is not an exhaustive bibliographic theorem."
            ),
            "older_results": (
                "Rounds 179 and 180 used the same coordinate direction as the source and require no "
                "correction on that ground. Round 178 remains unchanged because its area proof never "
                "used the inverse."
            ),
            "not_a_forward_counterexample": (
                "A defective printed inverse argument is logically distinct from non-bijectivity of the "
                "forward map. No area, NC-membership, forward-collision, or triple-preservation "
                "counterexample is claimed."
            ),
            "not_a_repair": (
                "No coordinate swap, sorting rule, or alternative inverse is promoted. No natural area "
                "partner, individual second exponent, saved-target theorem, or complete target "
                "decomposition is constructed."
            ),
            "original_problem_solved": False,
        },
    }


def main():
    result = build_analysis()
    sys.stdout.buffer.write(canonical_bytes(result))


if __name__ == "__main__":
    main()
