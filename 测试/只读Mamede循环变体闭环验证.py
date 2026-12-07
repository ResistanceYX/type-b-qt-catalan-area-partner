#!/usr/bin/env python3
"""Round 180 independent standard-library verifier with no file I/O.

Euclidean root vectors, all cycle representatives/rotations, every tied sort
order, reflection products, and the literal inverse are reconstructed without
importing the project.  No saved target, solver, or file input is used.
Canonical JSON is written only to stdout.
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


def admissible_rotations(cycle):
    variants = []
    for sign in (1, -1):
        signed = [sign * entry for entry in cycle]
        for offset in range(len(signed)):
            rotated = signed[offset:] + signed[:offset]
            if rotated[0] < 0:
                continue
            prefix = 0
            while prefix < len(rotated) and rotated[prefix] > 0:
                prefix += 1
            if any(entry > 0 for entry in rotated[prefix:]):
                continue
            if rotated not in variants:
                variants.append(rotated)
    return variants


def family_cycle_choices(n):
    w = embedded_permutation(n)
    cycles = positive_cycles(w)
    choices = [admissible_rotations(cycle) for cycle in cycles]
    nontrivial = [(cycle, option) for cycle, option in zip(cycles, choices) if len(cycle) > 1]
    require([len(cycle) for cycle, _ in nontrivial] == [2, 3, 2], (n, nontrivial))
    require([len(option) for _, option in nontrivial] == [2, 3, 2], (n, choices))
    require(all(len(option) == 1 for cycle, option in zip(cycles, choices)
                if len(cycle) == 1), (n, choices))
    return w, choices


def root_sort_key(root):
    return min(index + 1 for index, value in enumerate(root) if value != 0)


def tied_key_orders(roots):
    if not roots:
        return [()]
    keys = sorted({root_sort_key(root) for root in roots})
    groups = [[root for root in roots if root_sort_key(root) == key] for key in keys]
    per_group = [list(itertools.permutations(group)) for group in groups]
    return [tuple(root for group in selected for root in group)
            for selected in itertools.product(*per_group)]


def enumerate_root_sequences(n):
    w, choices = family_cycle_choices(n)
    rows = {}
    cycle_choice_count = 0
    ordered_variant_count = 0
    for selected_cycles in itertools.product(*choices):
        cycle_choice_count += 1
        mixed = []
        positive = []
        for cycle in selected_cycles:
            for root in cycle_roots(n, cycle):
                (mixed if classify(root)[0] in {"sum", "short"} else positive).append(root)
        for left, right in itertools.product(tied_key_orders(mixed), tied_key_orders(positive)):
            ordered_variant_count += 1
            roots = left + right
            require(product_roots(canonical_nc_roots(w)) == w, (n, "canonical factorization"))
            rows.setdefault(roots, {"roots": roots, "occurrences": 0})
            rows[roots]["occurrences"] += 1
    require(cycle_choice_count == 12, (n, cycle_choice_count))
    require(ordered_variant_count == 16, (n, ordered_variant_count))
    require(len(rows) == 4 and all(row["occurrences"] == 4 for row in rows.values()), (n, rows))
    return w, list(rows.values()), cycle_choice_count, ordered_variant_count


def expected_root_sequences(n):
    double = make_root(n, "sum", 7, 6)
    first = make_root(n, "difference", 5, 1)
    return {
        (double, first, make_root(n, "difference", 3, 2), make_root(n, "difference", 4, 3)): "standard_illegal_pair",
        (double, first, make_root(n, "difference", 4, 2), make_root(n, "difference", 4, 3)): "rotation_product_reversed",
        (double, first, make_root(n, "difference", 4, 2), make_root(n, "difference", 3, 2)): "tied_order_non_antichain",
        (double, first, make_root(n, "difference", 3, 2), make_root(n, "difference", 4, 2)): "tied_swap_product_reversed",
    }


def labels(roots):
    return [root_label(root) for root in roots]


def safe_antichain(roots):
    try:
        canonical_antichain(tuple(roots))
    except VerificationError as exc:
        return False, str(exc.args)
    return True, None


def classify_root_sequence(n, roots, w):
    branch = expected_root_sequences(n)[roots]
    product = product_roots(roots)
    row = {
        "branch": branch,
        "roots": labels(roots),
        "positive_root_sort_keys": [root_sort_key(root) for root in roots
                                    if classify(root)[0] not in {"sum", "short"}],
        "product": list(product),
        "product_equals_input": product == w,
    }
    if product != w:
        expected = (5, 4, 2, 3, 1, -7, -6) + tuple(range(8, n + 1))
        require(product == expected, (n, roots, product, expected))
        row["failure"] = "the sorted reflection product reverses (2,3,4), so it is not a factorization of the input"
        return row
    trace = literal_index_data(roots)
    row["literal_trace"] = trace
    if branch == "standard_illegal_pair":
        require(trace["sum_root_pairs_t_l"] == [[4, 3]], (n, trace))
        require(trace["invalid_pairs_t_must_be_less_than_l"] == [[4, 3]], (n, trace))
        row["failure"] = "the literal formula requests the non-root sum pair (4,3)"
        row["invalid_pairs"] = [[4, 3]]
        return row
    require(branch == "tied_order_non_antichain", (n, branch, roots))
    require(trace["T_descending"] == [3], (n, trace))
    require(trace["F_st_ascending"] == [2, 3, 3], (n, trace))
    require(trace["L_st_ascending"] == [4, 5, 6, 7], (n, trace))
    require(trace["sum_root_pairs_t_l"] == [[3, 4]], (n, trace))
    answer = tuple(root for component in root_sequence_components(roots)
                   for root in inverse_component(component))
    expected_answer = (
        make_root(n, "sum", 4, 3), make_root(n, "difference", 5, 1),
        make_root(n, "difference", 6, 2), make_root(n, "difference", 7, 2),
    )
    require(answer == expected_answer, (n, answer))
    valid, error = safe_antichain(answer)
    require(not valid and error is not None, (n, answer, error))
    require(root_leq(make_root(n, "difference", 6, 2), make_root(n, "difference", 7, 2)), (n, answer))
    row["literal_output"] = labels(answer)
    row["literal_output_is_nn_antichain"] = False
    row["comparable_output_pair"] = ["e6-e2", "e7-e2"]
    row["failure"] = "the legal roots e6-e2 and e7-e2 are comparable, so the output leaves NN"
    return row


def family_replay(n):
    require(type(n) is int and n >= 7, n)
    alpha = embedded_antichain(n)
    image = mamede_general(alpha)
    expected_image = (
        make_root(n, "sum", 7, 6), make_root(n, "difference", 3, 2),
        make_root(n, "difference", 5, 1), make_root(n, "difference", 4, 3),
    )
    require(image == expected_image, (n, image))
    require(product_roots(image) == embedded_permutation(n), (n, image))
    old_trace = literal_index_data(canonical_nc_roots(embedded_permutation(n)))
    require(old_trace["sum_root_pairs_t_l"] == [[4, 3]], (n, old_trace))
    w, variants, cycle_choices, ordered_variants = enumerate_root_sequences(n)
    require(w == embedded_permutation(n), (n, w))
    require(is_nc(w) and reflection_length(w) == 4, (n, w))
    require(transported_area(w) == compact_area(w) == 33, (n, w))
    rows = []
    for variant in variants:
        row = classify_root_sequence(n, variant["roots"], w)
        row["ordered_occurrences"] = variant["occurrences"]
        rows.append(row)
    rows.sort(key=lambda row: row["branch"])
    require([row["branch"] for row in rows] == [
        "rotation_product_reversed", "standard_illegal_pair",
        "tied_order_non_antichain", "tied_swap_product_reversed",
    ], (n, rows))
    require(sum(row["product_equals_input"] for row in rows) == 2, (n, rows))
    require(not any(row.get("literal_output_is_nn_antichain", False) for row in rows), (n, rows))
    canonical = canonical_nc_roots(w)
    canonical_row = next(row for row in rows if row["roots"] == labels(canonical))
    require(canonical_row["branch"] == "standard_illegal_pair", (n, canonical_row))
    return {
        "order": n,
        "w": list(w),
        "fixed_points_added": list(range(8, n + 1)),
        "cycle_orbits": ["(1,5)", "(2,3,4)", "(6,-7)"],
        "nontrivial_cycle_admissible_choice_counts": [2, 3, 2],
        "cycle_representative_rotation_choices": cycle_choices,
        "ordered_sort_variants_before_deduplication": ordered_variants,
        "distinct_root_sequences": len(rows),
        "product_preserving_root_sequences": 2,
        "successful_inverse_sequences": 0,
        "old_round_179_trace_confirmed": old_trace,
        "variants": rows,
    }

def metadata() -> dict:
    return {
        "round": 180,
        "date": "2026-12-07",
        "literature": {
            "author": "Ricardo Mamede",
            "formal_version": "A bijection between noncrossing and nonnesting partitions of types A and B, FPSAC 2009, Theorem 3.4",
            "formal_url": "https://dmtcs.episciences.org/2686",
            "extended_version": "A bijection between noncrossing and nonnesting partitions of types A, B and C, 2011, Theorem 4.12",
            "extended_url": "https://cdm.ucalgary.ca/article/view/62092/46719",
            "scope": "The positive-cycle sign-prefix decomposition, representative/rotation choice, least-positive ordering, and literal index formula.",
        },
        "target_file_read": False,
        "saved_target_compared": False,
        "solver_used": False,
        "github_uploaded": False,
        "old_formal_witnesses_modified": False,
    }

def arbitrary_order_theorem() -> dict:
    return {
        "general_fixed_point_functoriality": (
            "For every NC element w in B_m and every n>=m, trailing fixed-point embedding adds only "
            "positive singleton cycles. It adds no transposition or root and leaves every cycle choice, "
            "least-positive key, tied order, reflection product, Gamma trace, and literal output unchanged."
        ),
        "standard_cycle_normal_form": (
            "Under the standard least-positive cycle notation, the positive-cycle representative and its "
            "rotation are unique. Disjoint cycle supports make the mixed sort keys distinct and the "
            "ordinary positive sort keys distinct in that normal form; hence the canonical root word is fixed."
        ),
        "statement": (
            "For every n>=7, no representative, rotation, or tied least-positive sort order admitted by the "
            "printed sign-prefix rule turns the order-seven literal-inverse witness into a correct inverse. "
            "The standard word requests (4,3); one nonstandard word leaves NN with comparable output roots; "
            "the other two sorted words do not multiply back to the input."
        ),
        "local_exact_classification": (
            "At order 7 there are 12 representative/rotation choices and 16 ordered variants before "
            "deduplication, but only four distinct root words. The exact four-row table is a finite local "
            "lemma; the general fixed-point lemma, not numerical extrapolation, supplies every n>=7."
        ),
        "cycle_variant_repair_exists_within_adjudicated_interface": False,
        "inverse_repair_constructed": False,
        "mamede_forward_bijection_refuted": False,
        "round_178_area_theorem_refuted": False,
        "round_179_obstruction_refuted": False,
        "original_problem_solved": False,
    }

def build_analysis() -> dict:
    family = [family_replay(n) for n in FAMILY_REPLAY_ORDERS]
    require(all(row["cycle_representative_rotation_choices"] == 12 for row in family), family)
    require(all(row["ordered_sort_variants_before_deduplication"] == 16 for row in family), family)
    require(all(row["distinct_root_sequences"] == 4 and row["successful_inverse_sequences"] == 0
                for row in family), family)
    return {
        "metadata": metadata(),
        "arbitrary_order_theorem": arbitrary_order_theorem(),
        "fixed_point_family_replays": family,
        "summary": {
            "cycle_variant_closure_proved_for_all_n_at_least": 7,
            "family_formula_replay_orders": list(FAMILY_REPLAY_ORDERS),
            "cycle_representative_rotation_choices_per_order": 12,
            "ordered_sort_variants_per_order": 16,
            "distinct_root_sequences_per_order": 4,
            "product_preserving_root_sequences_per_order": 2,
            "invalid_standard_sequences_per_order": 1,
            "non_nesting_output_sequences_per_order": 1,
            "product_reversing_sequences_per_order": 2,
            "successful_inverse_sequences_per_order": 0,
            "paper_native_cycle_variant_repair_found": False,
            "inverse_repair_constructed": False,
            "area_counterexample": False,
            "mamede_forward_bijection_refuted": False,
            "saved_target_coefficients_used": False,
            "natural_area_partner_constructed": False,
            "actual_individual_second_exponent_identified": False,
            "arbitrary_order_saved_target_proved": False,
            "complete_target_decomposition_constructed": False,
            "original_problem_solved": False,
        },
        "evidence_boundary": {
            "arbitrary_order": (
                "The general fixed-point functoriality lemma lifts the exact order-seven classification to "
                "every n>=7. Replays at orders 7, 8, and 50 check the closed formulas only."
            ),
            "scope": (
                "Only cycle representatives, rotations, sign-prefix forms, and tied least-positive orders "
                "are closed. This is not a proof that no different inverse algorithm can exist."
            ),
            "older_results": (
                "Round 179 remains correct under the standard positive-cycle interface, and the stronger "
                "variant audit does not refute Mamede's forward bijection. Round 178 never used the inverse."
            ),
            "not_a_repair": (
                "The nonstandard tied order producing legal roots is rejected because its output is not an "
                "NN antichain; it is not promoted to a repaired inverse or a new candidate."
            ),
            "original_problem_solved": False,
        },
    }


def main():
    result = build_analysis()
    sys.stdout.buffer.write(canonical_bytes(result))


if __name__ == "__main__":
    main()
