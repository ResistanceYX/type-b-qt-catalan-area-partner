#!/usr/bin/env python3
"""Round 183 independent standard-library verifier with no file I/O.

Euclidean root vectors, forward Mamede recursion, signed cycles, rho/Q, RS
configuration reconstruction, arc statistics, and both round trips are rebuilt
without importing any project module.  Printed g, saved targets, solvers, and
file input/output are not used.  Canonical JSON is written only to stdout.
"""
from __future__ import annotations

import itertools
import json
import math
import sys
from collections import Counter

EXHAUSTIVE_MAX_ORDER = 6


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

FORMULA_REPLAY_ORDERS = (1, 2, 3, 6, 20)


def all_roots(n):
    roots = [make_root(n, "short", i) for i in range(1, n + 1)]
    roots += [make_root(n, "difference", i, j)
              for i in range(1, n + 1) for j in range(1, i)]
    roots += [make_root(n, "sum", i, j)
              for i in range(1, n + 1) for j in range(1, i)]
    require(len(roots) == n * n and len(set(roots)) == n * n, n)
    return roots


def nc_elements(n):
    return tuple(w for w in signed_permutations(n) if is_nc(w))


def reverse_index(n, i):
    require(type(n) is int and n >= 1 and type(i) is int and 1 <= i <= n, (n, i))
    return n + 1 - i


def rho_label(n, x):
    require(type(x) is int and -n <= x <= n, (n, x))
    if x == 0:
        return 0
    return x - n - 1 if x > 0 else n + 1 + x


def sigma_label(n, x):
    require(type(x) is int and -n <= x <= n, (n, x))
    if x == 0:
        return 0
    return reverse_index(n, x) if x > 0 else -reverse_index(n, -x)


def canonical_partition(blocks):
    answer = []
    for block in blocks:
        require(type(block) is frozenset or type(block) is set, block)
        require(block and 0 not in block, block)
        answer.append(tuple(sorted(block)))
    require(len({frozenset(block) for block in answer}) == len(answer), answer)
    return tuple(sorted(answer))


def cycle_partition(w):
    n = validate_w(w)
    blocks = []
    for cycle in positive_cycles(w):
        block = set(cycle)
        negative = {-x for x in block}
        if negative == block:
            blocks.append(frozenset(block))
        else:
            blocks.extend((frozenset(block), frozenset(negative)))
    partition = canonical_partition(blocks)
    require(sorted(abs(x) for block in partition for x in block)
            == sorted([i for i in range(1, n + 1) for _ in (0, 1)]), (n, w, partition))
    negatives = {frozenset(-x for x in block) for block in partition}
    for block in partition:
        require(frozenset(-x for x in block) in negatives, (w, block, partition))
    return partition


def transform_partition(n, partition, label_map):
    return canonical_partition(frozenset(label_map(n, x) for x in block)
                               for block in partition)


def augmented_blocks(partition):
    for block in partition:
        value = set(block)
        if frozenset(-x for x in block) == frozenset(block):
            value.add(0)
        yield value


def rs_openers_closers(n, partition):
    order = list(range(1, n + 1)) + [0] + list(range(-n, 0))
    position = {x: i for i, x in enumerate(order)}
    openers, closers = set(), set()
    for block in augmented_blocks(partition):
        chain = sorted(block, key=position.__getitem__)
        openers.update(x for x in chain if x > 0 and x != chain[-1])
        closers.update(x for x in chain if x > 0 and x != chain[0])
    return frozenset(openers), frozenset(closers)


def reversed_set(n, values):
    return frozenset(reverse_index(n, i) for i in values)


def triple_predicted_rs_configuration(n, w):
    op, cl, tr = opener_closer_transient(w)
    predicted_o = reversed_set(n, (cl - op) | tr)
    predicted_c = reversed_set(n, (op - cl) | tr)
    actual = rs_openers_closers(n, transform_partition(n, cycle_partition(w), rho_label))
    require(actual == (predicted_o, predicted_c), (n, w, actual, predicted_o, predicted_c))
    return actual


def athanasiadis_root(n, root):
    kind, i, j = classify(root)
    if kind == "short":
        return "short", reverse_index(n, i), 0
    a, b = sorted((reverse_index(n, i), reverse_index(n, j)))
    return ("difference" if kind == "difference" else "sum"), a, b


def athanasiadis_coordinates(n, root):
    kind, a, b = root
    if kind == "short":
        require(b == 0 and 1 <= a <= n, (n, root))
        return tuple(int(k + 1 >= a) for k in range(n))
    require(1 <= a < b <= n, (n, root))
    if kind == "difference":
        return tuple(int(a <= k + 1 < b) for k in range(n))
    require(kind == "sum", (n, root))
    return tuple(1 if a <= k + 1 < b else 2 if b <= k + 1 else 0
                 for k in range(n))


def coordinatewise_leq(left, right):
    return all(a <= b for a, b in zip(left, right))


def geometrically_noncrossing(n, partition):
    order = list(range(1, n + 1)) + list(range(-1, -n - 1, -1))
    owner = {}
    for index, block in enumerate(partition):
        for x in block:
            owner[x] = index
    for a, b, c, d in itertools.combinations(order, 4):
        if owner[a] == owner[c] and owner[b] == owner[d] and owner[a] != owner[b]:
            return False
    return True


FAMILY_REPLAY_ORDERS = (7, 8, 50)
FULL_OPENER_REPLAY_ORDERS = (1, 2, 3, 4, 5, 20, 50)


def validate_configuration(n, openers, closers):
    require(type(n) is int and n >= 1, n)
    require(type(openers) is frozenset and type(closers) is frozenset,
            (n, openers, closers))
    universe = set(range(1, n + 1))
    require(set(openers) <= universe and set(closers) <= universe, (n, openers, closers))
    for k in range(n):
        require(len(openers & set(range(1, k + 1)))
                >= len(closers & set(range(1, k + 2))),
                (n, "illegal opener-closer prefix", k, openers, closers))
    return openers, closers


def reconstruct_nn(n, openers, closers):
    openers, closers = validate_configuration(n, openers, closers)
    active = set(openers)
    parent = {x: x for x in range(-n, n + 1) if x}

    def find(x):
        while parent[x] != x:
            parent[x] = parent[parent[x]]
            x = parent[x]
        return x

    def union(a, b):
        a, b = find(a), find(b)
        if a != b:
            parent[b] = a

    positive_arcs = []
    for closer in sorted(closers):
        eligible = [opener for opener in active if opener < closer]
        require(eligible, (n, closer, "no active opener", openers, closers, active))
        opener = min(eligible)
        active.remove(opener)
        positive_arcs.append((opener, closer))
        union(opener, closer)
        union(-closer, -opener)
    remaining = sorted(active)
    require(len(remaining) == len(openers) - len(closers),
            (n, openers, closers, remaining))
    zero_opener = None
    if len(remaining) % 2:
        zero_opener = remaining.pop(0)
        union(zero_opener, -zero_opener)
    require(len(remaining) % 2 == 0, (n, remaining))
    mixed_pairs = []
    for i in range(len(remaining) // 2):
        left, right = remaining[i], remaining[-1 - i]
        require(left < right, (n, remaining, i))
        union(left, -right)
        union(right, -left)
        mixed_pairs.append((left, right))
    components = {}
    for x in parent:
        components.setdefault(find(x), set()).add(x)
    partition = canonical_partition(frozenset(block) for block in components.values())
    require(rs_openers_closers(n, partition) == (openers, closers),
            (n, "reconstructed configuration mismatch", openers, closers, partition))
    trace = {
        "openers": sorted(openers),
        "closers": sorted(closers),
        "positive_arcs": [list(pair) for pair in positive_arcs],
        "remaining_openers_after_zero_selection": remaining,
        "zero_opener": zero_opener,
        "mixed_pairs": [list(pair) for pair in mixed_pairs],
    }
    return partition, trace


def rs_nn_partition_to_antichain(n, partition):
    require(type(n) is int and n >= 1, n)
    order = list(range(1, n + 1)) + [0] + list(range(-n, 0))
    position = {x: i for i, x in enumerate(order)}
    athanasiadis_roots = set()
    for block in augmented_blocks(partition):
        chain = sorted(block, key=position.__getitem__)
        for a, b in zip(chain, chain[1:]):
            if a > 0 and b > 0:
                athanasiadis_roots.add(("difference", a, b))
            elif a > 0 and b < 0:
                require(a != -b, (n, "an unaugmented zero pair is not an NN arc", a, b))
                athanasiadis_roots.add(("sum", min(a, -b), max(a, -b)))
            elif a > 0 and b == 0:
                athanasiadis_roots.add(("short", a, 0))
    inverse_q = {athanasiadis_root(n, root): root for root in all_roots(n)}
    require(len(inverse_q) == n * n, (n, len(inverse_q)))
    require(all(root in inverse_q for root in athanasiadis_roots),
            (n, athanasiadis_roots, inverse_q))
    roots = tuple(inverse_q[root] for root in athanasiadis_roots)
    return canonical_antichain(roots) if roots else ()


def explicit_inverse_parts(w):
    n = validate_w(w)
    require(is_nc(w), (n, w, "input is not NC"))
    rs_nc = transform_partition(n, cycle_partition(w), rho_label)
    openers, closers = rs_openers_closers(n, rs_nc)
    rs_nn, trace = reconstruct_nn(n, openers, closers)
    alpha = rs_nn_partition_to_antichain(n, rs_nn)
    return alpha, rs_nc, rs_nn, trace


def explicit_inverse_from_nc(w):
    return explicit_inverse_parts(w)[0]


def block_invariants(partition):
    zero = 0
    nonzero_mixed = 0
    for block in partition:
        value = set(block)
        if value == {-x for x in value}:
            zero += 1
        elif any(x > 0 for x in value) and any(x < 0 for x in value):
            nonzero_mixed += 1
    require(zero <= 1 and nonzero_mixed % 2 == 0, partition)
    return zero, nonzero_mixed // 2


def nesting_arcs(n, partition):
    order = list(range(1, n + 1)) + [0] + list(range(-n, 0))
    position = {x: i for i, x in enumerate(order)}
    arcs = []
    for block in augmented_blocks(partition):
        chain = sorted(block, key=position.__getitem__)
        arcs.extend(zip(chain, chain[1:]))
    return tuple(arcs)


def crossing_arcs(n, partition):
    order = list(range(1, n + 1)) + [0] + list(range(-n, 0))
    position = {x: i for i, x in enumerate(order)}
    arcs = []
    for block in augmented_blocks(partition):
        chain = sorted((x for x in block if x != 0), key=position.__getitem__)
        arcs.extend(zip(chain, chain[1:]))
    return tuple(arcs)


def endpoints_related(kind, n, left, right):
    if kind == "nesting":
        order = list(range(1, n + 1)) + [0] + list(range(-n, 0))
    else:
        require(kind == "crossing", kind)
        order = list(range(1, n + 1)) + list(range(-1, -n - 1, -1))
    position = {x: i for i, x in enumerate(order)}
    a, b = left
    c, d = right
    if position[a] > position[b]:
        a, b = b, a
    if position[c] > position[d]:
        c, d = d, c
    if kind == "nesting":
        return (position[a] < position[c] < position[d] < position[b]
                or position[c] < position[a] < position[b] < position[d])
    return (position[a] < position[c] < position[b] < position[d]
            or position[c] < position[a] < position[d] < position[b])


def specially_excluded(kind, left, right):
    if kind == "crossing":
        both = all(a > 0 and b < 0 for a, b in (left, right))
    else:
        require(kind == "nesting", kind)
        both = all(a >= 0 and b <= 0 for a, b in (left, right))
    short = any(a > 0 and b < 0 and abs(b) < a for a, b in (left, right))
    return both and short


def crossings_and_nestings(n, partition):
    crossings = 0
    nestings = 0
    for left, right in itertools.combinations(crossing_arcs(n, partition), 2):
        if endpoints_related("crossing", n, left, right) and not specially_excluded(
                "crossing", left, right):
            crossings += 1
    for left, right in itertools.combinations(nesting_arcs(n, partition), 2):
        if endpoints_related("nesting", n, left, right) and not specially_excluded(
                "nesting", left, right):
            nestings += 1
    return crossings, nestings


def source_figure_five_calibration():
    partition = canonical_partition([
        frozenset({1, 2, -5}), frozenset({-1, -2, 5}),
        frozenset({3, 4, -3, -4}),
    ])
    crossings, nestings = crossings_and_nestings(5, partition)
    arcs = nesting_arcs(5, partition)
    counted = [(x, y) for x, y in itertools.combinations(arcs, 2)
               if endpoints_related("nesting", 5, x, y)
               and not specially_excluded("nesting", x, y)]
    require(((2, -5), (3, 4)) in counted, partition)
    require(((2, -5), (4, 0)) in counted, partition)
    excluded = ((5, -2), (0, -4))
    require(endpoints_related("nesting", 5, *excluded)
            and specially_excluded("nesting", *excluded), excluded)
    require(nestings == 3, (partition, crossings, nestings))
    return {
        "order": 5,
        "partition": [list(block) for block in partition],
        "nesting_arcs": [list(arc) for arc in arcs],
        "counted_nestings": nestings,
        "required_counted_pairs": [[[2, -5], [3, 4]], [[2, -5], [4, 0]]],
        "required_excluded_pair": [[5, -2], [0, -4]],
        "zero_arc_can_trigger_short_exclusion_alone": False,
        "scope": "Calibration of the displayed nesting example, not a new arbitrary-order statistic theorem.",
    }


def embedded_antichain(n):
    require(type(n) is int and n >= 7, n)
    return roots_from_triples(n, (
        ("sum", 4, 3), ("difference", 5, 1),
        ("difference", 6, 2), ("difference", 7, 3),
    ))


def embedded_permutation(n):
    require(type(n) is int and n >= 7, n)
    return (5, 3, 4, 2, 1, -7, -6) + tuple(range(8, n + 1))


def family_replay(n):
    alpha = embedded_antichain(n)
    image = mamede_map(n, alpha)
    w = product(n, image)
    require(w == embedded_permutation(n), (n, w, embedded_permutation(n)))
    recovered, rs_nc, rs_nn, trace = explicit_inverse_parts(w)
    require(recovered == alpha, (n, alpha, w, recovered))
    require(mamede_map(n, recovered) == image, (n, recovered, image))
    require(transported_area(w) == antichain_area(alpha) == 33, (n, alpha, w))
    if n == 7:
        require(trace["openers"] == [1, 2, 3, 4, 5]
                and trace["closers"] == [5, 6, 7]
                and trace["positive_arcs"] == [[1, 5], [2, 6], [3, 7]]
                and trace["remaining_openers_after_zero_selection"] == [4, 5]
                and trace["zero_opener"] is None
                and trace["mixed_pairs"] == [[4, 5]], trace)
    return {
        "order": n,
        "rank": 4,
        "w": list(w),
        "input": [root_label(root) for root in alpha],
        "forward_output": [root_label(root) for root in image],
        "recovered": [root_label(root) for root in recovered],
        "rs_nc_partition": [list(block) for block in rs_nc],
        "rs_nn_partition": [list(block) for block in rs_nn],
        "reconstruction_trace": trace,
        "roundtrip_exact": True,
        "area": 33,
        "printed_inverse_g_called": False,
        "printed_inverse_g_repaired": False,
    }


def full_opener_replay(n):
    openers = frozenset(range(1, n + 1))
    partition, trace = reconstruct_nn(n, openers, frozenset())
    alpha = rs_nn_partition_to_antichain(n, partition)
    crossings, nestings = crossings_and_nestings(n, partition)
    require(type(crossings) is int and crossings >= 0, (n, crossings))
    require(nestings == 0, (n, partition, crossings, nestings))
    require(trace["positive_arcs"] == []
            and len(trace["remaining_openers_after_zero_selection"]) == n - n % 2
            and trace["zero_opener"] == (1 if n % 2 else None), trace)
    require(len(trace["mixed_pairs"]) == n // 2, trace)
    require(rs_nn_partition_to_antichain(n, partition) == alpha, (n, alpha))
    u = product(n, alpha)
    require(transform_partition(n, cycle_partition(u), rho_label) == partition,
            (n, alpha, partition))
    return {
        "order": n,
        "remaining_parity": n % 2,
        "zero_opener": trace["zero_opener"],
        "mixed_pairs": trace["mixed_pairs"],
        "partition": [list(block) for block in partition],
        "decoded_antichain": [root_label(root) for root in alpha],
        "nestings": nestings,
        "crossings_on_nn_diagram": crossings,
    }


def verify_order(n):
    require(type(n) is int and 1 <= n <= EXHAUSTIVE_MAX_ORDER, n)
    images = set()
    total = 0
    rank_counts = []
    decoder_checks = 0
    for rank in range(n + 1):
        antichains = antichains_of_rank(n, rank)
        require(len(antichains) == choose(n, rank) ** 2, (n, rank, len(antichains)))
        rank_counts.append([rank, len(antichains)])
        for alpha in antichains:
            u = product(n, alpha)
            rho_u = transform_partition(n, cycle_partition(u), rho_label)
            require(rs_nn_partition_to_antichain(n, rho_u) == alpha,
                    (n, "RS root decoder", alpha, rho_u))
            decoder_checks += 1
            image = mamede_map(n, alpha)
            w = product(n, image)
            recovered, rs_nc, rs_nn, trace = explicit_inverse_parts(w)
            require(recovered == alpha, (n, "NN round trip", alpha, image, w, recovered))
            require(rs_nc == transform_partition(n, cycle_partition(w), rho_label),
                    (n, w, rs_nc))
            require(rs_nn == rho_u, (n, "unique NN reconstruction", alpha, rho_u, rs_nn))
            require(w not in images, (n, "duplicate forward NC image", alpha, w))
            images.add(w)
            total += 1
    all_nc = nc_elements(n)
    require(images == set(all_nc), (n, "forward image is not complete NC", len(images), len(all_nc)))
    nc_roundtrips = 0
    statistic_checks = 0
    invariant_checks = 0
    area_checks = 0
    for w in all_nc:
        alpha, rs_nc, rs_nn, trace = explicit_inverse_parts(w)
        image = mamede_map(n, alpha)
        rebuilt = product(n, image)
        require(rebuilt == w, (n, "NC round trip", w, alpha, image, rebuilt))
        nc_roundtrips += 1
        require(rs_openers_closers(n, rs_nc) == rs_openers_closers(n, rs_nn),
                (n, w, "configuration"))
        require(block_invariants(rs_nc) == block_invariants(rs_nn),
                (n, w, "zero/mixed invariants", rs_nc, rs_nn))
        invariant_checks += 1
        k = len(trace["openers"]) - len(trace["closers"])
        require(len(alpha) == reflection_length(w)
                == len(trace["closers"]) + (k + k % 2) // 2,
                (n, w, alpha, trace))
        cr_nc, ne_nc = crossings_and_nestings(n, rs_nc)
        cr_nn, ne_nn = crossings_and_nestings(n, rs_nn)
        require(cr_nc == 0 and ne_nn == 0, (n, w, cr_nc, ne_nn))
        require(ne_nc == cr_nn, (n, w, "nontrivial ne-to-cr transport", ne_nc, cr_nn))
        require(cr_nc == ne_nn, (n, w, "zero-to-zero transport"))
        statistic_checks += 1
        require(transported_area(w) == antichain_area(alpha), (n, w, alpha, "area"))
        area_checks += 1
    return {
        "order": n,
        "nn_antichains_checked": total,
        "nc_elements_checked": len(all_nc),
        "distinct_forward_nc_images": len(images),
        "full_nc_elements_matched": len(images),
        "rank_antichain_counts": rank_counts,
        "rs_root_decoder_checks": decoder_checks,
        "nn_to_nc_to_nn_roundtrips": total,
        "nc_to_nn_to_nc_roundtrips": nc_roundtrips,
        "configuration_preservation_checks": nc_roundtrips,
        "zero_block_and_nonzero_mixed_pair_checks": invariant_checks,
        "rank_configuration_formula_checks": nc_roundtrips,
        "nc_zero_crossing_checks": nc_roundtrips,
        "nn_zero_nesting_checks": nc_roundtrips,
        "nc_nesting_to_nn_crossing_checks": statistic_checks,
        "nc_crossing_to_nn_nesting_zero_checks": statistic_checks,
        "area_transport_checks": area_checks,
        "signed_permutations_scanned_for_nc": 2 ** n * math.factorial(n),
    }
def metadata() -> dict:
    return {
        "round": 183,
        "section": 189,
        "date": "2026-12-07",
        "title": "Explicit Mamede inverse by Rubey--Stump NC-to-NN reconstruction",
        "literature": [
            {
                "authors": "Martin Rubey and Christian Stump",
                "work": "Crossings and nestings in set partitions of classical types",
                "used_for": (
                    "Type C construction proof adopted in Type B Theorem 4.2: positive closers in increasing "
                    "order, first active opener for zero input crossings, central symmetry, and unique remaining "
                    "nonnesting connection; Type B Corollary 4.3 configuration uniqueness"
                ),
                "url": "https://arxiv.org/abs/0904.1097v2",
            },
            {
                "author": "Ricardo Mamede",
                "work": "A bijection between noncrossing and nonnesting partitions of types A and B",
                "used_for": "Forward map, forward NC closure, and opener/closer/transient preservation; printed g is not used",
                "url": "https://dmtcs.episciences.org/2686",
            },
            {
                "author": "Christos A. Athanasiadis",
                "work": "On noncrossing and nonnesting partitions for classical reflection groups",
                "used_for": "NN root-poset model; the Q coordinate isomorphism is the project-internal round-182 interface",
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


def reconstruction_definition() -> dict:
    return {
        "input": "A legal RS opener-closer configuration (O,C), in particular OC(rho(w)) for NC w.",
        "positive_closers": (
            "Process c in C in increasing order. Choose the least active opener o<c, add (o,c) and (-c,-o), "
            "and deactivate o. A transient c in O intersect C remains active until separately consumed or left over."
        ),
        "remaining_openers": (
            "After all positive closers, write the remaining active openers as a_1<...<a_k. If k is odd, "
            "connect a_1 to its negative through 0. On the even list b_1<...<b_2r that remains, add the "
            "centrally symmetric mixed blocks {b_i,-b_(2r+1-i)} and {b_(2r+1-i),-b_i} for i=1,...,r."
        ),
        "singletons": "Positive labels outside O union C, and their negatives, remain singleton blocks.",
        "root_decoding": (
            "On the resulting RS NN partition, positive-positive arcs give Athanasiadis difference roots, "
            "positive-negative arcs give sum roots, and positive-zero arcs give short roots. Centrally symmetric "
            "duplicates count once; Q inverse returns Mamede roots."
        ),
        "printed_inverse_g_used": False,
    }


def arbitrary_order_theorem() -> dict:
    return {
        "statement": (
            "For every n>=1, the displayed reconstruction produces the unique RS NN partition with the "
            "configuration of rho(w). Its Q inverse root antichain I(w) satisfies f(I(w))=w; conversely, "
            "I(f(alpha))=alpha for every NN antichain alpha. Thus I=f inverse without using printed g."
        ),
        "legality": (
            "The configuration prefix inequality supplies an active opener below each successive closer. "
            "First-active selection removes the least eligible opener, so used openers precede all leftovers."
        ),
        "nonnesting": (
            "Positive-positive arcs are nonnesting by first-active selection. On the leftover list, reversed "
            "pairing reverses the order of negative endpoints and is nonnesting. At odd k the least opener uses "
            "the zero block and the rest reverse-pair. This is the unique remaining connection stated in the "
            "Type B construction proof; the short-arc exclusions do not create another NN configuration because "
            "Corollary 4.3 supplies uniqueness."
        ),
        "configuration": (
            "Every positive closer receives its incoming arc, every opener receives an outgoing positive, mixed, "
            "or zero arc, and labels outside O union C stay singleton. Hence the reconstruction has exactly (O,C)."
        ),
        "inverse_proof": (
            "Mamede's forward lemma and round 182's block identity preserve the RS configuration. Therefore "
            "rho(f(I(w))) and rho(w) are NC with one configuration, so NC uniqueness gives f(I(w))=w. If w=f(alpha), "
            "then the reconstruction and rho(alpha) are NN with one configuration, so NN uniqueness gives I(w)=alpha."
        ),
        "proved_for_all_n_at_least": 1,
        "finite_enumeration_used_in_proof": False,
        "uses_printed_inverse_g": False,
        "repairs_printed_inverse_g": False,
    }


def statistic_transport() -> dict:
    return {
        "preserved": (
            "The RS opener and closer sets are preserved. Consequently their complement, the zero-block indicator "
            "delta=(|O|-|C|) mod 2, the number (|O|-|C|-delta)/2 of nonzero mixed block pairs, and the rank "
            "|C|+(|O|-|C|+delta)/2 agree on the NC and NN sides."
        ),
        "source_theorem_direction": (
            "Rubey--Stump Type B Theorem 4.2 literally states ne(pi)=cr(Phi_RS(pi)); unlike Type C, its wording "
            "does not assert a global two-way interchange for arbitrary partitions."
        ),
        "nc_to_nn_nontrivial": "For NC pi, ne_NC(pi)=cr_NN(H(pi)).",
        "nc_to_nn_complementary_zero": "For NC pi, cr_NC(pi)=0=ne_NN(H(pi)).",
        "inverse_nontrivial": (
            "For NN tau, applying the source direction to pi=H inverse(tau) gives cr_NN(tau)=ne_NC(H inverse(tau))."
        ),
        "restriction_scope": (
            "On the NC/NN restriction the two equalities may together be called an interchange, but the nontrivial "
            "content is NC nestings to NN crossings and, in the inverse direction, NN crossings to NC nestings. "
            "No unrestricted Type B two-way strengthening is claimed."
        ),
        "area": (
            "For Mamede NC w and alpha=I(w), round 178 gives area(w)=sum A(alpha_j). This is existing area "
            "transport through a newly explicit inverse, not a path statistic or area partner."
        ),
    }


def build_analysis() -> dict:
    finite = [verify_order(n) for n in range(1, EXHAUSTIVE_MAX_ORDER + 1)]
    family = [family_replay(n) for n in FAMILY_REPLAY_ORDERS]
    full_openers = [full_opener_replay(n) for n in FULL_OPENER_REPLAY_ORDERS]
    calibration = source_figure_five_calibration()
    total = sum(row["nn_antichains_checked"] for row in finite)
    require(total == 1274, total)
    require(all(row["nc_to_nn_to_nc_roundtrips"] == row["nc_elements_checked"]
                == row["nn_antichains_checked"] for row in finite), finite)
    require(all(row["nc_nesting_to_nn_crossing_checks"] == row["nc_elements_checked"]
                for row in finite), finite)
    return {
        "metadata": metadata(),
        "reconstruction_definition": reconstruction_definition(),
        "arbitrary_order_theorem": arbitrary_order_theorem(),
        "statistic_transport": statistic_transport(),
        "source_figure_calibration": calibration,
        "finite_verification": finite,
        "round_181_fixed_point_family_replays": family,
        "full_opener_formula_replays": full_openers,
        "summary": {
            "explicit_arbitrary_order_inverse_constructed": True,
            "inverse_equality_proved_for_all_n_at_least": 1,
            "printed_inverse_g_used": False,
            "printed_inverse_g_repaired": False,
            "round_181_counterexample_returned_exactly": True,
            "exhaustive_orders": list(range(1, EXHAUSTIVE_MAX_ORDER + 1)),
            "nn_antichains_checked": total,
            "nc_elements_checked_per_order_sum": total,
            "nn_to_nc_to_nn_roundtrips": total,
            "nc_to_nn_to_nc_roundtrips": total,
            "rs_root_decoder_checks": total,
            "configuration_preservation_checks": total,
            "zero_block_and_nonzero_mixed_pair_checks": total,
            "rank_configuration_formula_checks": total,
            "nc_nesting_to_nn_crossing_checks": total,
            "nc_crossing_to_nn_nesting_zero_checks": total,
            "area_transport_checks": total,
            "signed_permutations_scanned_for_nc": sum(
                row["signed_permutations_scanned_for_nc"] for row in finite),
            "fixed_point_family_replay_orders": list(FAMILY_REPLAY_ORDERS),
            "full_opener_formula_replay_orders": list(FULL_OPENER_REPLAY_ORDERS),
            "source_figure_counted_nestings": calibration["counted_nestings"],
            "saved_target_coefficients_used": False,
            "natural_area_partner_constructed": False,
            "actual_individual_second_exponent_identified": False,
            "arbitrary_order_saved_target_proved": False,
            "complete_target_decomposition_constructed": False,
            "original_problem_solved": False,
        },
        "evidence_boundary": {
            "arbitrary_order": (
                "The inverse theorem uses the symbolic reconstruction, direct configuration preservation, Mamede's "
                "forward lemma, round-182 coordinates, and Rubey--Stump uniqueness. Exhaustion through order six, "
                "family replays through order fifty, and full-opener formula replays are checks, not the proof."
            ),
            "printed_g": (
                "The new channel is an independent explicit inverse algorithm. It returns the original four-root "
                "antichain on the round-181 family but does not make the printed literal g formula well-defined and "
                "does not repair its proof."
            ),
            "statistics": (
                "The nontrivial crossing/nesting statements are restricted to NC/NN and use the source's literal "
                "ne-to-cr direction. The complementary forward equality is zero equals zero. The finite counter "
                "calibrates the displayed five-order nesting example and checks every NC object through order six."
            ),
            "original_problem": (
                "No path statistic, natural area partner, individual second exponent, saved-target decomposition, "
                "or q,t symmetry mechanism is constructed. The original problem remains unsolved."
            ),
        },
    }




def main():
    sys.stdout.buffer.write(canonical_bytes(build_analysis()))


if __name__ == "__main__":
    main()
