#!/usr/bin/env python3
"""Round 182 independent standard-library verifier with no file I/O.

Euclidean root vectors, the forward Mamede recursion, signed cycles, coordinate
changes, and Rubey--Stump configurations are reconstructed without importing
any project module.  No inverse map, saved target, solver, or file input/output
is used.  Canonical JSON is written only to stdout.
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


def coordinate_formula_replay(n):
    m_nn = list(range(-n, 0)) + [0] + list(range(1, n + 1))
    rs_nn = list(range(1, n + 1)) + [0] + list(range(-n, 0))
    require([rho_label(n, x) for x in m_nn] == rs_nn, n)
    m_nc = list(range(-1, -n - 1, -1)) + list(range(1, n + 1))
    rs_nc = list(range(1, n + 1)) + list(range(-1, -n - 1, -1))
    require([sigma_label(n, x) for x in m_nc] == list(reversed(rs_nc)), n)
    roots = all_roots(n)
    images = {root: athanasiadis_root(n, root) for root in roots}
    require(len(set(images.values())) == len(roots), n)
    source_coordinates = {root: coordinates(root) for root in roots}
    target_coordinates = {root: athanasiadis_coordinates(n, images[root]) for root in roots}
    pairs = 0
    for left in roots:
        for right in roots:
            require(coordinatewise_leq(source_coordinates[left], source_coordinates[right])
                    == coordinatewise_leq(target_coordinates[left], target_coordinates[right]),
                    (n, left, right))
            pairs += 1
    return {"order": n, "positive_roots": len(roots),
            "root_order_pairs_checked": pairs,
            "nn_order_sent_to_rs_order": True,
            "nc_order_sent_to_reversed_rs_order": True}


def verify_order(n):
    require(type(n) is int and 1 <= n <= EXHAUSTIVE_MAX_ORDER, n)
    nn_by_key = {}
    pending = []
    images = set()
    naive_mismatches = 0
    rank_counts = []
    triple_checks = 0
    rho_sigma_checks = 0
    for rank in range(n + 1):
        antichains = antichains_of_rank(n, rank)
        require(len(antichains) == choose(n, rank) ** 2, (n, rank, len(antichains)))
        rank_counts.append([rank, len(antichains)])
        for alpha in antichains:
            u = product(n, alpha)
            image = mamede_map(n, alpha)
            v = product(n, image)
            require(is_nc(v) and reflection_length(v) == rank, (n, alpha, image, v))
            require(opener_closer_transient(u) == opener_closer_transient(v), (n, alpha, v))
            triple_checks += 1
            partition_u = cycle_partition(u)
            partition_v = cycle_partition(v)
            rho_u = transform_partition(n, partition_u, rho_label)
            rho_v = transform_partition(n, partition_v, rho_label)
            require(rho_u == transform_partition(n, partition_u, sigma_label), (n, u))
            require(rho_v == transform_partition(n, partition_v, sigma_label), (n, v))
            rho_sigma_checks += 2
            key_u = triple_predicted_rs_configuration(n, u)
            key_v = triple_predicted_rs_configuration(n, v)
            require(key_u == key_v, (n, alpha, key_u, key_v))
            transformed_roots = tuple(athanasiadis_root(n, root) for root in alpha)
            for left, right in itertools.combinations(transformed_roots, 2):
                a = athanasiadis_coordinates(n, left)
                b = athanasiadis_coordinates(n, right)
                require(not coordinatewise_leq(a, b) and not coordinatewise_leq(b, a),
                        (n, alpha, left, right))
            require(geometrically_noncrossing(n, rho_v), (n, alpha, v, rho_v))
            require(key_u not in nn_by_key, (n, "duplicate NN configuration", key_u))
            nn_by_key[key_u] = rho_u
            pending.append((alpha, key_u, rho_v, v))
            naive_mismatches += (rs_openers_closers(n, partition_u)
                                 != rs_openers_closers(n, partition_v))
            images.add(v)
    all_nc = nc_elements(n)
    require(len(all_nc) == choose(2 * n, n), (n, len(all_nc)))
    nc_by_key = {}
    for w in all_nc:
        partition = cycle_partition(w)
        transformed = transform_partition(n, partition, rho_label)
        require(transformed == transform_partition(n, partition, sigma_label), (n, w))
        require(geometrically_noncrossing(n, transformed), (n, w, transformed))
        key = triple_predicted_rs_configuration(n, w)
        require(key not in nc_by_key, (n, "duplicate NC configuration", key))
        nc_by_key[key] = transformed
        rho_sigma_checks += 1
    require(set(nn_by_key) == set(nc_by_key), (n, "NN/NC configuration sets differ"))
    for alpha, key, rho_v, v in pending:
        require(nc_by_key[key] == rho_v, (n, alpha, "RS unique NC mismatch"))
    require(images == set(all_nc), (n, "incomplete forward NC image"))
    total = len(pending)
    return {
        "order": n,
        "nn_antichains_checked": total,
        "nc_elements_checked": len(all_nc),
        "distinct_forward_nc_images": len(images),
        "full_nc_elements_matched": len(images),
        "rank_antichain_counts": rank_counts,
        "mamede_forward_triple_checks": triple_checks,
        "block_statistic_identity_checks": 2 * total + len(all_nc),
        "rho_sigma_partition_identifications": rho_sigma_checks,
        "standard_nn_root_antichain_checks": total,
        "standard_nc_geometry_checks": total + len(all_nc),
        "unique_nn_configurations": len(nn_by_key),
        "unique_nc_configurations": len(nc_by_key),
        "conjugated_rubey_stump_map_matches": total,
        "naive_untransformed_configuration_mismatches": naive_mismatches,
        "signed_permutations_scanned_for_nc": 2 ** n * math.factorial(n),
    }


def literal_coordinate_warning():
    n = 3
    alpha = roots_from_triples(n, (("short", 2, 0), ("difference", 3, 1)))
    u = product(n, alpha)
    image = mamede_map(n, alpha)
    v = product(n, image)
    naive_u = rs_openers_closers(n, cycle_partition(u))
    naive_v = rs_openers_closers(n, cycle_partition(v))
    rho_u = rs_openers_closers(n, transform_partition(n, cycle_partition(u), rho_label))
    rho_v = rs_openers_closers(n, transform_partition(n, cycle_partition(v), rho_label))
    require(u == (3, -2, 1) and v == (2, 1, -3), (u, v))
    require(naive_u == (frozenset({1, 2}), frozenset({3})), naive_u)
    require(naive_v == (frozenset({1, 3}), frozenset({2})), naive_v)
    require(rho_u == rho_v == naive_u, (rho_u, rho_v, naive_u))
    return {
        "order": 3,
        "input": [root_label(root) for root in alpha],
        "input_signed_permutation": list(u),
        "forward_output": [root_label(root) for root in image],
        "output_signed_permutation": list(v),
        "identity_labels_input_rs_configuration": [sorted(naive_u[0]), sorted(naive_u[1])],
        "identity_labels_output_rs_configuration": [sorted(naive_v[0]), sorted(naive_v[1])],
        "conjugated_input_rs_configuration": [sorted(rho_u[0]), sorted(rho_u[1])],
        "conjugated_output_rs_configuration": [sorted(rho_v[0]), sorted(rho_v[1])],
        "identity_labels_preserve_rs_configuration": False,
        "conjugated_labels_preserve_rs_configuration": True,
        "literature_coincidence_claim_refuted": False,
        "scope": (
            "This example rejects only the naive identification with identical signed-cycle labels. "
            "It is not a counterexample to the proved rho-conjugated coincidence or to Mamede's map."
        ),
    }



def metadata() -> dict:
    return {
        "round": 182,
        "section": 188,
        "date": "2026-12-07",
        "title": "Mamede bijectivity and Rubey--Stump coincidence by uniqueness",
        "literature": [
            {
                "author": "Ricardo Mamede",
                "work": "A bijection between noncrossing and nonnesting partitions of types A and B",
                "used_for": "2009 Lemma B: forward NC closure and triple preservation; Theorem 3.4 is not used for bijectivity",
                "url": "https://dmtcs.episciences.org/2686",
            },
            {
                "author": "Ricardo Mamede",
                "work": "A bijection between noncrossing and nonnesting partitions of types A, B and C",
                "used_for": "2011 Lemma 4.9 and the closing comparison with Rubey--Stump; the printed g in Theorem 4.12 is bypassed",
                "url": "https://cdm.ucalgary.ca/article/view/62092/46719",
            },
            {
                "authors": "Martin Rubey and Christian Stump",
                "work": "Crossings and nestings in set partitions of classical types",
                "used_for": "Type B Theorem 4.2 and Corollary 4.3: configuration preservation, existence, and uniqueness",
                "url": "https://arxiv.org/abs/0904.1097v2",
            },
            {
                "author": "Christos A. Athanasiadis",
                "work": "On noncrossing and nonnesting partitions for classical reflection groups",
                "used_for": "Root-poset antichains and their type B nonnesting partition model",
                "url": "https://www.combinatorics.org/ojs/index.php/eljc/article/view/v5i1r42",
            },
        ],
        "target_file_read": False,
        "saved_target_compared": False,
        "solver_used": False,
        "printed_inverse_g_called": False,
        "inverse_repair_constructed": False,
        "third_party_full_text_added_to_repository": False,
        "github_uploaded": False,
        "old_formal_witnesses_modified": False,
    }

def coordinate_interface() -> dict:
    return {
        "R": "R(i)=n+1-i",
        "rho": "rho(i)=-R(i), rho(-i)=R(i), rho(0)=0",
        "Q": "Q(e_i)=e_R(i); on signed labels Q(i)=R(i), Q(-i)=-R(i)",
        "partition_identity": "rho(pi)=Q(pi) for every centrally symmetric B-partition pi",
        "root_poset_isomorphism": (
            "Q sends Mamede's simple roots r_1=e_1 and r_i=e_i-e_(i-1) to Athanasiadis's simple "
            "roots e_n and e_R(i)-e_R(i-1)=e_R(i)-e_(R(i)+1), respectively."
        ),
        "nn_order": (
            "rho sends -n,...,-1,0,1,...,n to 1,...,n,0,-n,...,-1."
        ),
        "nc_order": (
            "Q sends -1,-2,...,-n,1,...,n to the reverse of 1,...,n,-1,-2,...,-n; reflection "
            "preserves circular noncrossing."
        ),
        "triple_to_rs_configuration": {
            "openers": "R((cl_M minus op_M) union tr_M)",
            "closers": "R((op_M minus cl_M) union tr_M)",
            "proof": (
                "For a pure positive block, reversal interchanges endpoint roles and interiors remain "
                "transient. For a nonzero mixed pair, the two excluded positive minima after rho are "
                "the two Mamede mixed closers. For a zero block, the unique excluded minimum is the "
                "largest absolute index, again its Mamede closer. Singletons lie in op_M intersect "
                "cl_M and disappear from both RS sets."
            ),
        },
    }

def arbitrary_order_theorem() -> dict:
    return {
        "statement": (
            "For every n>=1, Mamede's forward map f:NN(B_n)->NC(B_n) is bijective. After applying "
            "rho to the associated partitions on both sides, it coincides with the Rubey--Stump "
            "nonnesting-to-noncrossing bijection preserving openers and closers."
        ),
        "forward_premise": (
            "Mamede Lemma B (2009), independently Lemma 4.9 (2011), proves f(alpha) is NC and "
            "preserves (op_M,tr_M,cl_M). This premise does not invoke g."
        ),
        "configuration_preservation": (
            "The block-wise coordinate identity converts equality of Mamede triples into equality of "
            "Rubey--Stump opener-closer configurations after rho."
        ),
        "uniqueness_premise": (
            "Rubey--Stump Corollary 4.3 gives, for every legal configuration, a unique type B NC "
            "partition and a unique type B NN partition with that configuration."
        ),
        "injectivity": (
            "If f(alpha)=f(beta), triple preservation gives the inputs the same triple; hence rho(alpha) "
            "and rho(beta) are RS nonnesting partitions with one configuration, so uniqueness gives alpha=beta."
        ),
        "surjectivity": (
            "Given w in NC, choose the unique RS nonnesting partition with the configuration of rho(w), "
            "write it as rho(alpha), and apply f. Then rho(f(alpha)) and rho(w) are NC partitions with one "
            "configuration; NC uniqueness gives f(alpha)=w."
        ),
        "coincidence": (
            "The same two uniqueness statements identify rho composed with f composed with rho inverse "
            "with the restriction of the Rubey--Stump bijection to nonnesting partitions."
        ),
        "uses_printed_inverse_g": False,
        "repairs_printed_inverse_g": False,
        "proved_for_all_n_at_least": 1,
        "finite_enumeration_used_in_proof": False,
    }

def build_analysis() -> dict:
    finite = [verify_order(n) for n in range(1, EXHAUSTIVE_MAX_ORDER + 1)]
    formulas = [coordinate_formula_replay(n) for n in FORMULA_REPLAY_ORDERS]
    warning = literal_coordinate_warning()
    total = sum(row["nn_antichains_checked"] for row in finite)
    require(total == 1274, total)
    require(sum(row["conjugated_rubey_stump_map_matches"] for row in finite) == total, finite)
    require(all(row["unique_nn_configurations"] == row["nn_antichains_checked"]
                == row["unique_nc_configurations"] == row["nc_elements_checked"]
                for row in finite), finite)
    require(finite[2]["naive_untransformed_configuration_mismatches"] == 2, finite[2])
    return {
        "metadata": metadata(),
        "coordinate_interface": coordinate_interface(),
        "arbitrary_order_theorem": arbitrary_order_theorem(),
        "literal_coordinate_warning": warning,
        "finite_verification": finite,
        "coordinate_formula_replays": formulas,
        "summary": {
            "independent_arbitrary_order_bijection_proved": True,
            "rubey_stump_coincidence_proved_after_rho_conjugation": True,
            "identity_signed_label_identification_valid": False,
            "printed_inverse_g_used": False,
            "printed_inverse_g_repaired": False,
            "round_181_source_inverse_counterexample_remains_valid": True,
            "exhaustive_orders": list(range(1, EXHAUSTIVE_MAX_ORDER + 1)),
            "nn_antichains_checked": total,
            "nc_elements_checked_per_order_sum": total,
            "unique_configuration_bijections_checked": total,
            "conjugated_rubey_stump_map_matches": total,
            "naive_untransformed_configuration_mismatches": sum(
                row["naive_untransformed_configuration_mismatches"] for row in finite),
            "coordinate_formula_replay_orders": list(FORMULA_REPLAY_ORDERS),
            "root_order_pairs_checked": sum(row["root_order_pairs_checked"] for row in formulas),
            "round_178_area_formula_changed": False,
            "round_178_area_proof_needs_global_bijectivity": False,
            "saved_target_coefficients_used": False,
            "natural_area_partner_constructed": False,
            "actual_individual_second_exponent_identified": False,
            "arbitrary_order_saved_target_proved": False,
            "complete_target_decomposition_constructed": False,
            "original_problem_solved": False,
        },
        "evidence_boundary": {
            "arbitrary_order": (
                "The theorem follows from symbolic coordinate and block identities, Mamede's independent "
                "forward lemma, and Rubey--Stump existence/uniqueness. Exhaustion through order six and "
                "formula replays through order twenty are checks, not the proof."
            ),
            "inverse_gap": (
                "Round 181's legal NC input and formal nonroot 2e4 remain a counterexample to the printed "
                "inverse construction's antichain assertion. The present result proves bijectivity by a "
                "different route and neither repairs nor reinstates that printed argument."
            ),
            "area_dependency": (
                "Round 178 uses only forward NC closure and triple preservation to identify the common block "
                "functional on each input. Its per-input area equality never required global injectivity, "
                "surjectivity, or g. The new independent bijection strengthens global coverage without changing "
                "that area proof or constructing an area partner."
            ),
            "coordinate_scope": (
                "Coincidence is asserted after the explicit rho/Q identification of root and partition "
                "conventions. Untransformed signed-cycle labels are a different interface and already fail the "
                "configuration check at order three; this diagnostic does not refute either literature map."
            ),
            "literature_scope": (
                "Rubey--Stump supply an independent construction and uniqueness theorem. The project-internal "
                "contribution is the explicit coordinate conversion, its block-wise statistic identity, and the "
                "resulting dependency repair; no new priority is claimed for the original constructions."
            ),
            "original_problem_solved": False,
        },
    }

def main():
    sys.stdout.buffer.write(canonical_bytes(build_analysis()))


if __name__ == "__main__":
    main()
