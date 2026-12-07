#!/usr/bin/env python3
"""Round 177: arbitrary-order rank-three Mamede area transport.

The ordinary intersection in Mamede's Definition 2 uses the underlying support
of the left root, including simple roots below double roots.  D-intersection is
the separate operation using D_alpha.  With that interface restored, the
rank-three forward map agrees with the independently constructed inverse.

The arbitrary-order proof uses positive-cycle area and the inverse map's
index-repairing identity.  Finite checks are evidence, not the proof.  No saved
q,t target, partner candidate, or second-exponent construction is consulted.
"""
from __future__ import annotations

import argparse
import hashlib
import json
import math
import sys
from collections import Counter
from pathlib import Path

from typeb.transport import kreweras_dual_area as kd
from typeb.transport import mamede_rank_one_area as rank1
from typeb.transport import mamede_rank_two_area as rank2
from typeb.transport import simion_diagonal_boolean_area as sd

ROOT = Path(__file__).resolve().parents[3]
DEFAULT_WITNESS = ROOT / "见证" / "运输" / "mamede-rank-three-area.json"
EXHAUSTIVE_MAX_ORDER = 7
FULL_NC_MAX_ORDER = 6
PAIR_REGRESSION_MAX_ORDER = 7
COUNT_FORMULA_MAX_ORDER = 50

Root = rank1.Root
Antichain = tuple[Root, ...]


class VerificationError(ValueError):
    """A rank-three map, inverse, area, regression, or witness check failed."""


def require(condition: bool, message: object) -> None:
    if not condition:
        raise VerificationError(message)


def canonical_bytes(value: object) -> bytes:
    return (json.dumps(value, ensure_ascii=False, sort_keys=True,
                       separators=(",", ":")) + "\n").encode("utf-8")


def choose(n: int, k: int) -> int:
    return math.comb(n, k) if 0 <= k <= n else 0


def support_interval(root: Root) -> tuple[int, int]:
    kind, i, j = root
    return (1, i) if kind in {"short", "sum"} else (j + 1, i)


def support(root: Root) -> frozenset[int]:
    first, last = support_interval(root)
    return frozenset(range(first, last + 1))


def first_index(root: Root) -> int:
    return support_interval(root)[0]


def last_index(root: Root) -> int:
    return root[1]


def last_double_index(root: Root) -> int:
    require(root[0] == "sum", root)
    return root[2]


def interval_root(first: int, last: int) -> Root:
    require(1 <= first <= last, (first, last))
    return ("short", last, 0) if first == 1 else ("difference", last, first - 1)


def interval_from_indices(indices) -> Root:
    values = set(indices)
    require(values, "empty root support")
    first, last = min(values), max(values)
    require(values == set(range(first, last + 1)), indices)
    return interval_root(first, last)


def sum_root(last_double: int, last: int) -> Root:
    require(1 <= last_double < last, (last_double, last))
    return ("sum", last, last_double)


def canonical_antichain(n: int, antichain) -> Antichain:
    rank1.validate_order(n)
    require(type(antichain) is tuple and antichain, antichain)
    for root in antichain:
        rank1.validate_root(n, root)
    require(len(set(antichain)) == len(antichain), (n, "repeated root", antichain))
    answer = tuple(sorted(antichain, key=last_index))
    require(all(last_index(a) < last_index(b) for a, b in zip(answer, answer[1:])),
            (n, "last indices are not strictly increasing", antichain))
    for i, a in enumerate(answer):
        for b in answer[i + 1:]:
            require(not rank1.root_leq(n, a, b) and not rank1.root_leq(n, b, a),
                    (n, "not an antichain", a, b))
    return answer


def antichains_of_rank(n: int, rank: int) -> list[Antichain]:
    """Lemma 2.2 parametrization; no forward map is used to generate inputs."""
    rank1.validate_order(n)
    require(type(rank) is int and 0 <= rank <= n, rank)
    sums = [(t, last) for last in range(2, n + 1) for t in range(1, last)]
    plain = [(first, last) for last in range(1, n + 1)
             for first in range(1, last + 1)]

    def sum_sequences(size: int):
        def visit(chosen, start):
            if len(chosen) == size:
                yield tuple(chosen)
                return
            for index in range(start, len(sums)):
                t, last = sums[index]
                if chosen and not (last > chosen[-1][1] and t < chosen[-1][0]):
                    continue
                yield from visit(chosen + [(t, last)], index + 1)
        if size == 0:
            yield ()
        else:
            yield from visit([], 0)

    def plain_sequences(size: int, minimum_last: int):
        def visit(chosen, start):
            if len(chosen) == size:
                yield tuple(chosen)
                return
            for index in range(start, len(plain)):
                first, last = plain[index]
                if last < minimum_last:
                    continue
                if chosen and not (last > chosen[-1][1] and first > chosen[-1][0]):
                    continue
                yield from visit(chosen + [(first, last)], index + 1)
        if size == 0:
            yield ()
        else:
            yield from visit([], 0)

    answer = []
    for double_count in range(rank + 1):
        for sums_chosen in sum_sequences(double_count):
            minimum_last = sums_chosen[-1][1] + 1 if sums_chosen else 1
            for plain_chosen in plain_sequences(rank - double_count, minimum_last):
                candidate = tuple(sum_root(t, last) for t, last in sums_chosen)
                candidate += tuple(interval_root(first, last) for first, last in plain_chosen)
                answer.append(canonical_antichain(n, candidate) if candidate else ())
    require(len(answer) == choose(n, rank) ** 2, (n, rank, len(answer)))
    require(len(set(answer)) == len(answer), (n, rank, "duplicate generated antichain"))
    return answer


def connected_components(n: int, antichain) -> list[Antichain]:
    alpha = canonical_antichain(n, antichain)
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


def ordinary_intersection(left: Root, right: Root) -> Root:
    """Definition 2: underlying support on the left, not coefficient-one support."""
    return interval_from_indices(set(support(left)) & set(support(right)))


def d_intersection(left: Root, right: Root) -> Root:
    require(left[0] == "sum" and right[0] != "sum", (left, right))
    doubles = set(range(2, last_double_index(left) + 1))
    return interval_from_indices(doubles & set(support(right)))


def product_roots(n: int, roots) -> tuple[int, ...]:
    result = kd.identity(n)
    for root in roots:
        result = kd.compose(result, rank1.reflection(n, root))
    return result


def mamede_general(n: int, antichain) -> Antichain:
    """Definition 3, with coefficient-aware links and underlying-support intersection."""
    alpha = canonical_antichain(n, antichain)
    if len(alpha) == 1:
        return alpha
    components = connected_components(n, alpha)
    if len(components) > 1:
        return tuple(root for component in components
                     for root in mamede_general(n, component))
    m = len(alpha)
    if all(root[0] != "sum" for root in alpha):
        union = interval_from_indices(set().union(*(set(support(root)) for root in alpha)))
        intersections = tuple(ordinary_intersection(alpha[k - 1], alpha[k])
                              for k in range(1, m))
        return (union,) + mamede_general(n, intersections)

    ell = max(i for i, root in enumerate(alpha) if root[0] == "sum") + 1
    require(all(root[0] == "sum" for root in alpha[:ell]), (n, alpha))
    require(all(root[0] != "sum" for root in alpha[ell:]), (n, alpha))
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
            if first != 1 and any(rank1.simple_coordinates(n, alpha[left])[first - 1] == 2
                                  for left in remaining_d):
                candidates.append(right)
        if not candidates:
            break
        right = max(candidates)
        first = first_index(alpha[right])
        left = max(left for left in remaining_d
                   if rank1.simple_coordinates(n, alpha[left])[first - 1] == 2)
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
            possible = [left for left in range(right) if left not in upper_left
                        and first in support(alpha[left])]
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
    require(len(indices) == len(set(indices)), (n, alpha, "duplicate T index", indices))
    indices.sort()
    require((len(indices) % 2 == 1) == (first_index(alpha[ell]) == 1),
            (n, alpha, "T parity", indices, lower_links, upper_links))
    pi = []
    for _ in range(ell):
        low, high = indices[0], indices[-1]
        indices = indices[1:-1]
        pi.append(sum_root(low, high))
    pi0 = [interval_root(1, indices[0])] if indices else []
    theta_lower = [d_intersection(alpha[left], alpha[right])
                   for left, right in sorted(lower_links, reverse=True)]
    theta_upper = [ordinary_intersection(alpha[left], alpha[right])
                   for left, right in sorted(upper_links, key=lambda pair: pair[1])]
    tail = mamede_general(n, tuple(theta_upper)) if theta_upper else ()
    answer = tuple(pi + pi0 + theta_lower) + tail
    require(len(answer) == m, (n, alpha, answer, lower_links, upper_links))
    return answer


def mamede_rank_three(n: int, antichain) -> Antichain:
    alpha = canonical_antichain(n, antichain)
    require(len(alpha) == 3, (n, alpha))
    return mamede_general(n, alpha)


def positive_cycles(w: tuple[int, ...]) -> list[list[int]]:
    n = kd.validate_signed_permutation(w)
    seen = set()
    cycles = []
    for start in range(1, n + 1):
        if start in seen:
            continue
        cycle = [start]
        value = kd.apply_signed(w, start)
        while value != start:
            cycle.append(value)
            value = kd.apply_signed(w, value)
            require(len(cycle) <= 2 * n, (w, start, cycle))
        for entry in cycle:
            seen.add(abs(entry))
        cycles.append(cycle)
    return cycles


def transposition_root(a: int, b: int) -> Root:
    if a < 0 and b < 0:
        a, b = -a, -b
    if a > 0 and b < 0:
        x, y = a, -b
        return ("short", x, 0) if x == y else sum_root(min(x, y), max(x, y))
    require(a > 0 and b > 0 and a != b, (a, b))
    return ("difference", max(a, b), min(a, b))


def cycle_roots(cycle: list[int]) -> list[Root]:
    if len(cycle) == 1:
        require(cycle[0] > 0, cycle)
        return []
    positive_prefix = 0
    while positive_prefix < len(cycle) and cycle[positive_prefix] > 0:
        positive_prefix += 1
    require(positive_prefix >= 1, cycle)
    zero = -cycle[0] in cycle
    if positive_prefix == len(cycle):
        pairs = list(zip(cycle, cycle[1:]))
    elif zero:
        # A zero cycle is self-paired.  The negative-negative arcs are the same
        # paired transpositions as the positive-positive arcs, not new roots.
        pairs = [(cycle[0], cycle[positive_prefix])]
        pairs += list(zip(cycle[:positive_prefix], cycle[1:positive_prefix]))
    else:
        pairs = [(cycle[0], cycle[positive_prefix])]
        pairs += list(zip(cycle[:positive_prefix], cycle[1:positive_prefix]))
        pairs += list(zip(cycle[positive_prefix:], cycle[positive_prefix + 1:]))
    return [transposition_root(a, b) for a, b in pairs]


def canonical_nc_roots(w: tuple[int, ...]) -> Antichain:
    """Positive-cycle reflection sequence used by Mamede's inverse construction."""
    n = kd.validate_signed_permutation(w)
    require(kd.is_noncrossing(w), (n, w, "not NC"))
    mixed = []
    positive = []
    for cycle in positive_cycles(w):
        for root in cycle_roots(cycle):
            (mixed if root[0] in {"sum", "short"} else positive).append(root)

    def least_positive(root: Root) -> int:
        vector = rank1.root_vector(n, root)
        return min(i + 1 for i, value in enumerate(vector) if value != 0)

    mixed.sort(key=least_positive)
    positive.sort(key=least_positive)
    roots = tuple(mixed + positive)
    require(product_roots(n, roots) == w, (n, w, roots, product_roots(n, roots)))
    return roots


def root_sequence_components(n: int, roots) -> list[Antichain]:
    require(type(roots) is tuple and roots, (n, roots))
    for root in roots:
        rank1.validate_root(n, root)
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


def inverse_component(n: int, roots) -> Antichain:
    """Theorem 3.4's g on one connected positive-cycle root sequence."""
    k = len(roots)
    gamma_d = [root for root in roots if root[0] == "sum"]
    gamma = [root for root in roots if root[0] != "sum"]
    require(tuple(gamma_d + gamma) == tuple(roots), (n, "double-root prefix", roots))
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
            require(contained, (n, roots, alpha_i))
            selected = contained[-1]
            gamma_prime.append(selected)
            gamma_d_prime.append(alpha_j)
            gamma_bar.remove(selected)
        else:
            gamma_bar.pop(0)

    descending_t = sorted(
        [last_double_index(root) for root in gamma_d if root not in gamma_d_prime]
        + [last_index(root) for root in gamma_prime], reverse=True)
    require(len(descending_t) == len(gamma_d), (n, roots, descending_t))
    firsts = sorted(first_index(root) for root in gamma)
    lasts = sorted([last_index(root) for root in gamma if root not in gamma_prime]
                   + [last_index(root) for root in gamma_d]
                   + [last_double_index(root) for root in gamma_d_prime])
    require(len(firsts) == len(gamma) and len(lasts) == k,
            (n, roots, firsts, lasts, gamma_prime, gamma_d_prime))
    answer = [sum_root(descending_t[i], lasts[i]) for i in range(len(gamma_d))]
    answer += [interval_root(firsts[i], lasts[len(gamma_d) + i])
               for i in range(len(gamma))]
    return tuple(answer)


def mamede_inverse_from_nc(w: tuple[int, ...]) -> Antichain:
    n = kd.validate_signed_permutation(w)
    roots = canonical_nc_roots(w)
    if not roots:
        require(w == kd.identity(n), (n, w))
        return ()
    components = root_sequence_components(n, roots)
    answer = tuple(root for component in components
                   for root in inverse_component(n, component))
    require(len(answer) == len(roots), (n, w, roots, answer))
    if answer:
        answer = canonical_antichain(n, answer)
    return answer


def inverse_rank_three(w: tuple[int, ...]) -> Antichain:
    n = kd.validate_signed_permutation(w)
    require(kd.is_noncrossing(w) and kd.reflection_length(w) == 3, (n, w))
    answer = mamede_inverse_from_nc(w)
    require(len(answer) == 3, (n, w, answer))
    return answer


def opener_closer_transient(w: tuple[int, ...]):
    n = kd.validate_signed_permutation(w)
    openers = set()
    closers = set()
    seen = set()
    for start in range(1, n + 1):
        if start in seen:
            continue
        block = {start}
        value = kd.apply_signed(w, start)
        while value != start:
            block.add(value)
            value = kd.apply_signed(w, value)
        for entry in block:
            seen.add(abs(entry))
        if all(entry > 0 for entry in block):
            openers.add(min(block))
            closers.add(max(block))
        else:
            require(any(entry > 0 for entry in block) and any(entry < 0 for entry in block),
                    (n, w, block))
            closers.add(abs(min(block)))
            closers.add(abs(max(block)))
    transients = set(range(1, n + 1)) - openers - closers
    return frozenset(openers), frozenset(closers), frozenset(transients)


def diagram_area(w: tuple[int, ...]) -> int:
    openers, closers, transients = opener_closer_transient(w)
    return (2 * (sum(closers) - sum(openers))
            - len(transients) - len(closers - openers))


def antichain_area(antichain) -> int:
    return sum(rank1.area_formula(root) for root in antichain)


def height_area(antichain) -> int:
    return (2 * sum(rank1.height(root) for root in antichain)
            - len(antichain) - sum(root[0] == "sum" for root in antichain))


def rows(counter: Counter) -> list[list]:
    return [[key, counter[key]] for key in sorted(counter)]


def verify_order(n: int) -> dict:
    require(type(n) is int and 3 <= n <= EXHAUSTIVE_MAX_ORDER, n)
    images = set()
    areas = Counter()
    sum_root_counts = Counter()
    double_prefix_counts = Counter()
    antichains = antichains_of_rank(n, 3)
    for alpha in antichains:
        image = mamede_rank_three(n, alpha)
        require(len(image) == 3, (n, alpha, image))
        for root in image:
            rank1.validate_root(n, root)
        w = product_roots(n, image)
        direct = rank1.transported_area(w)
        compact = sd.compact_area(w)
        expected = antichain_area(alpha)
        require(direct == compact == expected == antichain_area(image) == height_area(alpha),
                (n, alpha, image, w, direct, compact, expected,
                 antichain_area(image), height_area(alpha)))
        require(kd.reflection_length(w) == 3 and kd.is_noncrossing(w),
                (n, alpha, image, w, "not rank-three NC"))
        require(inverse_rank_three(w) == alpha, (n, alpha, image, w, inverse_rank_three(w)))
        require(diagram_area(w) == direct, (n, alpha, w, diagram_area(w), direct))
        require(w not in images, (n, alpha, w, "duplicate NC image"))
        images.add(w)
        areas[direct] += 1
        sum_root_counts[sum(root[0] == "sum" for root in alpha)] += 1
        double_prefix_counts[sum(root[0] == "sum" for root in image)] += 1

    expected_count = choose(n, 3) ** 2
    require(len(antichains) == len(images) == expected_count,
            (n, len(antichains), len(images), expected_count))
    signed_scanned = 0
    nc_scanned = 0
    full_rank_three = 0
    if n <= FULL_NC_MAX_ORDER:
        all_nc = kd.nc_elements(n)
        rank_three = {w for w in all_nc if kd.reflection_length(w) == 3}
        require(rank_three == images, (n, "full rank-three NC mismatch", rank_three ^ images))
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


def verify_pair_regression() -> dict:
    checked = 0
    for n in range(2, PAIR_REGRESSION_MAX_ORDER + 1):
        for pair in antichains_of_rank(n, 2):
            general = mamede_general(n, pair)
            explicit, branch = rank2.mamede_pair(n, pair)
            require(general == explicit, (n, pair, general, explicit, branch))
            checked += 1
    require(checked == 812, checked)
    return {
        "order_range": [2, PAIR_REGRESSION_MAX_ORDER],
        "rank_two_antichains_checked": checked,
        "old_formal_witness_modified": False,
        "result": "The corrected general map reproduces every round-176 endpoint-table image.",
    }


def verify_count_formula_replay() -> dict:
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


def interface_regressions() -> dict:
    first = (("sum", 4, 3), ("difference", 5, 1), ("difference", 6, 2))
    second = (("sum", 4, 3), ("difference", 5, 2), ("difference", 6, 3))
    expected_w = ((4, 3, 2, 1, -6, -5), (1, 3, 4, 2, -6, -5))
    records = []
    for alpha, expected in zip((first, second), expected_w):
        image = mamede_rank_three(6, alpha)
        w = product_roots(6, image)
        require(w == expected and inverse_rank_three(w) == alpha, (alpha, image, w))
        require(rank1.transported_area(w) == antichain_area(alpha), (alpha, w))
        records.append({
            "input": [rank1.root_label(root) for root in alpha],
            "output_reflections": [rank1.root_label(root) for root in image],
            "w": list(w),
            "input_singleton_area_sum": antichain_area(alpha),
            "output_area": rank1.transported_area(w),
        })
    require(records[0]["w"] != records[1]["w"], records)
    require(ordinary_intersection(("sum", 4, 3), ("difference", 5, 1))
            == ("difference", 4, 1), "underlying-support intersection regression")
    return {
        "order": 6,
        "ordinary_intersection_rule": (
            "(e4+e3) cap (e5-e1) = e4-e1; using coefficient-one support would wrongly give e4-e3"
        ),
        "old_provisional_collision_was_not_a_counterexample": True,
        "records": records,
    }


def published_example_regression() -> dict:
    alpha = (
        ("sum", 5, 4), ("sum", 6, 2), ("short", 7, 0),
        ("difference", 8, 2), ("difference", 9, 3),
    )
    expected = (
        ("sum", 9, 2), ("sum", 8, 6), ("short", 7, 0),
        ("difference", 4, 3), ("difference", 5, 2),
    )
    image = mamede_general(9, alpha)
    require(image == expected, (alpha, image, expected))
    w = product_roots(9, image)
    require(mamede_inverse_from_nc(w) == alpha, (alpha, w, mamede_inverse_from_nc(w)))
    require(rank1.transported_area(w) == antichain_area(alpha) == 65,
            (alpha, w, rank1.transported_area(w), antichain_area(alpha)))
    return {
        "source_example": "Mamede, Example 3, order 9, five roots",
        "input": [rank1.root_label(root) for root in alpha],
        "output_reflections": [rank1.root_label(root) for root in image],
        "w": list(w),
        "area": 65,
        "inverse_reconstruction": True,
        "scope": "Literature interface regression only; not an arbitrary-rank theorem claim.",
    }


def metadata() -> dict:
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


def definitions() -> dict:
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


def arbitrary_order_results() -> dict:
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


def build_analysis() -> dict:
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
        "status": "ok", "round": 177, "bytes": len(raw),
        "sha256": hashlib.sha256(raw).hexdigest(), "summary": result["summary"],
    }, ensure_ascii=False, sort_keys=True, indent=2))


if __name__ == "__main__":
    main()
