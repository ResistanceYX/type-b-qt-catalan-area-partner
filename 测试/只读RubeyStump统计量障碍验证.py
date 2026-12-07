#!/usr/bin/env python3
"""Round 184 independent standard-library verifier with no file I/O.

Signed permutations, Kreweras duality, Brenti area, RS configurations, the
round-183 NN reconstruction, and source arc statistics are rebuilt without
importing any project module or decoding Mamede root antichains.  Saved
targets, solvers, printed g, and file input/output are not used.  Canonical
JSON is written only to stdout; optimized mode must give identical bytes.
"""
from __future__ import annotations

import itertools
import json
import math
import sys
from collections import Counter

EXHAUSTIVE_MAX_ORDER = 6
FORMULA_REPLAY_ORDERS = tuple(range(1, 11)) + (20, 50)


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


def validate_order(n):
    require(type(n) is int and n >= 1, n)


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
    validate_order(n)
    return tuple(range(1, n + 1))


def compose(w, v):
    require(validate_w(w) == validate_w(v), (w, v))
    return tuple(apply_w(w, apply_w(v, i)) for i in range(1, len(w) + 1))


def inverse_permutation(w):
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
    dual = compose(c, inverse_permutation(w))
    return reflection_length(w) + reflection_length(dual) == n


def signed_permutations(n):
    validate_order(n)
    for values in itertools.permutations(range(1, n + 1)):
        for signs in itertools.product((1, -1), repeat=n):
            yield tuple(value * sign for value, sign in zip(values, signs))


def nc_elements(n):
    return tuple(w for w in signed_permutations(n) if is_nc(w))


def rev(w):
    negative = iter([x for x in w if x < 0][::-1])
    return tuple(next(negative) if x < 0 else x for x in w)


def transported_area(w):
    image = rev(w)
    inversions = sum(image[i] > image[j]
                     for i in range(len(image)) for j in range(i + 1, len(image)))
    return inversions - sum(x for x in image if x < 0)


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


def rho_label(n, x):
    require(type(x) is int and -n <= x <= n, (n, x))
    if x == 0:
        return 0
    return x - n - 1 if x > 0 else n + 1 + x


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


def validate_configuration(n, openers, closers):
    validate_order(n)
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


def configuration_parts(w):
    n = validate_w(w)
    require(is_nc(w), (n, w, "input is not NC"))
    rs_nc = transform_partition(n, cycle_partition(w), rho_label)
    openers, closers = rs_openers_closers(n, rs_nc)
    rs_nn, trace = reconstruct_nn(n, openers, closers)
    return rs_nc, rs_nn, trace


def configuration_rank(trace):
    difference = len(trace["openers"]) - len(trace["closers"])
    return len(trace["closers"]) + (difference + difference % 2) // 2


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


def endpoint_permutation(n, family):
    validate_order(n)
    require(family in ("zero", "full", "high"), family)
    if family == "zero":
        return identity(n)
    if family == "full":
        return tuple(range(-n, 0))
    require(n >= 2, (family, n))
    return (1,) + tuple(range(-n, -1))


def expected_area(n, family):
    return {"zero": 0, "full": n * n, "high": n * n - 1}[family]


def expected_rank(n, family):
    return {"zero": 0, "full": (n + 1) // 2, "high": n // 2}[family]


def expected_nesting(n, family):
    if family == "zero":
        return 0
    if family == "full":
        return (n - 1) // 2 if n % 2 else 0
    require(family == "high" and n >= 2, (family, n))
    return (n - 2) // 2 if n % 2 == 0 else 0


def necessary_partner_value(n, family):
    return {"zero": n * n, "full": 0, "high": 1}[family]


def arc_structure(n, family, partition):
    require(family in ("full", "high"), family)
    length = n if family == "full" else n - 1
    label_shift = n + 1 if family == "full" else n
    position_shift = n + 1 if family == "full" else n + 2
    zero_opener = ((n + 1) // 2 if n % 2 else None) if family == "full" else (
        n // 2 if n % 2 == 0 else None)
    expected = []
    for i in range(1, length + 1):
        if i == zero_opener:
            expected.extend(((i, 0), (0, -i)))
        else:
            expected.append((i, i - label_shift))
    arcs = nesting_arcs(n, partition)
    require(Counter(arcs) == Counter(expected), (n, family, arcs, expected))
    order = list(range(1, n + 1)) + [0] + list(range(-n, 0))
    position = {x: i for i, x in enumerate(order)}
    require(all(position[i - label_shift] - position[i] == position_shift
                for i in range(1, length + 1) if i != zero_opener),
            (n, family, label_shift, position_shift))
    related = []
    counted = []
    excluded = []
    for left, right in itertools.combinations(arcs, 2):
        if endpoints_related("nesting", n, left, right):
            related.append((left, right))
            if specially_excluded("nesting", left, right):
                excluded.append((left, right))
            else:
                counted.append((left, right))
    require(len(related) == len(counted) + len(excluded), (n, family))
    require(len(counted) == expected_nesting(n, family),
            (n, family, counted, expected_nesting(n, family)))
    counted_openers = []
    excluded_openers = []
    if zero_opener is None:
        require(not related, (n, family, related))
    else:
        positive_zero_arc = (zero_opener, 0)
        negative_zero_arc = (0, -zero_opener)
        require(all(pair == ((i, i - label_shift), positive_zero_arc)
                    for pair in counted for i in [pair[0][0]]),
                (n, family, counted))
        require(all(pair == (negative_zero_arc, (i, i - label_shift))
                    for pair in excluded for i in [pair[1][0]]),
                (n, family, excluded))
        counted_openers = [pair[0][0] for pair in counted]
        excluded_openers = [pair[1][0] for pair in excluded]
        require(counted_openers == list(range(1, zero_opener)),
                (n, family, counted_openers))
        require(excluded_openers == list(range(zero_opener + 1, length + 1)),
                (n, family, excluded_openers))
    crossings, nestings = crossings_and_nestings(n, partition)
    require(crossings == 0 and nestings == len(counted),
            (n, family, crossings, nestings, counted))
    return {
        "arc_rule": "arcs (i,i-label_shift), equivalently positional arcs (i,position_shift+i)",
        "label_shift": label_shift,
        "position_shift": position_shift,
        "mixed_arc_index_range": [1, length],
        "zero_opener": zero_opener,
        "nesting_arc_count": len(arcs),
        "geometric_nesting_pair_count": len(related),
        "special_excluded_pair_count": len(excluded),
        "counted_positive_openers": counted_openers,
        "special_excluded_mixed_openers": excluded_openers,
        "counted_nestings": len(counted),
    }


def rs_rs_empty(partition):
    n = sum(len(block) for block in partition) // 2
    return rs_openers_closers(n, partition) == (frozenset(), frozenset())


def family_replay(n, family):
    w = endpoint_permutation(n, family)
    require(is_nc(w), (n, family, w))
    rs_nc, rs_nn, trace = configuration_parts(w)
    cr_nc, ne_nc = crossings_and_nestings(n, rs_nc)
    cr_nn, ne_nn = crossings_and_nestings(n, rs_nn)
    area = transported_area(w)
    rank = reflection_length(w)
    require(cr_nc == 0 and ne_nn == 0 and ne_nc == cr_nn,
            (n, family, cr_nc, ne_nc, cr_nn, ne_nn))
    require(rank == configuration_rank(trace) == expected_rank(n, family),
            (n, family, rank, trace, expected_rank(n, family)))
    require(area == expected_area(n, family), (n, family, area))
    require(ne_nc == expected_nesting(n, family),
            (n, family, ne_nc, expected_nesting(n, family)))
    necessary = necessary_partner_value(n, family)
    result = {
        "order": n,
        "family": family,
        "w": list(w),
        "area": area,
        "rank": rank,
        "nc_nesting": ne_nc,
        "nn_crossing_after_explicit_inverse": cr_nn,
        "necessary_partner_value": necessary,
        "rank_necessary_endpoint_passes": rank == necessary,
        "nesting_necessary_endpoint_passes": ne_nc == necessary,
        "rs_nc_partition": [list(block) for block in rs_nc],
    }
    if family != "zero":
        result["arc_structure"] = arc_structure(n, family, rs_nc)
    else:
        require(rs_rs_empty(rs_nc), (n, rs_nc))
        result["arc_structure"] = {
            "arc_rule": "singleton blocks only",
            "nesting_arc_count": 0,
            "geometric_nesting_pair_count": 0,
            "special_excluded_pair_count": 0,
            "counted_nestings": 0,
        }
    return result


def first_asymmetry(counter):
    for (area, statistic), multiplicity in sorted(counter.items()):
        if multiplicity != counter[statistic, area]:
            return [area, statistic, multiplicity, counter[statistic, area]]
    return None


def verify_order(n):
    validate_order(n)
    require(n <= EXHAUSTIVE_MAX_ORDER, n)
    area_marginal = Counter()
    rank_marginal = Counter()
    nesting_marginal = Counter()
    area_rank = Counter()
    area_nesting = Counter()
    nc = nc_elements(n)
    for w in nc:
        rs_nc, rs_nn, trace = configuration_parts(w)
        area = transported_area(w)
        rank = reflection_length(w)
        cr_nc, ne_nc = crossings_and_nestings(n, rs_nc)
        cr_nn, ne_nn = crossings_and_nestings(n, rs_nn)
        require(cr_nc == 0 and ne_nn == 0 and ne_nc == cr_nn,
                (n, w, cr_nc, ne_nc, cr_nn, ne_nn))
        require(rank == configuration_rank(trace), (n, w, rank, trace))
        area_marginal[area] += 1
        rank_marginal[rank] += 1
        nesting_marginal[ne_nc] += 1
        area_rank[area, rank] += 1
        area_nesting[area, ne_nc] += 1
    require(len(nc) == math.comb(2 * n, n), (n, len(nc)))
    require([rank_marginal[k] for k in range(n + 1)] ==
            [choose(n, k) ** 2 for k in range(n + 1)], (n, rank_marginal))
    require(area_marginal[1] == n and rank_marginal[1] == n * n,
            (n, area_marginal, rank_marginal))
    rank_marginal_match = rank_marginal == area_marginal
    require(rank_marginal_match == (n == 1), (n, rank_marginal_match))
    return {
        "order": n,
        "nc_elements_checked": len(nc),
        "signed_permutations_scanned": 2 ** n * math.factorial(n),
        "nc_nesting_to_nn_crossing_checks": len(nc),
        "rank_reflection_and_configuration_checks": len(nc),
        "rank_configuration_formula_checks": len(nc),
        "area_marginal": [[k, area_marginal[k]] for k in range(n * n + 1)],
        "rank_marginal": [[k, rank_marginal[k]] for k in range(n + 1)],
        "nesting_marginal": [[k, nesting_marginal[k]] for k in sorted(nesting_marginal)],
        "area_one_coefficient": area_marginal[1],
        "rank_one_coefficient": rank_marginal[1],
        "rank_marginal_equals_area_marginal": rank_marginal_match,
        "area_rank_joint_is_symmetric": first_asymmetry(area_rank) is None,
        "area_rank_first_asymmetry": first_asymmetry(area_rank),
        "area_nesting_joint_is_symmetric": first_asymmetry(area_nesting) is None,
        "area_nesting_first_asymmetry": first_asymmetry(area_nesting),
    }


def metadata():
    return {
        "round": 184,
        "section": 190,
        "date": "2026-12-07",
        "title": "Rubey--Stump source-fixed statistic partner obstruction",
        "scope": (
            "Only reflection rank and the source-fixed NC nesting / NN crossing statistic are audited. "
            "No weighted, complemented, rank-adjusted, or endpoint-patched variant is proposed."
        ),
        "literature": [
            {
                "authors": "Martin Rubey and Christian Stump",
                "work": "Crossings and nestings in set partitions of classical types",
                "used_for": "Type B nesting/crossing definitions, short-arc exclusion, and NC-to-NN ne-to-cr transport",
                "url": "https://arxiv.org/abs/0904.1097v2",
            },
            {
                "author": "Christos A. Athanasiadis",
                "work": "On noncrossing and nonnesting partitions for classical reflection groups",
                "used_for": "Rank-stratified NN antichain model and binomial-square rank counts",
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


def arbitrary_order_theorem():
    return {
        "necessary_values": (
            "Unique zero-area, full-area, and (for n>=2) near-full paths force any area partner s to satisfy "
            "s(Z_n)=n^2, s(F_n)=0, and s(H_n)=1. These follow from uniqueness and q,t symmetry, not a saved target."
        ),
        "zero_endpoint_obstruction": (
            "For every n>=1, the zero-area NC representative is the identity. Its RS partition has only singleton "
            "blocks, its reflection rank is zero, and its nesting number is zero. Hence neither rank nor nesting "
            "has the forced value n^2. The same nesting values occur for NN crossings after the explicit inverse."
        ),
        "rank_marginal_obstruction": (
            "The rank-k NN antichains and their NC images number binom(n,k)^2. Thus the rank marginal is "
            "sum_k binom(n,k)^2 t^k. If rank were an area partner, q,t symmetry would equate this with the area "
            "marginal. But the t^1 coefficients are n^2 and n respectively, a contradiction for every n>=2."
        ),
        "full_nesting_formula": (
            "For the full-area NC representative, ne_NC=0 for even n and (n-1)/2 for odd n; rank=(n+1)//2. "
            "In nesting order the mixed arcs are (i,i-(n+1)); at odd n the middle arc is replaced by (a,0),(0,-a), "
            "a=(n+1)/2. Mixed-mixed pairs do not nest. Exactly the a-1 positive-side zero-arc pairs count, while "
            "the negative-side geometric pairs are short-arc exclusions."
        ),
        "near_full_nesting_formula": (
            "For n>=2 and the unique near-full representative w=(1,-n,...,-2), ne_NC=0 for odd n and (n-2)/2 "
            "for even n; rank=n//2. Here mixed arcs are (i,i-n), with positional shift n+2; at even n the middle arc is replaced by "
            "(a,0),(0,-a), a=n/2. Exactly a-1 positive-side pairs count and the negative-side pairs are excluded."
        ),
        "conclusion": (
            "For every n>=1, neither reflection rank nor source-fixed NC nesting is an area partner; transporting "
            "nesting to NN crossing gives the same exclusion. The full and near-full formulas are additional "
            "closed-form certificates, not repairs or candidate adjustments."
        ),
        "proved_for_all_n_at_least": 1,
        "finite_enumeration_used_in_proof": False,
        "uses_printed_inverse_g": False,
        "repairs_printed_inverse_g": False,
    }


def build_analysis():
    finite = [verify_order(n) for n in range(1, EXHAUSTIVE_MAX_ORDER + 1)]
    families = [family_replay(n, family)
                for n in FORMULA_REPLAY_ORDERS for family in ("zero", "full")]
    families.extend(family_replay(n, "high")
                    for n in FORMULA_REPLAY_ORDERS if n >= 2)
    total = sum(row["nc_elements_checked"] for row in finite)
    require(total == 1274, total)
    require(all(not row["area_nesting_joint_is_symmetric"] for row in finite), finite)
    require(all(row["area_rank_joint_is_symmetric"] == (row["order"] == 1)
                for row in finite), finite)
    zero = [family_replay(n, "zero") for n in (1, 2, 3, 20, 50)]
    require(all(row["rank"] == row["nc_nesting"] == 0 and
                not row["rank_necessary_endpoint_passes"] and
                not row["nesting_necessary_endpoint_passes"] for row in zero), zero)
    return {
        "metadata": metadata(),
        "arbitrary_order_theorem": arbitrary_order_theorem(),
        "finite_verification": finite,
        "closed_form_family_replays": families,
        "summary": {
            "source_fixed_rank_and_nesting_excluded_for_all_n_at_least": 1,
            "nn_crossing_excluded_by_exact_transport": True,
            "rank_marginal_obstruction_for_all_n_at_least": 2,
            "exhaustive_orders": list(range(1, EXHAUSTIVE_MAX_ORDER + 1)),
            "nc_elements_checked_per_order_sum": total,
            "signed_permutations_scanned_for_nc": sum(
                row["signed_permutations_scanned"] for row in finite),
            "nc_nesting_to_nn_crossing_checks": total,
            "rank_reflection_and_configuration_checks": total,
            "rank_configuration_formula_checks": total,
            "closed_form_family_replay_orders": list(FORMULA_REPLAY_ORDERS),
            "closed_form_family_records": len(families),
            "saved_target_coefficients_used": False,
            "solver_used": False,
            "printed_inverse_g_used": False,
            "printed_inverse_g_repaired": False,
            "natural_area_partner_constructed": False,
            "actual_individual_second_exponent_identified": False,
            "arbitrary_order_saved_target_proved": False,
            "complete_target_decomposition_constructed": False,
            "original_problem_solved": False,
        },
        "evidence_boundary": {
            "arbitrary_order": (
                "The exclusions use unique path endpoints, q,t symmetry, explicit cycle partitions, the shift-arc "
                "classification, and binomial-square rank counts. Exhaustion through order six and family replays "
                "through order fifty are checks, not the proof."
            ),
            "scope": (
                "Only the named source-fixed statistics are excluded. No statement excludes every function of the "
                "complete RS configuration, every nonlinear functional, or every future independent construction."
            ),
            "original_problem": (
                "No natural area partner, individual second exponent, saved-target decomposition, or q,t symmetry "
                "mechanism is constructed. The original problem remains unsolved."
            ),
        },
    }


def main():
    sys.stdout.buffer.write(canonical_bytes(build_analysis()))


if __name__ == "__main__":
    main()
