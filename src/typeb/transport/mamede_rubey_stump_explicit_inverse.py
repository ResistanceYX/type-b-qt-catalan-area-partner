#!/usr/bin/env python3
"""Round 183: explicit NC-to-NN inverse through Rubey--Stump reconstruction.

Positive closers select the first active opener.  Remaining active openers use
reversed mixed pairing, with the least opener forming the zero block at odd
cardinality.  Configuration uniqueness identifies the result with Mamede's
inverse after the round-182 rho/Q coordinate interface.  The printed inverse g
is neither called nor repaired.  No saved q,t target, partner candidate, second
exponent, or solver is consulted.
"""
from __future__ import annotations

import argparse
import hashlib
import itertools
import json
import math
import sys
from pathlib import Path

from typeb.transport import kreweras_dual_area as kd
from typeb.transport import mamede_rank_one_area as rank1
from typeb.transport import mamede_rank_three_area as previous
from typeb.transport import mamede_arbitrary_rank_area as area
from typeb.transport import mamede_rubey_stump_bijection as rs

ROOT = Path(__file__).resolve().parents[3]
DEFAULT_WITNESS = ROOT / "见证" / "运输" / "mamede-rubey-stump-explicit-inverse.json"
EXHAUSTIVE_MAX_ORDER = 6
FAMILY_REPLAY_ORDERS = (7, 8, 50)
FULL_OPENER_REPLAY_ORDERS = (1, 2, 3, 4, 5, 20, 50)


class VerificationError(ValueError):
    """A reconstruction, inverse, statistic, regression, or witness check failed."""


def require(condition: bool, message: object) -> None:
    if not condition:
        raise VerificationError(message)


def canonical_bytes(value: object) -> bytes:
    return (json.dumps(value, ensure_ascii=False, sort_keys=True,
                       separators=(",", ":")) + "\n").encode("utf-8")


def choose(n: int, k: int) -> int:
    return math.comb(n, k) if 0 <= k <= n else 0


def validate_configuration(n: int, openers, closers) -> tuple[frozenset[int], frozenset[int]]:
    rank1.validate_order(n)
    require(type(openers) is frozenset and type(closers) is frozenset,
            (n, openers, closers))
    universe = set(range(1, n + 1))
    require(set(openers) <= universe and set(closers) <= universe, (n, openers, closers))
    for k in range(n):
        require(len(openers & set(range(1, k + 1)))
                >= len(closers & set(range(1, k + 2))),
                (n, "illegal opener-closer prefix", k, openers, closers))
    return openers, closers


def reconstruct_nn(n: int, openers, closers):
    """Return the unique NN partition and its constructive trace for (O,C)."""
    openers, closers = validate_configuration(n, openers, closers)
    active = set(openers)
    parent = {x: x for x in range(-n, n + 1) if x}

    def find(x: int) -> int:
        while parent[x] != x:
            parent[x] = parent[parent[x]]
            x = parent[x]
        return x

    def union(a: int, b: int) -> None:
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
    partition = rs.canonical_partition(frozenset(block) for block in components.values())
    require(rs.rs_openers_closers(n, partition) == (openers, closers),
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


def rs_nn_partition_to_antichain(n: int, partition) -> previous.Antichain:
    """Decode RS arcs to Athanasiadis roots, then apply Q^{-1}."""
    rank1.validate_order(n)
    order = list(range(1, n + 1)) + [0] + list(range(-n, 0))
    position = {x: i for i, x in enumerate(order)}
    athanasiadis_roots = set()
    for block in rs.augmented_blocks(partition):
        chain = sorted(block, key=position.__getitem__)
        for a, b in zip(chain, chain[1:]):
            if a > 0 and b > 0:
                athanasiadis_roots.add(("difference", a, b))
            elif a > 0 and b < 0:
                require(a != -b, (n, "an unaugmented zero pair is not an NN arc", a, b))
                athanasiadis_roots.add(("sum", min(a, -b), max(a, -b)))
            elif a > 0 and b == 0:
                athanasiadis_roots.add(("short", a, 0))
    inverse_q = {rs.athanasiadis_root(n, root): root for root in rank1.positive_roots(n)}
    require(len(inverse_q) == n * n, (n, len(inverse_q)))
    require(all(root in inverse_q for root in athanasiadis_roots),
            (n, athanasiadis_roots, inverse_q))
    roots = tuple(inverse_q[root] for root in athanasiadis_roots)
    return previous.canonical_antichain(n, roots) if roots else ()


def explicit_inverse_parts(w: tuple[int, ...]):
    """Explicit inverse, its RS input/output partitions, and reconstruction trace."""
    n = kd.validate_signed_permutation(w)
    require(kd.is_noncrossing(w), (n, w, "input is not NC"))
    rs_nc = rs.transform_partition(n, rs.cycle_partition(w), rs.rho_label)
    openers, closers = rs.rs_openers_closers(n, rs_nc)
    rs_nn, trace = reconstruct_nn(n, openers, closers)
    alpha = rs_nn_partition_to_antichain(n, rs_nn)
    return alpha, rs_nc, rs_nn, trace


def explicit_inverse_from_nc(w: tuple[int, ...]) -> previous.Antichain:
    """The arbitrary-order inverse f^{-1}(w); no printed-g function is called."""
    return explicit_inverse_parts(w)[0]


def block_invariants(partition) -> tuple[int, int]:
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


def nesting_arcs(n: int, partition) -> tuple[tuple[int, int], ...]:
    order = list(range(1, n + 1)) + [0] + list(range(-n, 0))
    position = {x: i for i, x in enumerate(order)}
    arcs = []
    for block in rs.augmented_blocks(partition):
        chain = sorted(block, key=position.__getitem__)
        arcs.extend(zip(chain, chain[1:]))
    return tuple(arcs)


def crossing_arcs(n: int, partition) -> tuple[tuple[int, int], ...]:
    """The nonzero crossing diagram; omitting 0 closes a zero-block chain."""
    order = list(range(1, n + 1)) + [0] + list(range(-n, 0))
    position = {x: i for i, x in enumerate(order)}
    arcs = []
    for block in rs.augmented_blocks(partition):
        chain = sorted((x for x in block if x != 0), key=position.__getitem__)
        arcs.extend(zip(chain, chain[1:]))
    return tuple(arcs)


def endpoints_related(kind: str, n: int, left, right) -> bool:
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


def specially_excluded(kind: str, left, right) -> bool:
    if kind == "crossing":
        both = all(a > 0 and b < 0 for a, b in (left, right))
    else:
        require(kind == "nesting", kind)
        both = all(a >= 0 and b <= 0 for a, b in (left, right))
    # Zero is neither an opener nor a closer; a zero arc cannot itself supply
    # the strict short-arc condition |closer|<opener.
    short = any(a > 0 and b < 0 and abs(b) < a for a, b in (left, right))
    return both and short


def crossings_and_nestings(n: int, partition) -> tuple[int, int]:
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


def source_figure_five_calibration() -> dict:
    """The three displayed Type B nestings, including the zero-arc distinction."""
    partition = rs.canonical_partition([
        frozenset({1, 2, -5}), frozenset({-1, -2, 5}),
        frozenset({3, 4, -3, -4}),
    ])
    crossings, nestings = crossings_and_nestings(5, partition)
    arcs = nesting_arcs(5, partition)
    require(((2, -5), (3, 4)) in
            [(x, y) for x, y in itertools.combinations(arcs, 2)
             if endpoints_related("nesting", 5, x, y)
             and not specially_excluded("nesting", x, y)], partition)
    require(((2, -5), (4, 0)) in
            [(x, y) for x, y in itertools.combinations(arcs, 2)
             if endpoints_related("nesting", 5, x, y)
             and not specially_excluded("nesting", x, y)], partition)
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


def embedded_antichain(n: int) -> previous.Antichain:
    rank1.validate_order(n)
    require(n >= 7, n)
    return (
        ("sum", 4, 3), ("difference", 5, 1),
        ("difference", 6, 2), ("difference", 7, 3),
    )


def embedded_permutation(n: int) -> tuple[int, ...]:
    require(type(n) is int and n >= 7, n)
    return (5, 3, 4, 2, 1, -7, -6) + tuple(range(8, n + 1))


def family_replay(n: int) -> dict:
    alpha = embedded_antichain(n)
    image = area.mamede_map(n, alpha)
    w = previous.product_roots(n, image)
    require(w == embedded_permutation(n), (n, w, embedded_permutation(n)))
    recovered, rs_nc, rs_nn, trace = explicit_inverse_parts(w)
    require(recovered == alpha, (n, alpha, w, recovered))
    require(area.mamede_map(n, recovered) == image, (n, recovered, image))
    require(rank1.transported_area(w) == previous.antichain_area(alpha) == 33,
            (n, alpha, w))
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
        "input": [rank1.root_label(root) for root in alpha],
        "forward_output": [rank1.root_label(root) for root in image],
        "recovered": [rank1.root_label(root) for root in recovered],
        "rs_nc_partition": [list(block) for block in rs_nc],
        "rs_nn_partition": [list(block) for block in rs_nn],
        "reconstruction_trace": trace,
        "roundtrip_exact": True,
        "area": 33,
        "printed_inverse_g_called": False,
        "printed_inverse_g_repaired": False,
    }


def full_opener_replay(n: int) -> dict:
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
    u = previous.product_roots(n, alpha) if alpha else kd.identity(n)
    require(rs.transform_partition(n, rs.cycle_partition(u), rs.rho_label) == partition,
            (n, alpha, partition))
    return {
        "order": n,
        "remaining_parity": n % 2,
        "zero_opener": trace["zero_opener"],
        "mixed_pairs": trace["mixed_pairs"],
        "partition": [list(block) for block in partition],
        "decoded_antichain": [rank1.root_label(root) for root in alpha],
        "nestings": nestings,
        "crossings_on_nn_diagram": crossings,
    }


def verify_order(n: int) -> dict:
    """Finite NN and full-NC round trips; not the arbitrary-order proof."""
    require(type(n) is int and 1 <= n <= EXHAUSTIVE_MAX_ORDER, n)
    images = set()
    total = 0
    rank_counts = []
    decoder_checks = 0
    for rank in range(n + 1):
        antichains = previous.antichains_of_rank(n, rank)
        require(len(antichains) == choose(n, rank) ** 2, (n, rank, len(antichains)))
        rank_counts.append([rank, len(antichains)])
        for alpha in antichains:
            u = previous.product_roots(n, alpha) if alpha else kd.identity(n)
            rho_u = rs.transform_partition(n, rs.cycle_partition(u), rs.rho_label)
            require(rs_nn_partition_to_antichain(n, rho_u) == alpha,
                    (n, "RS root decoder", alpha, rho_u))
            decoder_checks += 1
            image = area.mamede_map(n, alpha)
            w = previous.product_roots(n, image) if image else kd.identity(n)
            recovered, rs_nc, rs_nn, trace = explicit_inverse_parts(w)
            require(recovered == alpha, (n, "NN round trip", alpha, image, w, recovered))
            require(rs_nc == rs.transform_partition(n, rs.cycle_partition(w), rs.rho_label),
                    (n, w, rs_nc))
            require(rs_nn == rho_u, (n, "unique NN reconstruction", alpha, rho_u, rs_nn))
            require(w not in images, (n, "duplicate forward NC image", alpha, w))
            images.add(w)
            total += 1

    all_nc = kd.nc_elements(n)
    require(images == set(all_nc), (n, "forward image is not complete NC", len(images), len(all_nc)))
    nc_roundtrips = 0
    statistic_checks = 0
    invariant_checks = 0
    area_checks = 0
    for w in all_nc:
        alpha, rs_nc, rs_nn, trace = explicit_inverse_parts(w)
        image = area.mamede_map(n, alpha)
        rebuilt = previous.product_roots(n, image) if image else kd.identity(n)
        require(rebuilt == w, (n, "NC round trip", w, alpha, image, rebuilt))
        nc_roundtrips += 1
        require(rs.rs_openers_closers(n, rs_nc) == rs.rs_openers_closers(n, rs_nn),
                (n, w, "configuration"))
        require(block_invariants(rs_nc) == block_invariants(rs_nn),
                (n, w, "zero/mixed invariants", rs_nc, rs_nn))
        invariant_checks += 1
        k = len(trace["openers"]) - len(trace["closers"])
        require(len(alpha) == kd.reflection_length(w)
                == len(trace["closers"]) + (k + k % 2) // 2,
                (n, w, alpha, trace))
        cr_nc, ne_nc = crossings_and_nestings(n, rs_nc)
        cr_nn, ne_nn = crossings_and_nestings(n, rs_nn)
        require(cr_nc == 0 and ne_nn == 0, (n, w, cr_nc, ne_nn))
        require(ne_nc == cr_nn, (n, w, "nontrivial ne-to-cr transport", ne_nc, cr_nn))
        require(cr_nc == ne_nn, (n, w, "zero-to-zero transport"))
        statistic_checks += 1
        require(rank1.transported_area(w) == previous.antichain_area(alpha),
                (n, w, alpha, "area"))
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
        "status": "ok", "round": 183, "bytes": len(raw),
        "sha256": hashlib.sha256(raw).hexdigest(), "summary": result["summary"],
    }, ensure_ascii=False, sort_keys=True, indent=2))


if __name__ == "__main__":
    main()
