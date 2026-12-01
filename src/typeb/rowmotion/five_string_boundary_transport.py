#!/usr/bin/env python3
"""Round 72: nine-point transport and five disjoint forced strings at odd order.

The two odd-order strings after Round 71 are (qt)^2[N-7] and qt[N-7].
The first needs a second defect-two chain disjoint from the third string; the
second needs a defect-three chain with a different size-N-1 endpoint.  Explicit
row-filling chains and 2+5 new boundary vertices realize both.  Together with
Round 71's two points this gives nine modifications of simple, attaining the
sharp lower bound for five pairwise-vertex-disjoint realizations.

The five strings are forced exactly for odd n>=5 by Section 62.  The explicit
compatibility model is not a natural partner or a complete target decomposition.
Builds and verifiers read no saved target and call no solver.
"""

from __future__ import annotations

import argparse
import collections
import functools
import hashlib
import json
from pathlib import Path

from typeb.core import research
from typeb.rowmotion import defect_preserving_rewiring as dpr
from typeb.rowmotion import defect_top_depth_threshold as dtt
from typeb.rowmotion import global_strict_partition as gsp
from typeb.rowmotion import three_string_boundary_transport as bt
from typeb.rowmotion import top_depth_parity as tdp
from typeb.rowmotion import unit_defect_layer_chains as udl
from typeb.rowmotion import zero_defect_layer_chains as zdl

Partition = tuple[int, ...]
VerificationError = dpr.VerificationError
require = dpr.require


def validate_order(n: int) -> None:
    require(type(n) is int and n >= 5, n)


def _digest_json(value: object) -> str:
    packed = json.dumps(value, ensure_ascii=False, separators=(",", ":"))
    return hashlib.sha256(packed.encode()).hexdigest()


def _validate_fitted(n: int, partition: Partition) -> None:
    """Direct strict-row characterization of shifted-staircase containment."""
    validate_order(n)
    require(type(partition) is tuple and len(partition) <= n, (n, partition))
    require(all(type(part) is int and part > 0 for part in partition), (n, partition))
    require(all(partition[i] > partition[i + 1]
                for i in range(len(partition) - 1)), (n, partition, "not strict"))
    require(all(part <= 2 * n - 1 - 2 * row
                for row, part in enumerate(partition)),
            (n, partition, "partition does not fit delta_n"))


def _simple_parameters(n: int, partition: Partition) -> dict[str, int]:
    """Evaluate r,w,min(r,w) without repeating generic diagram enumeration."""
    _validate_fitted(n, partition)
    r = sum(partition[1::2])
    w = 2 * n - 1 - (partition[0] if partition else 0)
    return {"size": sum(partition), "r": r, "w": w, "simple_defect": min(r, w)}


def _check_cover(n: int, parent: Partition, child: Partition) -> None:
    """Direct one-cell check; both endpoints are independently validated as fitted."""
    _validate_fitted(n, parent)
    _validate_fitted(n, child)
    require(sum(child) == sum(parent) + 1,
            (n, parent, child, "not a unit size increment"))
    if len(child) == len(parent) + 1:
        require(child[:-1] == parent and child[-1] == 1,
                (n, parent, child, "invalid appended shifted cell"))
        return
    require(len(parent) == len(child),
            (n, parent, child, "not a one-cell shifted-shape cover"))
    differences = [k for k, (left, right) in enumerate(zip(parent, child))
                   if left != right]
    require(len(differences) == 1 and
            child[differences[0]] == parent[differences[0]] + 1,
            (n, parent, child, "not a one-cell shifted-shape cover"))


def _check_interior_chain(
    n: int, members: list[Partition], entry_size: int, defect: int
) -> None:
    for k, partition in enumerate(members):
        _validate_fitted(n, partition)
        require(sum(partition) == entry_size + k, (n, k, partition))
        require(_simple_parameters(n, partition)["simple_defect"] == defect,
                (n, k, partition, "wrong simple defect"))
    for parent, child in zip(members, members[1:]):
        _check_cover(n, parent, child)


@functools.lru_cache(maxsize=None)
def alternate_defect_two_boundary(n: int) -> tuple[Partition, Partition]:
    """The final first-part/second-part transport for the second defect-two string."""
    validate_order(n)
    b = bt.row_bounds(n)
    first = (2 * n - 2, b[1], b[2] - 1) + b[3:]
    second = (2 * n - 2, b[1] + 1, b[2] - 1) + b[3:]
    for p, size, defect in ((first, n * n - 3, 1), (second, n * n - 2, 1)):
        _validate_fitted(n, p)
        require(sum(p) == size and
                _simple_parameters(n, p)["simple_defect"] == defect,
                (n, p, size, defect))
    _check_cover(n, first, second)
    return first, second


@functools.lru_cache(maxsize=None)
def defect_three_boundary(n: int) -> tuple[Partition, ...]:
    """Five vertices after E_{n,3}: three first-row, then two second-row steps."""
    validate_order(n)
    c = dtt.extremal_partition(n, 3)
    prefix = list(c)
    members = []
    for _ in range(3):
        prefix[0] += 1
        members.append(tuple(prefix))
    for _ in range(2):
        prefix[1] += 1
        members.append(tuple(prefix))
    require(len(members) == 5 and sum(c) == n * n - 6, (n, c))
    for k, p in enumerate(members):
        _validate_fitted(n, p)
        require(sum(p) == n * n - 5 + k, (n, k, p))
        expected_old_defect = (2, 1, 0, 0, 0)[k]
        require(_simple_parameters(n, p)["simple_defect"] == expected_old_defect,
                (n, k, p, "old defect at defect-three boundary"))
        _check_cover(n, c if k == 0 else members[k - 1], p)
    require(members[-1] != bt.boundary_vertices(n)[1], (n, members[-1]))
    return tuple(members)


@functools.lru_cache(maxsize=None)
def nine_point_support(n: int) -> tuple[Partition, ...]:
    """The 2+2+5 selected modifications, checked to be nine distinct vertices."""
    validate_order(n)
    support = (bt.boundary_vertices(n) + alternate_defect_two_boundary(n) +
               defect_three_boundary(n))
    require(len(support) == len(set(support)) == 9, (n, support))
    return support


@functools.lru_cache(maxsize=None)
def _transport_parameters(n: int, partition: Partition) -> dict[str, int | bool]:
    validate_order(n)
    _validate_fitted(n, partition)
    simple = _simple_parameters(n, partition)
    if partition in bt.boundary_vertices(n) or partition in alternate_defect_two_boundary(n):
        defect = 2
    elif partition in defect_three_boundary(n):
        defect = 3
    else:
        defect = simple["simple_defect"]
    return {
        "size": simple["size"],
        "r": simple["r"],
        "w": simple["w"],
        "simple_defect": simple["simple_defect"],
        "nine_point_defect": defect,
        "defect_correction": defect - simple["simple_defect"],
        "is_selected_boundary_vertex": partition in nine_point_support(n),
        "nine_point_statistic": simple["size"] - 2 * defect,
    }


def transport_parameters(n: int, partition: Partition) -> dict[str, int | bool]:
    """Evaluate the global nine-point coordinate; return a pollution-safe copy."""
    return dict(_transport_parameters(n, partition))


@functools.lru_cache(maxsize=None)
def _alternate_defect_two_interior(n: int) -> tuple[Partition, ...]:
    """A row-filling chain avoiding every vertex of Round 71's third chain."""
    validate_order(n)
    b = bt.row_bounds(n)
    prefix = [3, 2, 1]
    members = [tuple(prefix)]
    for part in range(4, b[0] + 1):
        prefix[0] = part
        members.append(tuple(prefix))
    for part in range(3, b[1]):
        prefix[1] = part
        members.append(tuple(prefix))
    for part in range(2, b[2]):
        prefix[2] = part
        members.append(tuple(prefix))
    # A fourth-row cell is inserted before the last second-row cell.  This is
    # the crucial detour: later vertices have third part b_3-1, not b_3.
    prefix.append(1)
    members.append(tuple(prefix))
    prefix[1] = b[1]
    members.append(tuple(prefix))
    for row in range(3, n):
        for part in range(2 if row == 3 else 1, b[row] + 1):
            if len(prefix) == row:
                prefix.append(part)
            else:
                require(len(prefix) == row + 1, (n, row, prefix))
                prefix[row] = part
            members.append(tuple(prefix))
    expected_last = (b[0], b[1], b[2] - 1) + b[3:]
    require(members[-1] == expected_last and
            sum(members[-1]) == n * n - 4, (n, members[-1]))
    _check_interior_chain(n, members, 6, 2)
    require(not (set(members) & set(bt.third_chain(n))),
            (n, "alternate interior collides with third chain"))
    return tuple(members)


def alternate_defect_two_interior(n: int) -> list[Partition]:
    return list(_alternate_defect_two_interior(n))


def alternate_defect_two_chain(n: int) -> list[Partition]:
    """Realize (qt)^2[N-7], disjointly from Round 71's third string."""
    validate_order(n)
    members = alternate_defect_two_interior(n) + list(alternate_defect_two_boundary(n))
    require(len(members) == n * n - 7 and
            (sum(members[0]), sum(members[-1])) == (6, n * n - 2),
            (n, "alternate defect-two endpoints"))
    return members


@functools.lru_cache(maxsize=None)
def _defect_three_interior(n: int) -> tuple[Partition, ...]:
    """Fill E_{n,3} from (4,3), keeping simple defect three."""
    validate_order(n)
    c = dtt.extremal_partition(n, 3)
    prefix = [4, 3]
    members = [tuple(prefix)]
    for part in range(5, c[0] + 1):
        prefix[0] = part
        members.append(tuple(prefix))
    for part in range(4, c[1] + 1):
        prefix[1] = part
        members.append(tuple(prefix))
    for row in range(2, n):
        for part in range(1, c[row] + 1):
            if len(prefix) == row:
                prefix.append(part)
            else:
                require(len(prefix) == row + 1, (n, row, prefix))
                prefix[row] = part
            members.append(tuple(prefix))
    require(members[-1] == c and sum(c) == n * n - 6, (n, members[-1]))
    _check_interior_chain(n, members, 7, 3)
    return tuple(members)


def defect_three_interior(n: int) -> list[Partition]:
    return list(_defect_three_interior(n))


def defect_three_chain(n: int) -> list[Partition]:
    """Realize qt[N-7] with an endpoint different from Round 71's R_n."""
    validate_order(n)
    members = defect_three_interior(n) + list(defect_three_boundary(n))
    require(len(members) == n * n - 7 and
            (sum(members[0]), sum(members[-1])) == (7, n * n - 1),
            (n, "defect-three endpoints"))
    return members


def _check_actual_path_edges(n: int, members: list[Partition]) -> dict:
    words = [gsp.path_from_partition(n, p) for p in members]
    for k, (parent, child) in enumerate(zip(members, members[1:])):
        require(words[k] in research.local_covers(words[k + 1]),
                (n, k, "not an actual path cover"))
        before = research.path_cells(words[k])
        after = research.path_cells(words[k + 1])
        require(after < before and len(before - after) == 1,
                (n, k, "actual root ideal does not lose one cell"))
        require(research.area(words[k]) == n * n - sum(parent) and
                research.area(words[k + 1]) == n * n - sum(child),
                (n, k, "actual path area"))
    area_words = list(reversed(words))
    return {
        "path_words_in_area_increasing_order": area_words,
        "path_digest_sha256": _digest_json(area_words),
        "actual_path_saturation_checked": True,
    }


def _string_certificate(
    n: int, members: list[Partition], defects: list[int]
) -> dict:
    """Direct replay of Section 73's endpoint criterion on checked explicit edges."""
    require(type(members) is list and members and
            type(defects) is list and len(defects) == len(members), (n, "chain inputs"))
    require(all(type(defect) is int for defect in defects), (n, "noninteger defect"))
    for member in members:
        _validate_fitted(n, member)
    for parent, child in zip(members, members[1:]):
        _check_cover(n, parent, child)
    N = n * n
    entry = sum(members[0])
    end = sum(members[-1])
    length = len(members)
    require(end == entry + length - 1, (n, "nonconsecutive partition sizes"))
    constant = len(set(defects)) == 1
    numerator = entry + end - N
    compatible = (constant and numerator % 2 == 0 and
                  defects[0] == numerator // 2)
    bottom = N - end
    top = N - entry
    actual = [[N - sum(member), sum(member) - 2 * defects[k]]
              for k, member in enumerate(members)]
    expected = [[top - k, bottom + k] for k in range(length)]
    require((actual == expected) == compatible, (n, "general string criterion"))
    return {
        "length": length,
        "entry_size_v": entry,
        "end_size_e": end,
        "required_defect_numerator_v_plus_e_minus_N": numerator,
        "bottom_area_m": bottom,
        "top_area_M": top,
        "actual_area_statistic_terms": actual,
        "target_string_compatible": compatible,
    }


def new_string_certificate(
    n: int, kind: str, check_actual_paths: bool = True
) -> dict:
    """Check one of the two new strings under the nine-point coordinate."""
    validate_order(n)
    require(kind in ("alternate_defect_two", "defect_three"), kind)
    require(type(check_actual_paths) is bool, check_actual_paths)
    if kind == "alternate_defect_two":
        members = alternate_defect_two_chain(n)
        defect, bottom = 2, 2
        target_form = "(qt)^2[n^2-7]_{q,t}"
        label = "T6"
    else:
        members = defect_three_chain(n)
        defect, bottom = 3, 1
        target_form = "qt[n^2-7]_{q,t}"
        label = "T7"
    defects = [transport_parameters(n, p)["nine_point_defect"] for p in members]
    require(set(defects) == {defect}, (n, kind, "nonconstant defect"))
    string = _string_certificate(n, members, defects)
    N = n * n
    top = N - 6 if defect == 2 else N - 7
    expected = [[top - j, bottom + j] for j in range(N - 7)]
    require(string["target_string_compatible"] and
            string["actual_area_statistic_terms"] == expected and
            string["bottom_area_m"] == bottom and
            string["top_area_M"] == top and
            string["length"] == N - 7,
            (n, kind, string, "new string terms"))
    result = {
        "n": n,
        "label": label,
        "kind": kind,
        "chain": [list(p) for p in members],
        "chain_digest_sha256": _digest_json(members),
        "entry_size": 6 if defect == 2 else 7,
        "end_size": N - 2 if defect == 2 else N - 1,
        "constant_defect": defect,
        "bottom_area_m": bottom,
        "top_area_M": top,
        "vertex_count": N - 7,
        "target_form": target_form,
        "area_statistic_terms_in_size_increasing_order": expected,
        "forced_exactly_for_odd_n_at_least_five": True,
        "general_string_criterion_compatible": True,
        "complete_target_decomposition_claimed": False,
    }
    if check_actual_paths:
        result.update(_check_actual_path_edges(n, members))
    else:
        result["actual_path_saturation_checked"] = False
    return result


@functools.lru_cache(maxsize=None)
def _five_chains(n: int) -> tuple[tuple[Partition, ...], ...]:
    """The five selected chains, with direct and structural disjointness checks."""
    validate_order(n)
    tail = zdl.principal_tail_chain(n - 1)
    zero = tuple(zdl.chain_from_tail(n, tail))
    unit = tuple(udl.chain_from_tail(n, tail))
    third = tuple(bt.third_chain(n))
    alternate = tuple(alternate_defect_two_chain(n))
    three = tuple(defect_three_chain(n))
    chains = (zero, unit, third, alternate, three)
    N = n * n
    require([len(c) for c in chains] == [N + 1, N - 3, N - 5, N - 7, N - 7],
            (n, "five chain lengths"))
    for i, left in enumerate(chains):
        for right in chains[:i]:
            require(not (set(left) & set(right)), (n, "partition-chain collision"))

    # Principal-tail comparisons used in the arbitrary-order avoidance proof.
    # At tail sizes (n-1)^2-1,-2,-3 the first part remains 2n-3; at the
    # penultimate rank its second part is 2n-5.
    require(tail[-1][0] == tail[-2][0] == tail[-3][0] == 2 * n - 3 and
            tail[-2][1] == 2 * n - 5, (n, tail[-3:]))
    a, b = alternate_defect_two_boundary(n)
    require(a[1] == 2 * n - 4 and b[1:] != tail[-2],
            (n, "alternate principal avoidance"))
    boundary3 = defect_three_boundary(n)
    require(boundary3[1][1] == boundary3[2][1] == 2 * n - 5 and
            boundary3[3][1] == 2 * n - 4 and
            boundary3[4][1] == 2 * n - 3 and boundary3[4][2] == 2 * n - 6,
            (n, "defect-three principal avoidance"))
    return chains


def five_chains(n: int) -> list[list[Partition]]:
    return [list(chain) for chain in _five_chains(n)]


def minimal_nine_point_certificate(n: int) -> dict:
    """Sharp support bound for five pairwise-disjoint realizations of simple extensions."""
    validate_order(n)
    N = n * n
    # Two disjoint defect-two strings both occupy sizes N-3,N-2.  At N-3 only
    # E_{n,2} is unmodified; at N-2 no simple defect-two vertex exists.  The
    # original third string also occupies N-1.  A disjoint defect-three string
    # adds five further modified vertices of sizes N-5,...,N-1.
    require(dtt.extremal_partition(n, 2) == bt.row_bounds(n) and
            dtt.extremal_partition(n, 3) == defect_three_interior(n)[-1],
            (n, "unique extremal inputs"))
    support = nine_point_support(n)
    corrections = [transport_parameters(n, p)["defect_correction"] for p in support]
    require(corrections == [1, 2, 1, 1, 1, 2, 3, 3, 3], (n, corrections))
    return {
        "n": n,
        "two_defect_two_strings_require_at_least": 4,
        "one_disjoint_defect_three_string_requires_at_least": 5,
        "minimum_relabelled_vertex_count": 9,
        "selected_support": [list(p) for p in support],
        "selected_support_size": len(support),
        "selected_support_attains_lower_bound": True,
        "support_locations_are_not_forced_for_other_models": True,
        "uniqueness_of_minimal_support_not_claimed": True,
        "old_two_point_model_is_sufficient_for_five_disjoint_strings": False,
    }


def five_string_certificate(n: int, check_actual_paths: bool = True) -> dict:
    """Check the disjoint five-string union and its coefficient multiplicities."""
    validate_order(n)
    require(type(check_actual_paths) is bool, check_actual_paths)
    chains = five_chains(n)
    zero, unit, third, alternate, three = chains
    tail = zdl.principal_tail_chain(n - 1)
    longest = zdl.longest_chain_certificate(n, tail, check_actual_paths=False)
    second = udl.second_string_certificate(n, tail, check_actual_paths=False)
    third_record = bt.third_string_certificate(n, check_actual_paths=False)
    alternate_record = new_string_certificate(
        n, "alternate_defect_two", check_actual_paths=False)
    three_record = new_string_certificate(n, "defect_three", check_actual_paths=False)
    records = [longest, second, third_record, alternate_record, three_record]
    require(all(row.get("target_string_compatible", True) for row in records),
            (n, "string compatibility"))
    N = n * n
    defects = [0, 1, 2, 2, 3]
    terms = []
    for members, defect in zip(chains, defects):
        terms.extend([[N - sum(p), sum(p) - 2 * defect] for p in members])
    counts = collections.Counter(map(tuple, terms))
    expected = []
    for m, length in ((0, N + 1), (1, N - 3), (1, N - 5),
                      (2, N - 7), (1, N - 7)):
        # Size-increasing chain order reverses the usual area-increasing string.
        top = N if m == 0 and length == N + 1 else N - 3 if length == N - 3 else N - 6 if m == 2 else N - 5 if length == N - 5 else N - 7
        expected.extend([[top - j, m + j] for j in range(length)])
    require(collections.Counter(map(tuple, expected)) == counts,
            (n, "five-string aggregate"))
    require(len(terms) == 5 * N - 21, (n, len(terms)))
    # The two defect-two strings intentionally contribute coefficient two on
    # their common (area,s) support.  This is distinct from sharing path vertices.
    require(max(counts.values()) == 2 and
            all(count <= 2 for count in counts.values()),
            (n, "unexpected aggregate multiplicity"))
    result = {
        "n": n,
        "parity": "odd" if n % 2 else "even",
        "all_five_are_forced": bool(n % 2),
        "forced_string_labels": [row["label"] for row in tdp.forced_strings(n)],
        "chain_digest_sha256": [_digest_json(c) for c in chains],
        "vertex_counts": [len(c) for c in chains],
        "total_vertex_count": 5 * N - 21,
        "partition_chains_pairwise_disjoint": True,
        "actual_path_chains_pairwise_disjoint": True,
        "joint_target_form": "[n^2+1]+qt[n^2-3]+qt[n^2-5]+(qt)^2[n^2-7]+qt[n^2-7]",
        "joint_area_statistic_terms_with_multiplicity": terms,
        "joint_term_multiplicities": [
            [list(term), count] for term, count in sorted(counts.items())
        ],
        "joint_term_digest_sha256": _digest_json(terms),
        "complete_target_decomposition_claimed": False,
    }
    if check_actual_paths:
        word_sets = []
        for label, members in zip(("zero", "unit", "third", "alternate", "three"), chains):
            checked = _check_actual_path_edges(n, list(members))
            words = set(checked["path_words_in_area_increasing_order"])
            require(len(words) == len(members), (n, label, "path collision within chain"))
            for previous in word_sets:
                require(not (words & previous), (n, label, "actual-path collision"))
            word_sets.append(words)
            result[f"{label}_actual_path_saturation_checked"] = True
            result[f"{label}_actual_path_digest_sha256"] = checked["path_digest_sha256"]
    return result


def exhaustive_support_regression(max_n: int = 8) -> dict:
    """Exhaust every fitted vertex and compare simple with nine-point transport."""
    require(type(max_n) is int and 5 <= max_n <= 8, max_n)
    orders = []
    for n in range(5, max_n + 1):
        differences = []
        layer_two = []
        layer_three = []
        for partition in zdl.fitted_with_zero(n):
            row = transport_parameters(n, partition)
            if row["defect_correction"]:
                differences.append(partition)
            if row["simple_defect"] == 2:
                layer_two.append(partition)
            if row["simple_defect"] == 3:
                layer_three.append(partition)
        require(set(differences) == set(nine_point_support(n)),
                (n, "exhaustive support mismatch"))
        require(set(alternate_defect_two_interior(n)) <= set(layer_two) and
                set(defect_three_interior(n)) <= set(layer_three),
                (n, "interior layer membership"))
        orders.append({
            "n": n,
            "fitted_vertices_exhausted": len(zdl.fitted_with_zero(n)),
            "transport_difference_count": len(differences),
            "transport_differences_are_exactly_nine_point_support": True,
            "simple_defect_two_vertex_count": len(layer_two),
            "simple_defect_three_vertex_count": len(layer_three),
            "alternate_defect_two_interior_checked": True,
            "defect_three_interior_checked": True,
        })
    return {
        "orders": orders,
        "orders_checked": [5, max_n],
        "all_transport_differences_are_exactly_nine_point_support": True,
    }


def formula_order_certificate(n: int) -> dict:
    """Check closed forms without repeating the generic actual-path certificates."""
    validate_order(n)
    N = n * n
    chains = _five_chains(n)
    require([len(c) for c in chains] == [N + 1, N - 3, N - 5, N - 7, N - 7],
            (n, "formula lengths"))
    entry_sizes = [0, 3, 5, 6, 7]
    for members, entry in zip(chains, entry_sizes):
        require(all(sum(p) == entry + k for k, p in enumerate(members)),
                (n, entry, "formula consecutive sizes"))
    defects = [0, 1, 2, 2, 3]
    terms = [[N - sum(p), sum(p) - 2 * defect]
             for members, defect in zip(chains, defects) for p in members]
    require(len(terms) == 5 * N - 21, (n, "formula term count"))
    counts = collections.Counter(map(tuple, terms))
    require(all(value <= 2 for value in counts.values()),
            (n, "formula term multiplicity"))
    minimum = minimal_nine_point_certificate(n)
    return {
        "n": n,
        "parity": "odd" if n % 2 else "even",
        "all_five_are_forced": bool(n % 2),
        "chain_lengths": [len(c) for c in chains],
        "total_vertex_count": len(terms),
        "unique_area_statistic_terms": len(counts),
        "maximum_term_multiplicity": max(counts.values()),
        "minimum_relabelled_vertices": minimum["minimum_relabelled_vertex_count"],
        "five_partition_chains_disjoint": True,
        "five_actual_path_chains_disjoint": True,
        "actual_path_disjointness_reason": "injective global partition/path bijection",
        "chain_digest_sha256": [_digest_json(c) for c in chains],
        "joint_term_digest_sha256": _digest_json(terms),
    }


def build_analysis(max_n: int = 8, formula_max_n: int = 40) -> dict:
    """Build the deterministic, target-free Round-72 witness."""
    require(type(max_n) is int and 5 <= max_n <= 8, max_n)
    require(type(formula_max_n) is int and max_n <= formula_max_n <= 200,
            (max_n, formula_max_n))
    detailed = []
    for n in range(5, max_n + 1):
        detailed.append({
            "alternate_defect_two": new_string_certificate(
                n, "alternate_defect_two", check_actual_paths=True),
            "defect_three": new_string_certificate(
                n, "defect_three", check_actual_paths=True),
            "minimum": minimal_nine_point_certificate(n),
            "five_strings": five_string_certificate(n, check_actual_paths=True),
        })
    formulas = [formula_order_certificate(n)
                for n in range(max_n + 1, formula_max_n + 1)]
    regression = exhaustive_support_regression(max_n)
    odd_detailed = [n for n in range(5, max_n + 1) if n % 2]
    return {
        "metadata": {
            "witness_kind": "five-string-boundary-transport-round72-v1",
            "round": 72,
            "date": "2026-12-01",
            "construction_reads_target_coefficients": False,
            "target_file_read_by_build_or_verify": False,
            "solver_used_by_build_or_verify": False,
            "general_proof": "文档/定理/五弦联合与九点边界运输.md",
            "two_new_strings_realized_by_disjoint_chains": True,
            "five_forced_strings_disjointly_realized_for_odd_n_at_least_five": True,
            "minimum_nine_relabelled_vertices_proved": True,
            "selected_nine_point_support_attains_minimum": True,
            "model_is_defined_without_target_coefficients": True,
            "naturalness_proved": False,
            "complete_target_string_decomposition_constructed": False,
            "even_order_fourth_row_uniqueness_claimed": False,
            "simple_candidate_global_exclusion_withdrawn": False,
            "C002_proved": False,
            "C002_disproved": False,
            "natural_area_partner_found": False,
            "original_problem_solved": False,
        },
        "generation": {
            "detailed_actual_path_orders": [5, max_n],
            "additional_formula_orders": [max_n + 1, formula_max_n],
            "exhaustive_support_orders": [5, max_n],
            "scope": "explicit chains for n>=5; all five are forced exactly for odd n>=5",
        },
        "general_formulas": {
            "alternate_defect_two": "start (3,2,1); detour with third part b_3-1; final first/second transport",
            "defect_three": "fill E_{n,3} from (4,3); then three first-row and two second-row covers",
            "support_size": "2 Round-71 points + 2 alternate defect-two points + 5 defect-three points = 9",
            "chain_lengths": "N+1,N-3,N-5,N-7,N-7",
            "total_vertex_count": "5N-21",
            "joint_polynomial": "[N+1]+qt[N-3]+qt[N-5]+(qt)^2[N-7]+qt[N-7]",
            "minimum_modification_support": "9 vertices; locations not claimed unique",
        },
        "detailed_orders": detailed,
        "additional_formula_orders": formulas,
        "exhaustive_support_regression": regression,
        "summary": {
            "detailed_orders_checked": [5, max_n],
            "formula_orders_checked": [5, formula_max_n],
            "odd_detailed_orders_with_five_forced_strings": odd_detailed,
            "fitted_vertices_exhausted": sum(
                row["fitted_vertices_exhausted"] for row in regression["orders"]
            ),
            "minimum_relabelled_vertex_count": 9,
            "selected_nine_point_support_attains_minimum": True,
            "two_new_strings_jointly_realized": True,
            "five_strings_jointly_realized": True,
            "five_strings_are_forced_for_odd_orders": True,
            "complete_target_string_decomposition": False,
            "natural_area_partner_found": False,
            "original_problem_solved": False,
        },
    }


def verify_witness(path: str | Path) -> dict:
    raw = json.loads(Path(path).read_text(encoding="utf-8"))
    generation = raw.get("generation", {})
    maximum = generation.get("detailed_actual_path_orders", [None, None])[1]
    formula_maximum = generation.get("additional_formula_orders", [None, None])[1]
    rebuilt = build_analysis(maximum, formula_maximum)
    require(raw == rebuilt, "saved witness differs from deterministic reconstruction")
    return rebuilt["summary"]


def main() -> None:
    if not __debug__:
        raise VerificationError("optimized mode is refused; explicit checks must remain active")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--max-n", type=int, default=8)
    parser.add_argument("--formula-max-n", type=int, default=40)
    parser.add_argument("--output")
    parser.add_argument("--verify")
    parser.add_argument("--force", action="store_true")
    args = parser.parse_args()
    if args.verify:
        print(json.dumps(verify_witness(args.verify), ensure_ascii=False, indent=2))
        return
    output = Path(args.output) if args.output else None
    if output is not None and output.exists() and not args.force:
        raise VerificationError("refusing to overwrite an existing output without --force")
    result = build_analysis(args.max_n, args.formula_max_n)
    text = json.dumps(result, ensure_ascii=False, indent=2) + "\n"
    if output is None:
        print(text)
    else:
        output.write_text(text, encoding="utf-8")
        print(json.dumps({"output": str(output),
                          "sha256": hashlib.sha256(text.encode()).hexdigest()}, indent=2))


if __name__ == "__main__":
    main()
