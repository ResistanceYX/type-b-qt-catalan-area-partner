#!/usr/bin/env python3
"""E-slack coordinates, iterated NDN lifts and isolated area-fiber tops.

General results are proved in 成果.md §33.  This module reads no target
coefficients, calls no solver and does not change the committed chain family.
Finite regressions support transcription checks, not general existence claims
beyond the documented constructions.
"""

from __future__ import annotations

import argparse
import hashlib
import json
import math
from fractions import Fraction
from pathlib import Path
from typing import Sequence

from typeb.coordinates import ndn_coordinates as nd
from typeb.core import research


class VerificationError(ValueError):
    """An explicit coordinate, construction or saved-witness check failed."""


def require(condition: bool, message: object) -> None:
    if not condition:
        raise VerificationError(message)


def _fraction(value: int | Fraction) -> Fraction:
    require(isinstance(value, (int, Fraction)), value)
    return Fraction(value)


def validate_slack(n: int, e: int, values: Sequence[int], ndn: bool = False) -> tuple[int, ...]:
    """Validate ordinary E-slack u, or NDN slack v=u-1."""
    require(type(n) is int and type(e) is int and type(ndn) is bool, (n, e, ndn))
    if ndn:
        require(n >= 2 and 1 <= e <= n - 1, (n, e))
    else:
        require(n >= 1 and 0 <= e <= n, (n, e))
    require(isinstance(values, (tuple, list)) and len(values) == e, (n, e, values))
    u = tuple(values)
    require(all(type(value) is int and value >= 0 for value in u), (n, e, u))
    if e == 0:
        return u
    require(all(u[j + 1] >= u[j] - 1 for j in range(e - 1)), (n, e, u))
    upper = 2 * (n - e) - (2 if ndn else 0)
    require(u[-1] <= upper, (n, e, u, upper))
    return u


def slack_from_signature(a: Sequence[int], ndn: bool = False) -> tuple[int, ...]:
    """Convert an N-block signature to E-slack coordinates."""
    a = tuple(a)
    if ndn:
        n = nd.signature_order(a)
        nd.validate_ndn_signature(n, a)
    else:
        nd.word_from_signature(a)
        n = nd.signature_order(a)
    e = len(a) - 1
    if e == 0:
        require(not ndn and a == (2 * n,), (n, a))
        return ()
    prefixes = []
    total = 0
    for value in a[:-1]:
        total += value
        prefixes.append(total)
    shift = 2 if ndn else 1
    u = tuple(prefixes[j] - (j + shift) for j in range(e))
    return validate_slack(n, e, u, ndn=ndn)


def signature_from_slack(n: int, e: int, values: Sequence[int], ndn: bool = False) -> tuple[int, ...]:
    """Reconstruct the unique N-block signature from E-slack coordinates."""
    u = validate_slack(n, e, values, ndn=ndn)
    if e == 0:
        return (2 * n,)
    first = (2 if ndn else 1) + u[0]
    internal = [1 + u[j] - u[j - 1] for j in range(1, e)]
    last = 2 * (n - e) - (1 if ndn else 0) - u[-1]
    a = (first, *internal, last)
    if ndn:
        nd.validate_ndn_signature(n, a)
    else:
        nd.word_from_signature(a)
    return a


def area_from_slack(n: int, e: int, values: Sequence[int], ndn: bool = False) -> int:
    u = validate_slack(n, e, values, ndn=ndn)
    if e == 0:
        return n * n
    return (n - e) ** 2 + sum(u) + (e if ndn else 0)


def stable_slack_equation(
    n: int, e: int, v: Sequence[int], m: int, r: int | Fraction
) -> bool:
    """NDN stable top screen: V+2r+m=e*(2n-e-1), not an existence assertion."""
    v = validate_slack(n, e, v, ndn=True)
    require(type(m) is int and m >= 0, m)
    r = _fraction(r)
    return sum(v) + 2 * r + m == e * (2 * n - e - 1)


def transferred_slack(
    n: int, e: int, values: Sequence[int], edge: int, direction: int, ndn: bool = False
) -> tuple[int, ...]:
    """Move one unit across edge j=(j,j+1), without requiring legality of the result."""
    u = validate_slack(n, e, values, ndn=ndn)
    require(type(edge) is int and 0 <= edge < e - 1 and direction in (-1, 1), (edge, direction))
    w = list(u)
    w[edge] -= direction
    w[edge + 1] += direction
    return tuple(w)


def legal_adjacent_transfers(
    n: int, e: int, values: Sequence[int], ndn: bool = False
) -> list[tuple[int, int, tuple[int, ...]]]:
    """All legal moves by the adjacent-slide generators, in fixed edge/direction order."""
    u = validate_slack(n, e, values, ndn=ndn)
    result = []
    for edge in range(e - 1):
        for direction in (1, -1):
            w = transferred_slack(n, e, u, edge, direction, ndn=ndn)
            try:
                validate_slack(n, e, w, ndn=ndn)
            except VerificationError:
                continue
            result.append((edge, direction, w))
    return result


def signature_slide(a: Sequence[int], i: int, ndn: bool = False) -> tuple[int, ...]:
    """Apply a-e_i+2e_(i+1)-e_(i+2), requiring a legal result."""
    a = tuple(a)
    n = nd.signature_order(a)
    e = len(a) - 1
    require(type(i) is int and 0 <= i < e - 1, (a, i))
    b = list(a)
    b[i] -= 1
    b[i + 1] += 2
    b[i + 2] -= 1
    b = tuple(b)
    if ndn:
        nd.validate_ndn_signature(n, b)
    else:
        nd.word_from_signature(b)
    return b


def iterated_signature(b: Sequence[int], steps: int) -> tuple[int, ...]:
    """Top signature after steps NDN lifts: add one to both end blocks per step."""
    b = tuple(b)
    nd.word_from_signature(b)
    n0 = nd.signature_order(b)
    e = len(b) - 1
    require(e >= 1 and type(steps) is int and steps >= 0, (b, steps))
    a = list(b)
    a[0] += steps
    a[-1] += steps
    a = tuple(a)
    if steps:
        nd.validate_ndn_signature(n0 + steps, a)
    return a


def iterated_parameters(
    n0: int, e: int, m: int, length: int, r: int | Fraction, steps: int
) -> dict:
    """Closed form after steps lifts; chain existence does not depend on integer r."""
    require(all(type(value) is int for value in (n0, e, m, length, steps)),
            (n0, e, m, length, steps))
    require(n0 >= 1 and 1 <= e <= n0 and m >= 0 and length >= 1 and steps >= 0,
            (n0, e, m, length, steps))
    r = _fraction(r)
    require(r >= 0 and r.denominator in (1, 2), r)
    require(length == n0 * n0 + 1 - 2 * r - 2 * m, (n0, e, m, length, r))
    delta = steps * (2 * n0 - e) + steps * steps
    new_n = n0 + steps
    new_r = r + Fraction(steps * e, 2)
    new_length = length + delta
    require(new_length == new_n * new_n + 1 - 2 * new_r - 2 * m,
            (n0, e, m, length, r, steps))
    return {
        "n": new_n,
        "m": m,
        "L": new_length,
        "r": new_r,
        "k": m + new_r,
        "delta": delta,
        "top_area": m + new_length - 1,
        "integer_r": new_r.denominator == 1,
        "integrality_congruence": (2 * r + steps * e) % 2 == 0,
    }


def iterated_root_row_lengths(b: Sequence[int], steps: int) -> tuple[int, ...]:
    b = tuple(b)
    require(type(steps) is int and steps >= 1, (b, steps))
    a = iterated_signature(b, steps)
    rows = nd.root_rows(nd.signature_order(a), a)
    expected = (b[0] + steps - 1, *b[1:-1], b[-1] + steps)
    require(tuple(map(len, rows)) == expected, (b, steps, rows, expected))
    return expected


def iterated_linear_extension_count(b: Sequence[int], steps: int, first_nn: bool = False) -> int:
    lengths = list(iterated_root_row_lengths(b, steps))
    total = sum(lengths)
    if first_nn:
        require(lengths[0] >= 1, (b, steps, lengths))
        lengths[0] -= 1
        total -= 1
    return math.factorial(total) // math.prod(math.factorial(size) for size in lengths)


def isolated_top_family(e: int) -> dict:
    """Two same-area NDN tops; the first has no legal adjacent slack transfer."""
    require(type(e) is int and e >= 5, e)
    n = e + 1
    isolated = (2, 2, 1) + (0,) * (e - 3)
    other = (0, 2, 2, 1) + (0,) * (e - 4)
    a = signature_from_slack(n, e, isolated, ndn=True)
    b = signature_from_slack(n, e, other, ndn=True)
    area = area_from_slack(n, e, isolated, ndn=True)
    require(area == area_from_slack(n, e, other, ndn=True) == e + 6, (e, a, b, area))
    require(a != b and not legal_adjacent_transfers(n, e, isolated, ndn=True), (e, a))
    return {
        "n": n,
        "e": e,
        "area": area,
        "isolated_slack": isolated,
        "other_slack": other,
        "isolated_signature": a,
        "other_signature": b,
        "other_legal_moves": len(legal_adjacent_transfers(n, e, other, ndn=True)),
    }


def interval_words(n: int, a: Sequence[int], verify_covers: bool = False) -> list[str]:
    """One deterministic saturated NDN interval, generated only from root coordinates."""
    a = tuple(a)
    order = nd.round_robin_order(a)
    rows = nd.root_rows(n, a)
    row_of = {cell: row for row, cells in enumerate(rows) for cell in cells}
    counts = [0] * len(a)
    words = [nd.root_count_word(a, counts)]
    for cell in order:
        row = row_of[cell]
        counts[row] += 1
        words.append(nd.root_count_word(a, counts))
    require(words[0] == nd.ndn_endpoints(n, a)[0]
            and words[-1] == nd.ndn_endpoints(n, a)[1], (n, a))
    if verify_covers:
        for lower, upper in zip(words, words[1:]):
            require(upper in research.local_covers(lower), (n, a, lower, upper))
    return words


def _hash_word(digest: "hashlib._Hash", word: str) -> None:
    digest.update(word.encode("ascii"))
    digest.update(b"\0")


def verify_area_slack(max_n: int = 9) -> list[dict]:
    require(type(max_n) is int and max_n >= 1, max_n)
    reports = []
    for n in range(1, max_n + 1):
        paths = research.enumerate_paths(n)
        slack_digest = hashlib.sha256()
        slides = 0
        for word in paths:
            a = nd.signature(word)
            e = len(a) - 1
            u = slack_from_signature(a)
            require(signature_from_slack(n, e, u) == a, (n, word, a, u))
            actual = research.area(word)
            require(area_from_slack(n, e, u) == actual, (n, word, a, u, actual))
            slack_digest.update(json.dumps(list(u), separators=(",", ":")).encode("ascii"))
            slack_digest.update(b"\0")
            for edge, direction, w in legal_adjacent_transfers(n, e, u):
                b = list(a)
                b[edge] -= direction
                b[edge + 1] += 2 * direction
                b[edge + 2] -= direction
                b = tuple(b)
                nd.word_from_signature(b)
                require(slack_from_signature(b) == w, (n, a, edge, direction, b, w))
                slides += 1
            require(research.area("NE" + word) == actual, (n, word, actual))
        reports.append({
            "n": n,
            "paths_checked": len(paths),
            "slack_roundtrips_checked": len(paths),
            "legal_adjacent_slides_checked": slides,
            "NE_prefix_area_preserved": True,
            "slack_sha256": slack_digest.hexdigest(),
            "finite_regression_not_general_proof": True,
        })
    if max_n == 9:
        require(sum(row["paths_checked"] for row in reports) == 66196, reports)
    return reports


def verify_ndn_slack(max_n: int = 9) -> list[dict]:
    require(type(max_n) is int and max_n >= 2, max_n)
    by_order = {n: [] for n in range(2, max_n + 1)}
    for n, a in nd.admissible_signatures(max_n):
        by_order[n].append(a)
    reports = []
    for n, signatures in by_order.items():
        digest = hashlib.sha256()
        stable_cases = slides = 0
        for a in signatures:
            e = len(a) - 1
            v = slack_from_signature(a, ndn=True)
            require(signature_from_slack(n, e, v, ndn=True) == a, (n, a, v))
            old_a = (a[0] - 1,) + a[1:-1] + (a[-1] - 1,)
            old_word = nd.word_from_signature(old_a)
            require(slack_from_signature(old_a) == v, (n, a, old_a, v))
            lower, upper = nd.ndn_endpoints(n, a)
            old_area = research.area(old_word)
            R = 2 * n - e - 1
            require(research.area(lower) == old_area, (n, a, lower, old_area))
            require(research.area(upper) == old_area + R, (n, a, upper, old_area, R))
            require(area_from_slack(n, e, v, ndn=True) == research.area(upper), (n, a, v))
            for m in range(3):
                for r in range(5):
                    require(stable_slack_equation(n, e, v, m, r)
                            == nd.stable_endpoint_equation(a, m, r), (n, a, v, m, r))
                    stable_cases += 1
            for edge, direction, w in legal_adjacent_transfers(n, e, v, ndn=True):
                b = list(a)
                b[edge] -= direction
                b[edge + 1] += 2 * direction
                b[edge + 2] -= direction
                b = tuple(b)
                nd.validate_ndn_signature(n, b)
                require(slack_from_signature(b, ndn=True) == w, (n, a, edge, direction, b, w))
                slides += 1
            digest.update(json.dumps([list(a), list(v)], separators=(",", ":")).encode("ascii"))
            digest.update(b"\0")
        reports.append({
            "n": n,
            "NDN_tops_checked": len(signatures),
            "stable_screen_comparisons": stable_cases,
            "legal_adjacent_slides_checked": slides,
            "endpoint_area_identity_checked": True,
            "signature_slack_sha256": digest.hexdigest(),
            "finite_regression_not_general_proof": True,
        })
    if max_n == 9:
        require(sum(row["NDN_tops_checked"] for row in reports) == 17568, reports)
    return reports


def verify_iterated_chains(base_max_n: int = 6, steps: int = 3) -> list[dict]:
    """Build actual chains from singleton bases, without adding them to the official family."""
    require(type(base_max_n) is int and 1 <= base_max_n <= 6, base_max_n)
    require(type(steps) is int and 1 <= steps <= 4, steps)
    reports = []
    for n0 in range(1, base_max_n + 1):
        digest = hashlib.sha256()
        bases = chains = states = edges = 0
        for old in research.enumerate_paths(n0):
            b = nd.signature(old)
            e = len(b) - 1
            if e == 0:
                continue
            bases += 1
            chain = [old]
            m = research.area(old)
            r0 = Fraction(n0 * n0 - 2 * m, 2)
            for ell in range(1, steps + 1):
                n = n0 + ell
                a = iterated_signature(b, ell)
                extension = interval_words(n, a)
                prefixed = ["NE" + word for word in chain[:-1]]
                for previous, current in zip(chain[:-1], prefixed):
                    require(research.area(previous) == research.area(current),
                            (n0, old, ell, previous, current))
                new_chain = prefixed + extension
                R = 2 * n - e - 1
                require(len(new_chain) == len(chain) + R, (n0, old, ell))
                require([research.area(word) for word in new_chain]
                        == list(range(m, m + len(new_chain))), (n0, old, ell))
                for lower, upper in zip(new_chain, new_chain[1:]):
                    require(upper in research.local_covers(lower), (n0, old, ell, lower, upper))
                require(nd.signature(new_chain[-1]) == a, (n0, old, ell, new_chain[-1], a))
                delta = ell * (2 * n0 - e) + ell * ell
                require(len(new_chain) == 1 + delta, (n0, old, ell, len(new_chain), delta))
                r = r0 + Fraction(ell * e, 2)
                require(len(new_chain) == n * n + 1 - 2 * r - 2 * m,
                        (n0, old, ell, len(new_chain), r, m))
                for word in new_chain:
                    _hash_word(digest, word)
                digest.update(b"CHAIN\0")
                chain = new_chain
                chains += 1
                states += len(chain)
                edges += len(chain) - 1
        reports.append({
            "base_order": n0,
            "singleton_bases_checked": bases,
            "iterated_chains_checked": chains,
            "path_states_checked": states,
            "cover_edges_checked": edges,
            "chain_words_sha256": digest.hexdigest(),
            "official_chain_family_changed": False,
            "finite_regression_not_general_proof": True,
        })
    if base_max_n == 6 and steps == 3:
        require(sum(row["singleton_bases_checked"] for row in reports) == 1268, reports)
        require(sum(row["iterated_chains_checked"] for row in reports) == 3804, reports)
        require(sum(row["path_states_checked"] for row in reports) == 76810, reports)
        require(sum(row["cover_edges_checked"] for row in reports) == 73006, reports)
    return reports


def verify_parameter_closed_forms(max_n0: int = 12, max_steps: int = 30) -> list[dict]:
    require(type(max_n0) is int and max_n0 >= 2, max_n0)
    require(type(max_steps) is int and max_steps >= 2, max_steps)
    reports = []
    for n0 in range(2, max_n0 + 1):
        checked = integral = half_integral = 0
        for e in range(1, n0 + 1):
            for m in range(4):
                for twice_r in range(0, 15):
                    r = Fraction(twice_r, 2)
                    length = n0 * n0 + 1 - 2 * r - 2 * m
                    if length < 1 or length.denominator != 1:
                        continue
                    length = int(length)
                    for steps in range(max_steps + 1):
                        row = iterated_parameters(n0, e, m, length, r, steps)
                        delta = steps * (2 * n0 - e) + steps * steps
                        require(row["n"] == n0 + steps and row["delta"] == delta, row)
                        require(row["L"] == length + delta
                                and row["r"] == r + Fraction(steps * e, 2), row)
                        require(row["integer_r"] == row["integrality_congruence"], row)
                        checked += 1
                        integral += int(row["integer_r"])
                        half_integral += int(not row["integer_r"])
        reports.append({
            "base_order": n0,
            "closed_form_records_checked": checked,
            "integral_r_records": integral,
            "half_integral_r_records": half_integral,
            "integrality_test": "(2*r0+steps*e) mod 2 == 0",
            "chain_existence_requires_integral_r": False,
        })
    return reports


def _fiber_components(n: int, e: int, area: int) -> tuple[int, list[int]]:
    vectors = {}
    for order, a in nd.admissible_signatures(n):
        if order == n and len(a) == e + 1 and nd.area_from_signature(n, a) == area:
            v = slack_from_signature(a, ndn=True)
            vectors[v] = a
    unseen = set(vectors)
    sizes = []
    while unseen:
        seed = min(unseen)
        unseen.remove(seed)
        queue = [seed]
        component = {seed}
        for v in queue:
            for _, _, w in legal_adjacent_transfers(n, e, v, ndn=True):
                if w in unseen:
                    unseen.remove(w)
                    component.add(w)
                    queue.append(w)
        sizes.append(len(component))
    return len(vectors), sorted(sizes, reverse=True)


def verify_isolated_fibers(max_e: int = 30, exhaustive_component_max_e: int = 9) -> dict:
    require(type(max_e) is int and max_e >= 5, max_e)
    require(type(exhaustive_component_max_e) is int
            and 5 <= exhaustive_component_max_e <= 9, exhaustive_component_max_e)
    digest = hashlib.sha256()
    records = []
    for e in range(5, max_e + 1):
        row = isolated_top_family(e)
        require(row["other_legal_moves"] >= 1, row)
        records.append(row)
        digest.update(json.dumps([list(row["isolated_signature"]), list(row["other_signature"])],
                                 separators=(",", ":")).encode("ascii"))
        digest.update(b"\0")
    components = []
    for e in range(5, exhaustive_component_max_e + 1):
        size, sizes = _fiber_components(e + 1, e, e + 6)
        isolated = isolated_top_family(e)
        require(size >= 2 and 1 in sizes, (e, size, sizes))
        components.append({
            "e": e,
            "n": e + 1,
            "area": e + 6,
            "fiber_size": size,
            "adjacent_slide_component_sizes": sizes,
            "isolated_signature": list(isolated["isolated_signature"]),
        })
    return {
        "general_family_records_checked": len(records),
        "max_e": max_e,
        "all_have_no_legal_adjacent_transfer_from_isolated_top": True,
        "all_have_a_distinct_same_area_legal_NDN_top": True,
        "family_signatures_sha256": digest.hexdigest(),
        "small_fiber_components": components,
        "does_not_exclude_global_or_cross_E_moves": True,
        "finite_components_not_general_proof": True,
    }


def representative_examples() -> dict:
    smallest = isolated_top_family(5)
    old = "NENN"
    b = nd.signature(old)
    require(b == (1, 2) and research.area(old) == 1, (old, b, research.area(old)))
    iteration = []
    for steps in (0, 1, 2):
        if steps == 0:
            row = {"steps": 0, "n": 2, "signature": list(b), "L": 1, "r": "1", "top_area": 1}
        else:
            parameters = iterated_parameters(2, 1, 1, 1, 1, steps)
            a = iterated_signature(b, steps)
            require(research.area(nd.word_from_signature(a)) == parameters["top_area"],
                    (steps, a, parameters))
            row = {
                "steps": steps,
                "n": parameters["n"],
                "signature": list(a),
                "L": parameters["L"],
                "r": str(parameters["r"]),
                "top_area": parameters["top_area"],
                "root_row_lengths": list(iterated_root_row_lengths(b, steps)),
                "linear_extensions": iterated_linear_extension_count(b, steps),
            }
        iteration.append(row)
    require(iteration[1]["r"] == "3/2" and iteration[2]["r"] == "2", iteration)
    return {
        "smallest_disconnected_fiber": {
            key: (list(value) if isinstance(value, tuple) else value)
            for key, value in smallest.items()
        },
        "odd_E_two_step_example": {
            "base_word": old,
            "base_m": 1,
            "records": iteration,
            "odd_step_chain_exists_with_half_integer_r": True,
        },
    }


def build_analysis(
    max_n: int = 9,
    iteration_base_max_n: int = 6,
    iteration_steps: int = 3,
    parameter_max_n0: int = 12,
    parameter_steps: int = 30,
    isolated_max_e: int = 30,
    component_max_e: int = 9,
) -> dict:
    require(max_n >= 2 and 1 <= iteration_base_max_n <= 6
            and 1 <= iteration_steps <= 4 and parameter_max_n0 >= 2
            and parameter_steps >= 2 and isolated_max_e >= 5
            and 5 <= component_max_e <= 9, "invalid regression ranges")
    return {
        "metadata": {
            "witness_kind": "E_slack_iterated_NDN",
            "round": 29,
            "updated_on": "2026-11-29",
            "construction_reads_target_coefficients": False,
            "solver_used": False,
            "general_results": [
                "Ordinary legal paths have E-slack coordinates with area=(n-e)^2+sum(u).",
                "NDN tops use v=u-1; lower and old top have equal area and upper is R layers higher.",
                "The stable NDN top screen is V+2r+m=e*(2n-e-1).",
                "Any fixed-E NDN lift can be iterated with explicit top, length and parameter formulas.",
                "Integer r is governed exactly by 2*r0+steps*e modulo 2 and is not needed for chain existence.",
                "For every e>=5 an explicit same-area NDN fiber has an isolated top under adjacent slides.",
            ],
            "ranges": {
                "area_and_NDN_max_n": max_n,
                "iteration_base_max_n": iteration_base_max_n,
                "iteration_steps": iteration_steps,
                "parameter_max_n0": parameter_max_n0,
                "parameter_steps": parameter_steps,
                "isolated_max_e": isolated_max_e,
                "component_max_e": component_max_e,
            },
            "finite_regressions_are_not_general_proofs": True,
            "new_chains_added_to_official_family": 0,
            "chain_count_or_coverage_changed": False,
            "iterated_chains_require_integral_r": False,
            "adjacent_slides_connect_every_area_fiber": False,
            "isolated_example_excludes_global_or_cross_E_moves": False,
            "stable_endpoint_test_proves_chain_existence": False,
            "complete_stable_zone": False,
            "complete_path_decomposition": False,
            "natural_area_partner_found": False,
            "evidence_boundary": (
                "General statements follow from the E-slack bijection, the established NDN root "
                "construction and explicit move checks. Iterated chains from different shuffles "
                "share endpoints and are not counted as disjoint additions. The isolated family "
                "only obstructs adjacent-slide connectivity, not global top replacement or other "
                "recurrences. No target coefficients are read and no solver is used."
            ),
        },
        "area_slack_regression": verify_area_slack(max_n),
        "NDN_slack_regression": verify_ndn_slack(max_n),
        "iterated_chain_regression": verify_iterated_chains(iteration_base_max_n, iteration_steps),
        "parameter_closed_form_regression": verify_parameter_closed_forms(
            parameter_max_n0, parameter_steps),
        "isolated_fiber_regression": verify_isolated_fibers(isolated_max_e, component_max_e),
        "representative_examples": representative_examples(),
    }


def verify_witness(path: str | Path) -> dict:
    """Project-side deterministic rebuild; the read-only checker is independent."""
    path = Path(path)
    raw = json.loads(path.read_text(encoding="utf-8"))
    require(isinstance(raw, dict) and isinstance(raw.get("metadata"), dict), path)
    metadata = raw["metadata"]
    require(metadata.get("witness_kind") == "E_slack_iterated_NDN", path)
    ranges = metadata.get("ranges", {})
    rebuilt = build_analysis(
        ranges.get("area_and_NDN_max_n"),
        ranges.get("iteration_base_max_n"),
        ranges.get("iteration_steps"),
        ranges.get("parameter_max_n0"),
        ranges.get("parameter_steps"),
        ranges.get("isolated_max_e"),
        ranges.get("component_max_e"),
    )
    require(raw == rebuilt, f"Witness differs from deterministic rebuild: {path}")
    return {
        "area_paths_checked": sum(row["paths_checked"] for row in raw["area_slack_regression"]),
        "NDN_tops_checked": sum(row["NDN_tops_checked"] for row in raw["NDN_slack_regression"]),
        "iterated_chains_checked": sum(
            row["iterated_chains_checked"] for row in raw["iterated_chain_regression"]),
        "iterated_chain_states_checked": sum(
            row["path_states_checked"] for row in raw["iterated_chain_regression"]),
        "parameter_records_checked": sum(
            row["closed_form_records_checked"] for row in raw["parameter_closed_form_regression"]),
        "isolated_family_records_checked": raw["isolated_fiber_regression"][
            "general_family_records_checked"],
        "new_chains_added_to_official_family": 0,
        "natural_area_partner_claimed": False,
        "complete_decomposition_claimed": False,
    }


def main() -> None:
    if not __debug__:
        raise RuntimeError("Do not use python -O: construction checks must remain active")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--output", type=Path,
                        help="new JSON output; existing files require explicit --force")
    parser.add_argument("--force", action="store_true")
    parser.add_argument("--max-n", type=int, default=9)
    parser.add_argument("--iteration-base-max-n", type=int, default=6)
    parser.add_argument("--iteration-steps", type=int, default=3)
    parser.add_argument("--parameter-max-n0", type=int, default=12)
    parser.add_argument("--parameter-steps", type=int, default=30)
    parser.add_argument("--isolated-max-e", type=int, default=30)
    parser.add_argument("--component-max-e", type=int, default=9)
    parser.add_argument("--verify", type=Path)
    args = parser.parse_args()
    if args.verify:
        print(json.dumps(verify_witness(args.verify), ensure_ascii=False, indent=2))
        return
    if args.output is None:
        parser.error("regeneration requires --output; read-only use: --verify WITNESS")
    output = args.output.expanduser().resolve()
    if output.exists() and not args.force:
        parser.error(f"refusing to overwrite existing file without --force: {output}")
    result = build_analysis(
        args.max_n, args.iteration_base_max_n, args.iteration_steps,
        args.parameter_max_n0, args.parameter_steps,
        args.isolated_max_e, args.component_max_e,
    )
    output.write_text(json.dumps(result, ensure_ascii=False, indent=2) + "\n", encoding="utf-8")
    print(json.dumps({
        "output": str(output),
        "area_paths_checked": sum(row["paths_checked"] for row in result["area_slack_regression"]),
        "NDN_tops_checked": sum(row["NDN_tops_checked"] for row in result["NDN_slack_regression"]),
        "iterated_chains_checked": sum(
            row["iterated_chains_checked"] for row in result["iterated_chain_regression"]),
        "iterated_chain_states_checked": sum(
            row["path_states_checked"] for row in result["iterated_chain_regression"]),
        "parameter_records_checked": sum(
            row["closed_form_records_checked"] for row in result["parameter_closed_form_regression"]),
        "isolated_family_records_checked": result["isolated_fiber_regression"][
            "general_family_records_checked"],
        "new_chains_added_to_official_family": 0,
        "coverage_changed": False,
    }, ensure_ascii=False, indent=2))


if __name__ == "__main__":
    main()
