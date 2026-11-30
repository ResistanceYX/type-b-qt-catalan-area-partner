#!/usr/bin/env python3
"""Round 44: a saturated principal-chain detour around all occupied band vertices.

The construction rotates the first two kinds of diagonal blocks and uses one
fixed fourteen-cell tail gadget.  It is not itself a band refinement.  Exact
rational affine certificates separate its only two-E/three-E words from every
unchanged current NN tail for n>=10; the new canonical base is handled directly.
Order nine is checked as the explicit finite base.  No target file or solver is
used.  The old official family is not modified: this module constructs an
alternative family with the same parameters and coverage.
"""

from __future__ import annotations

import argparse
import hashlib
import json
from pathlib import Path

from typeb.chains import affine_disjointness as ad
from typeb.rowmotion import axis_lehmer as al
from typeb.rowmotion import band_refinement as br
from typeb.rowmotion import central_dynamics as cd
from typeb.chains import companion_sequence as companion
from typeb.chains import five_chains
from typeb.chains import m3_chains
from typeb.core import research


class VerificationError(ValueError):
    """A detour, certificate, or saved-witness check failed."""


def require(condition: bool, message: object) -> None:
    if not condition:
        raise VerificationError(message)


def validate_order(n: int) -> None:
    require(type(n) is int and n >= 9, n)


def canonical_digest(value: object) -> str:
    payload = json.dumps(value, ensure_ascii=False, sort_keys=True, separators=(",", ":"))
    return hashlib.sha256(payload.encode()).hexdigest()


def tail_blocks(n: int) -> tuple[tuple[al.Cell, ...], ...]:
    """Five blocks of sizes 4,3,3,2,2 beginning at band 2n-8."""
    validate_order(n)
    start = 2 * n - 8
    blocks = tuple(al.diagonal_cells(n, r) for r in range(start, start + 5))
    require(tuple(map(len, blocks)) == (4, 3, 3, 2, 2), (n, tuple(map(len, blocks))))
    return blocks


def tail_root_order(n: int) -> tuple[al.Cell, ...]:
    """The same normalized linear extension at every order."""
    A, B, C, D, E = tail_blocks(n)
    return (
        A[1], A[2], A[3], B[2], B[1], A[0], C[1],
        B[0], C[2], D[1], C[0], D[0], E[0], E[1],
    )


def detour_root_order(n: int) -> tuple[al.Cell, ...]:
    validate_order(n)
    first = list(al.diagonal_cells(n, 0))
    roots = first[-1:] + first[:-1]
    for r in range(1, 2 * n - 8):
        block = list(al.diagonal_cells(n, r))
        roots += block[1:] + block[:1]
    roots += list(tail_root_order(n))
    for r in range(2 * n - 3, 2 * n - 1):
        roots += list(al.diagonal_cells(n, r))
    require(len(roots) == n * n, (n, len(roots)))
    require(set(roots) == research.root_poset_cells(n), (n, "root order is not a permutation"))
    return tuple(roots)


def validate_linear_extension(n: int, roots=None) -> None:
    validate_order(n)
    if roots is None:
        roots = detour_root_order(n)
    poset = research.root_poset_cells(n)
    below, _ = cd.relation_data(poset)
    current = frozenset()
    outside = frozenset(poset)
    require(len(roots) == n * n, (n, len(roots)))
    for cell in roots:
        require(cell in outside, (n, cell, "repeated or foreign cell"))
        require(not (below[cell] & outside), (n, cell, "missing strict predecessor"))
        current = current | {cell}
        outside = outside - {cell}
        require(cd.is_ideal(current, poset, below), (n, cell, "not an ideal"))
    require(not outside and current == poset, n)


def detour_word_chain(n: int) -> list[str]:
    """Construct words by local covers, never by enumerating an order's path set."""
    roots = detour_root_order(n)
    validate_linear_extension(n, roots)
    chain = five_chains.interval_from_roots(br.principal_word(n, 0), list(roots))
    require(len(chain) == len(set(chain)) == n * n + 1, n)
    require(chain[0] == (("NE") * n), n)
    require(chain[-1] == "N" * (2 * n), n)
    require([research.area(word) for word in chain] == list(range(n * n + 1)), n)
    require(five_chains._added_roots(chain) == list(roots), n)
    return chain


def tail_word_chain(n: int) -> list[str]:
    start = 2 * n - 8
    lower = br.principal_word(n, start)
    require(br.band_area(n, start) == n * n - 16, n)
    chain = five_chains.interval_from_roots(lower, list(tail_root_order(n)))
    require(len(chain) == 15, n)
    require([research.area(word) for word in chain] == list(range(n * n - 16, n * n - 1)), n)
    return chain


def low_e_words(n: int) -> tuple[str, ...]:
    """All two-E/three-E words on the detour, in increasing area order."""
    validate_order(n)
    w2, w3 = five_chains._word2, five_chains._word3
    return (
        w3(2 * n - 7, 2, 1, 1),
        w3(2 * n - 7, 2, 2, 0),
        w3(2 * n - 7, 3, 1, 0),
        w3(2 * n - 6, 2, 1, 0),
        w3(2 * n - 6, 3, 0, 0),
        w3(2 * n - 5, 2, 0, 0),
        w2(2 * n - 5, 2, 1),
        w2(2 * n - 5, 3, 0),
        w2(2 * n - 4, 2, 0),
        w2(2 * n - 3, 1, 0),
        w2(2 * n - 2, 0, 0),
    )


def low_e_area_ranges(n: int) -> dict[str, list[int]]:
    validate_order(n)
    return {
        "3": [n * n - 13, n * n - 8],
        "2": [n * n - 7, n * n - 3],
    }


def candidate_segments() -> list[ad.Segment]:
    def M(constant: int):
        return ad.E(constant, n=2)

    rows = [
        ("X0", 3, (M(-7), ad.E(2), ad.E(1), ad.E(1))),
        ("X1", 3, (M(-7), ad.E(2), ad.E(2), ad.E(0))),
        ("X2", 3, (M(-7), ad.E(3), ad.E(1), ad.E(0))),
        ("X3", 3, (M(-6), ad.E(2), ad.E(1), ad.E(0))),
        ("X4", 3, (M(-6), ad.E(3), ad.E(0), ad.E(0))),
        ("X5", 3, (M(-5), ad.E(2), ad.E(0), ad.E(0))),
        ("Y0", 2, (M(-5), ad.E(2), ad.E(1))),
        ("Y1", 2, (M(-5), ad.E(3), ad.E(0))),
        ("Y2", 2, (M(-4), ad.E(2), ad.E(0))),
        ("Y3", 2, (M(-3), ad.E(1), ad.E(0))),
        ("Y4", 2, (M(-2), ad.E(0), ad.E(0))),
    ]
    return [ad.Segment("detour", label, e, tuple(coords)) for label, e, coords in rows]


def orbit_segments() -> list[ad.Segment]:
    def M(constant: int):
        return ad.E(constant, n=2)

    return [
        ad.Segment("orbit", "W_2n-7", 3, (M(-6), ad.E(1), ad.E(1), ad.E(1))),
        ad.Segment("orbit", "W_2n-6", 3, (M(-5), ad.E(1), ad.E(1), ad.E(0))),
        ad.Segment("orbit", "W_2n-5", 2, (M(-4), ad.E(1), ad.E(1))),
        ad.Segment("orbit", "W_2n-4", 2, (M(-3), ad.E(1), ad.E(0))),
    ]


def prove_affine_certificates() -> dict:
    """Exact real-infeasibility proofs for every relevant same-E segment pair."""
    old = ad.new_segments() + ad.old_segments()
    require(len(old) == 87, len(old))
    candidate_records = []
    for left in candidate_segments():
        for right in old:
            if left.e_count != right.e_count:
                continue
            record = ad.prove_segment_pair(left, right, 10)
            require(record["real_infeasible"], (left, right, "candidate intersection not excluded"))
            candidate_records.append(record)
    require(len(candidate_records) == 493, len(candidate_records))

    orbit_records = []
    possible = {}
    for left in orbit_segments():
        key = left.label
        possible[key] = []
        for right in old:
            if left.e_count != right.e_count:
                continue
            record = ad.prove_segment_pair(left, right, 10)
            orbit_records.append(record)
            if not record["real_infeasible"]:
                possible[key].append(f"{right.family}:{right.label}")
    require(possible == {
        "W_2n-7": ["102:W"],
        "W_2n-6": ["102:W"],
        "W_2n-5": [],
        "W_2n-4": [],
    }, possible)
    return {
        "minimum_n": 10,
        "old_and_changed_tail_segments": len(old),
        "candidate_low_E_segments": len(candidate_segments()),
        "candidate_same_E_pairs": len(candidate_records),
        "candidate_all_real_infeasible": True,
        "candidate_pair_records_sha256": canonical_digest(candidate_records),
        "orbit_low_words": len(orbit_segments()),
        "orbit_same_E_pairs": len(orbit_records),
        "orbit_pairs_not_proved_infeasible": possible,
        "orbit_pair_records_sha256": canonical_digest(orbit_records),
        "method": "exact rational Fourier-Motzkin projection; no real solution implies no integer solution",
        "finite_path_enumeration_used": False,
        "target_coefficients_read": False,
    }


def detour_e_layers(n: int) -> dict[int, tuple[int, int]]:
    """Closed-form E layers, read from the positions of the n axis cells.

    Put k=n-e.  For 2<=k<=n-2, layer k starts at
    (2k-1)n-(k^2-k+1).  The final two layers are treated separately.
    """
    validate_order(n)
    answer = {n: (0, 0), n - 1: (1, 3 * n - 4)}
    for k in range(2, n - 1):
        start = (2 * k - 1) * n - (k * k - k + 1)
        if k < n - 2:
            end = (2 * k + 1) * n - (k * k + k + 2)
        else:
            end = n * n - 3
        answer[n - k] = (start, end)
    answer[1] = (n * n - 2, n * n - 1)
    answer[0] = (n * n, n * n)
    require(set(answer) == set(range(n + 1)), (n, "missing detour E layer"))
    previous = -1
    for e in range(n, -1, -1):
        lo, hi = answer[e]
        require(lo == previous + 1 and lo <= hi, (n, e, answer[e]))
        previous = hi
    require(previous == n * n, n)
    return answer


def canonical_e_layers(n: int) -> dict[int, tuple[int, int]]:
    """The canonical base's E layers, using only its proved layer sizes."""
    validate_order(n)
    sizes = {e: e + 1 for e in range(4, n)}
    sizes[n] = n * (n - 1) // 2 - 1
    sizes[3] = 3
    sizes[2] = 1
    answer = {}
    start = 2
    for e in range(n, 1, -1):
        answer[e] = (start, start + sizes[e] - 1)
        start += sizes[e]
    require(start == n * n - 5, (n, start, "canonical base endpoint"))
    return answer


def canonical_alignment(n: int) -> list[dict]:
    """All same-area/same-E coincidences, followed by exact word checks."""
    detour = detour_e_layers(n)
    canonical = canonical_e_layers(n)

    def layer_at(ranges, area):
        matches = [e for e, (lo, hi) in ranges.items() if lo <= area <= hi]
        require(len(matches) <= 1, (n, area, matches))
        return matches[0] if matches else None

    areas = []
    for area in range(2, n * n - 4):
        if layer_at(detour, area) == layer_at(canonical, area):
            areas.append(area)
    expected = [n * n - 14, n * n - 9, n * n - 8, n * n - 6]
    require(areas == expected, (n, areas, expected))

    w2, w3 = five_chains._word2, five_chains._word3
    canonical_words = {
        n * n - 14: "N" * (2 * n - 5) + "EEEEN",
        n * n - 9: "N" * (2 * n - 4) + "EEEN",
        n * n - 8: "N" * (2 * n - 4) + "EENE",
        n * n - 6: "N" * (2 * n - 4) + "ENEN",
    }
    candidate_words = {
        n * n - 14: "N" * (2 * n - 7) + "E" + "NN" + "E" + "N" + "EE",
        n * n - 9: w3(2 * n - 6, 3, 0, 0),
        n * n - 8: w3(2 * n - 5, 2, 0, 0),
        n * n - 6: w2(2 * n - 5, 3, 0),
    }
    tail = tail_word_chain(n)
    require(candidate_words[n * n - 14] == tail[2], n)
    require(candidate_words[n * n - 9] == tail[7], n)
    require(candidate_words[n * n - 8] == tail[8], n)
    require(candidate_words[n * n - 6] == tail[10], n)
    records = []
    for area in expected:
        left, right = candidate_words[area], canonical_words[area]
        require(left != right and left.split("E")[0] != right.split("E")[0],
                (n, area, left, right))
        records.append({
            "area_minus_n_squared": area - n * n,
            "E_count": left.count("E"),
            "candidate_first_N_block": len(left.split("E")[0]),
            "canonical_first_N_block": len(right.split("E")[0]),
            "candidate_word": left,
            "canonical_word": right,
        })
    return records


def verify_closed_formulas(max_n: int = 80) -> dict:
    require(type(max_n) is int and 9 <= max_n <= 80, max_n)
    canonical_checks = 0
    orbit_word_checks = 0
    companion_membership_checks = 0
    for n in range(9, max_n + 1):
        roots = detour_root_order(n)
        axis = cd.axis_cells(n)
        e_by_area = [n]
        for cell in roots:
            e_by_area.append(e_by_area[-1] - int(cell in axis))
        actual_layers = {
            e: (min(area for area, value in enumerate(e_by_area) if value == e),
                max(area for area, value in enumerate(e_by_area) if value == e))
            for e in range(n + 1)
        }
        require(actual_layers == detour_e_layers(n), (n, "closed E-layer formulas"))
        canonical_alignment(n)
        ranges = low_e_area_ranges(n)
        for e in (3, 2):
            expected = list(range(ranges[str(e)][0], ranges[str(e)][1] + 1))
            require([area for area, value in enumerate(e_by_area) if value == e] == expected,
                    (n, e, "E-layer range"))
        tail = tail_word_chain(n)
        require(tuple(tail[3:14]) == low_e_words(n), (n, "low-E tail formulas"))
        require(tail[-1] == br.principal_word(n, 2 * n - 3), n)
        prefix = five_chains.interval_from_roots(br.principal_word(n, 0), list(roots[:2]))
        require(prefix == [
            ("NE") * n,
            ("NE") * (n - 1) + "NN",
            "NNEE" + ("NE") * (n - 3) + "NN",
        ], (n, "prefix formulas"))

        low = set(low_e_words(n))
        suffix = companion.canonical_low_e_suffix(n)
        require(len(suffix) == 4 and not low.intersection(suffix), (n, "canonical low-E suffix"))
        require(companion.companion_top(n - 3, n) == br.principal_word(n, 2 * n - 5), n)
        canonical_checks += 1

        w2, w3 = five_chains._word2, five_chains._word3
        w7 = br.principal_word(n, 2 * n - 7)
        w6 = br.principal_word(n, 2 * n - 6)
        w5 = br.principal_word(n, 2 * n - 5)
        w4 = br.principal_word(n, 2 * n - 4)
        require(w7 == w3(2 * n - 6, 1, 1, 1), n)
        require(w6 == w3(2 * n - 5, 1, 1, 0), n)
        require(w5 == w2(2 * n - 4, 1, 1), n)
        require(w4 == w2(2 * n - 3, 1, 0), n)
        orbit_word_checks += 4
        if n >= 10:
            require(w7 in companion.companion_extension(n - 5, n), n)
            require(w6 in companion.companion_extension(n - 4, n), n)
            companion_membership_checks += 2
    return {
        "orders_checked": [9, max_n],
        "orders_count": max_n - 8,
        "root_order_cardinality_checked": True,
        "prefix_formulas_checked": True,
        "all_detour_E_layer_formulas_checked": True,
        "E_two_and_three_areas_checked": True,
        "tail_low_E_words_checked": True,
        "canonical_E_layer_formulas_checked": True,
        "canonical_same_area_same_E_area_offsets": [-14, -9, -8, -6],
        "canonical_four_first_N_block_exclusions_checked_per_order": True,
        "canonical_low_E_suffix_separations_checked": canonical_checks,
        "orbit_word_formula_checks": orbit_word_checks,
        "generic_companion_membership_checks_from_order_10": companion_membership_checks,
    }


def alternative_family(n: int) -> tuple[list[tuple[str, int, int, int]], list[list[str]]]:
    """Replace only the principal chain; leave the saved official family untouched."""
    validate_order(n)
    parameters = m3_chains.expected_parameters(n)
    chains = m3_chains.extended_chains(n)
    require(parameters[0][0] == "principal", n)
    chains[0] = detour_word_chain(n)
    return parameters, chains


def verify_alternative_case(n: int) -> dict:
    """Finite regression; the general proof uses prefixes, E layers and affine certificates."""
    validate_order(n)
    parameters, chains = alternative_family(n)
    require(len(chains) == len(parameters) == n + 12, n)
    candidate = chains[0]
    canonical_records = canonical_alignment(n)
    canonical = companion.canonical_base(n)
    for record in canonical_records:
        area = n * n + record["area_minus_n_squared"]
        require(candidate[area] == record["candidate_word"], (n, area, "candidate key word"))
        require(canonical[area - 2] == record["canonical_word"], (n, area, "canonical key word"))
    collisions = []
    for (name, *_), old in zip(parameters[1:], chains[1:]):
        overlap = set(candidate).intersection(old)
        require(not overlap, (n, name, sorted(overlap)))
        collisions.append({"name": name, "intersection_size": 0})
    coverage = n ** 3 + 11 * n * n - 28 * n + 4
    require(sum(map(len, chains)) == coverage, n)
    return {
        "n": n,
        "chains": len(chains),
        "candidate_vertices": len(candidate),
        "candidate_parameters": [0, n * n + 1, 0],
        "candidate_nonprincipal_pairs_checked": len(collisions),
        "canonical_key_words_checked_against_root_construction": len(canonical_records),
        "candidate_pairwise_disjoint_from_all_nonprincipal_chains": True,
        "combined_vertices": coverage,
        "candidate_chain_sha256": canonical_digest(candidate),
        "finite_regression_not_standalone_general_proof": True,
    }


def build_analysis(max_n: int = 12, formula_max_n: int = 80) -> dict:
    require(type(max_n) is int and 9 <= max_n <= 16, max_n)
    require(type(formula_max_n) is int and max_n <= formula_max_n <= 80, formula_max_n)
    return {
        "metadata": {
            "construction_reads_target_coefficients": False,
            "target_file_read": False,
            "solver_used": False,
            "old_official_family_modified": False,
            "alternative_family_constructed": True,
            "new_chains_added": 0,
            "coverage_or_string_parameters_changed": False,
            "candidate_is_band_refinement": False,
            "candidate_is_saturated_principal_chain": True,
            "order_nine_is_explicit_finite_base": True,
            "arbitrary_order_disjointness_for_n_at_least_10_uses_exact_affine_certificates": True,
            "arbitrary_order_proof_also_uses_prefix_and_E_layer_exclusions": True,
            "canonical_base_handled_separately": True,
            "canonical_same_area_same_E_offsets": [-14, -9, -8, -6],
            "canonical_four_words_separated_by_first_N_blocks": True,
            "finite_regressions_are_not_general_proofs": True,
            "natural_area_partner_found": False,
            "complete_path_decomposition": False,
        },
        "generation": {"case_max_n": max_n, "formula_max_n": formula_max_n},
        "case_regression": [verify_alternative_case(n) for n in range(9, max_n + 1)],
        "closed_formula_regression": verify_closed_formulas(formula_max_n),
        "affine_certificates": prove_affine_certificates(),
    }


def verify_witness(path: str | Path) -> dict:
    raw = json.loads(Path(path).read_text(encoding="utf-8"))
    generation = raw.get("generation", {})
    rebuilt = build_analysis(generation.get("case_max_n"), generation.get("formula_max_n"))
    require(raw == rebuilt, "saved witness differs from deterministic reconstruction")
    return rebuilt["affine_certificates"]


def main() -> None:
    if not __debug__:
        raise VerificationError("optimized mode is refused; explicit checks must remain active")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--max-n", type=int, default=12)
    parser.add_argument("--formula-max-n", type=int, default=80)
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
        print(json.dumps({"output": str(output), "sha256": hashlib.sha256(text.encode()).hexdigest()}, indent=2))


if __name__ == "__main__":
    main()
