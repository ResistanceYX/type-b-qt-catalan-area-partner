#!/usr/bin/env python3
"""Round 45: exact principal-orbit occupation and optimal detour fidelity.

For n>=10 the fixed non-principal current chains occupy exactly the three orbit
vertices r=2n-7,2n-6,2n-5.  The round-44 detour contains every other orbit
vertex and therefore attains the resulting compatibility upper bound 2n-3.
The arbitrary-order argument uses orbit area/E formulas, canonical E layers,
and exact rational affine certificates.  Order nine is a separate finite base.
No target file or solver is used, and the old official family is not modified.
"""

from __future__ import annotations

import argparse
import hashlib
import json
from pathlib import Path

from typeb.chains import affine_disjointness as ad
from typeb.rowmotion import band_detour as bd
from typeb.rowmotion import band_refinement as br
from typeb.chains import companion_sequence as companion
from typeb.chains import five_chains
from typeb.chains import m3_chains
from typeb.core import research


class VerificationError(ValueError):
    """An orbit formula, certificate, fidelity statement or witness failed."""


def require(condition: bool, message: object) -> None:
    if not condition:
        raise VerificationError(message)


def canonical_digest(value: object) -> str:
    payload = json.dumps(value, ensure_ascii=False, sort_keys=True, separators=(",", ":"))
    return hashlib.sha256(payload.encode()).hexdigest()


def orbit_e_count(n: int, r: int) -> int:
    require(type(n) is int and n >= 1 and 0 <= r < 2 * n, (n, r))
    return n - (r + 1) // 2


def orbit_area_from_e(n: int, r: int) -> int:
    """area(W_{n,r}) = n^2-e^2-e (odd r), n^2-e^2 (even r)."""
    e = orbit_e_count(n, r)
    return n * n - e * e - (e if r % 2 else 0)


def orbit_area_pairs(n: int, e: int) -> list[tuple[int, int]]:
    """The one or two orbit vertices in a fixed E layer, as (r,area)."""
    require(type(n) is int and n >= 1 and 0 <= e <= n, (n, e))
    k = n - e
    candidates = []
    if k >= 1:
        candidates.append(2 * k - 1)
    candidates.append(2 * k)
    return [(r, orbit_area_from_e(n, r)) for r in candidates if 0 <= r < 2 * n]


def expected_occupied_r(n: int) -> tuple[int, ...]:
    require(type(n) is int and n >= 10, n)
    return 2 * n - 7, 2 * n - 6, 2 * n - 5


def expected_detour_orbit_r(n: int) -> tuple[int, ...]:
    require(type(n) is int and n >= 9, n)
    missing = {2 * n - 7, 2 * n - 6, 2 * n - 5}
    return tuple(r for r in range(2 * n) if r not in missing)


def canonical_orbit_area_matches(n: int) -> list[int]:
    """Orbit indices sharing area and E with the canonical base, before word checks."""
    require(type(n) is int and n >= 9, n)
    layers = bd.canonical_e_layers(n)
    matches = []
    for r in range(2 * n):
        e = orbit_e_count(n, r)
        area = orbit_area_from_e(n, r)
        if e in layers:
            lo, hi = layers[e]
            if lo <= area <= hi:
                matches.append(r)
    require(matches == [2 * n - 6, 2 * n - 5], (n, matches))
    return matches


def verify_canonical_orbit_exclusion(n: int) -> list[dict]:
    """High-E exclusion by area; the final two candidates by explicit words."""
    canonical_orbit_area_matches(n)
    w3 = five_chains._word3
    first = br.principal_word(n, 2 * n - 6)
    second = br.principal_word(n, 2 * n - 5)
    suffix = companion.canonical_low_e_suffix(n)
    require(first == w3(2 * n - 5, 1, 1, 0), n)
    require(first != suffix[0], n)
    require(first.split("E")[0] != suffix[0].split("E")[0], n)
    require(second == suffix[-1] == "N" * (2 * n - 4) + "ENEN", n)
    return [
        {
            "r": 2 * n - 6,
            "area_minus_n_squared": -9,
            "E_count": 3,
            "canonical_word_equal": False,
            "separation": "first N block 2n-5 versus 2n-4",
        },
        {
            "r": 2 * n - 5,
            "area_minus_n_squared": -6,
            "E_count": 2,
            "canonical_word_equal": True,
            "occupied_by": "K_(n-3)",
        },
    ]


def prove_old_tail_certificates() -> dict:
    """Only the 174 orbit-tail pairs are needed for this round's classification."""
    old = ad.new_segments() + ad.old_segments()
    require(len(old) == 87, len(old))
    records = []
    possible = {}
    for left in bd.orbit_segments():
        possible[left.label] = []
        for right in old:
            if left.e_count != right.e_count:
                continue
            record = ad.prove_segment_pair(left, right, 10)
            records.append(record)
            if not record["real_infeasible"]:
                possible[left.label].append(f"{right.family}:{right.label}")
    require(len(records) == 174, len(records))
    require(possible == {
        "W_2n-7": ["102:W"],
        "W_2n-6": ["102:W"],
        "W_2n-5": [],
        "W_2n-4": [],
    }, possible)
    return {
        "minimum_n": 10,
        "orbit_low_E_words": 4,
        "old_and_changed_tail_segments": len(old),
        "same_E_pairs": len(records),
        "pairs_not_proved_infeasible": possible,
        "pair_records_sha256": canonical_digest(records),
        "method": "exact rational Fourier-Motzkin projection; no real solution implies no integer solution",
        "target_coefficients_read": False,
    }


def verify_closed_formulas(max_n: int = 80) -> dict:
    require(type(max_n) is int and 10 <= max_n <= 100, max_n)
    orbit_checks = 0
    companion_checks = 0
    for n in range(10, max_n + 1):
        for r in range(2 * n):
            word = br.principal_word(n, r)
            require(word.count("E") == orbit_e_count(n, r), (n, r, "E count"))
            require(research.area(word) == orbit_area_from_e(n, r), (n, r, "area"))
            require(br.band_area(n, r) == orbit_area_from_e(n, r), (n, r, "band area"))
            orbit_checks += 1
        verify_canonical_orbit_exclusion(n)
        w7 = br.principal_word(n, 2 * n - 7)
        w6 = br.principal_word(n, 2 * n - 6)
        require(w7 in companion.companion_extension(n - 5, n), n)
        require(w6 in companion.companion_extension(n - 4, n), n)
        companion_checks += 2
    return {
        "orders_checked": [10, max_n],
        "orders_count": max_n - 9,
        "orbit_word_area_and_E_checks": orbit_checks,
        "canonical_high_E_exclusion_formula": "canonical_layer_lower_bound_minus_orbit_area = e*(e-3)/2 for 4<=e<=n-1",
        "canonical_area_matches_before_word_checks": {"count": 2, "r": ["2n-6", "2n-5"]},
        "canonical_occupied_r": "2n-5",
        "generic_companion_membership_checks": companion_checks,
        "occupied_r": list(expected_occupied_r(max_n)),
        "occupied_r_offsets_from_2n": [-7, -6, -5],
        "detour_kept_r": "all 0<=r<2n except 2n-7,2n-6,2n-5",
        "detour_fidelity": "2n-3",
        "finite_checks_are_not_general_proof": True,
    }


def verify_fidelity_case(n: int) -> dict:
    """Explicit finite regression, including the genuinely different order-nine base."""
    require(type(n) is int and 9 <= n <= 16, n)
    parameters = m3_chains.expected_parameters(n)
    chains = m3_chains.extended_chains(n)
    names = [row[0] for row in parameters]
    orbit = br.principal_orbit(n)
    candidate = bd.detour_word_chain(n)
    occupied = []
    for r, word in enumerate(orbit):
        holders = [name for name, chain in zip(names[1:], chains[1:]) if word in chain]
        if holders:
            occupied.append({
                "r": r,
                "area": research.area(word),
                "E_count": word.count("E"),
                "holders": holders,
            })
    expected = [13] if n == 9 else list(expected_occupied_r(n))
    require([row["r"] for row in occupied] == expected, (n, occupied))
    kept = [r for r, word in enumerate(orbit) if word in candidate]
    missing = [r for r in range(2 * n) if r not in kept]
    require(kept == list(expected_detour_orbit_r(n)), (n, kept))
    require(missing == ([11, 12, 13] if n == 9 else expected), (n, missing))
    upper_bound = 2 * n - len(occupied)
    optimal = len(kept) == upper_bound
    require(optimal == (n >= 10), (n, optimal))
    return {
        "n": n,
        "orbit_vertices": 2 * n,
        "occupied_by_nonprincipal_chains": occupied,
        "occupied_count": len(occupied),
        "detour_kept_count": len(kept),
        "detour_missing_r": missing,
        "compatibility_upper_bound": upper_bound,
        "detour_attains_upper_bound": optimal,
        "finite_regression_not_standalone_general_proof": True,
    }


def build_analysis(max_n: int = 12, formula_max_n: int = 80) -> dict:
    require(type(max_n) is int and 9 <= max_n <= 16, max_n)
    require(type(formula_max_n) is int and 10 <= formula_max_n <= 100, formula_max_n)
    return {
        "metadata": {
            "construction_reads_target_coefficients": False,
            "target_file_read": False,
            "solver_used": False,
            "old_official_family_modified": False,
            "classification_scope": "fixed current non-principal chains only",
            "arbitrary_order_classification_for_n_at_least_10": True,
            "canonical_high_E_excluded_by_area_and_E_layers": True,
            "detour_attains_orbit_fidelity_upper_bound_for_n_at_least_10": True,
            "order_nine_detour_attains_upper_bound": False,
            "new_chains_added": 0,
            "coverage_or_string_parameters_changed": False,
            "natural_area_partner_found": False,
            "complete_path_decomposition": False,
            "finite_regressions_are_not_general_proofs": True,
        },
        "generation": {"case_max_n": max_n, "formula_max_n": formula_max_n},
        "case_regression": [verify_fidelity_case(n) for n in range(9, max_n + 1)],
        "closed_formula_regression": verify_closed_formulas(formula_max_n),
        "old_tail_certificates": prove_old_tail_certificates(),
    }


def verify_witness(path: str | Path) -> dict:
    raw = json.loads(Path(path).read_text(encoding="utf-8"))
    generation = raw.get("generation", {})
    rebuilt = build_analysis(generation.get("case_max_n"), generation.get("formula_max_n"))
    require(raw == rebuilt, "saved witness differs from deterministic reconstruction")
    return rebuilt["old_tail_certificates"]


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
