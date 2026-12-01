#!/usr/bin/env python3
"""Round 52: no minimum induced cover passes all target length parities.

The Round-50 vertex count and entry-deficiency theorem are combined with two
target-independent certificates.  At n=5 the total vertex parity is enough.
For n>=6 the transport component C5 is isolated in the full induced graph and
has the wrong length parity; in a minimum cover it must remain one whole path.
For odd n>=7 its odd vertex count rules out every fully parity-compatible path
cover, regardless of the number of paths.

No target coefficient, matching enumeration, or solver is used by the proof or
by this witness.  Singleton covers at even n are recorded only to show why the
minimum-cover statement cannot be extended to arbitrary covers by parity alone.
"""

from __future__ import annotations

import argparse
import hashlib
import json
from pathlib import Path

from typeb.core import research
from typeb.rowmotion import induced_path_cover as ipc
from typeb.rowmotion import terminal_shadow as ts


class VerificationError(ValueError):
    """A parity, isolation, path-cover, or saved-witness check failed."""


def require(condition: bool, message: object) -> None:
    if not condition:
        raise VerificationError(message)


def canonical_digest(records: object) -> str:
    text = json.dumps(records, ensure_ascii=False, sort_keys=True, separators=(",", ":"))
    return hashlib.sha256(text.encode()).hexdigest()


def validate_order(n: int) -> None:
    require(type(n) is int and n >= 5, n)


def vertex_count(n: int) -> int:
    validate_order(n)
    return (5 * n * n - n - 6) // 2


def minimum_path_count(n: int) -> int:
    validate_order(n)
    return 2 * n - 3


def required_length_residue(n: int) -> int:
    """Every target string length L satisfies L = n^2+1 (mod 2)."""
    validate_order(n)
    return (n * n + 1) % 2


def global_minimum_parity(n: int) -> dict:
    """Total parity at the proved minimum path count, classified modulo four."""
    validate_order(n)
    vertices = vertex_count(n)
    paths = minimum_path_count(n)
    required = required_length_residue(n)
    total_residue = paths * required % 2
    compatible = vertices % 2 == total_residue
    require(compatible == (n % 4 in (0, 3)), (n, "modulo-four classification"))
    return {
        "n": n,
        "vertices": vertices,
        "vertex_residue": vertices % 2,
        "minimum_paths": paths,
        "required_path_length_residue": required,
        "forced_total_residue_if_all_paths_pass": total_residue,
        "global_total_parity_compatible": compatible,
        "obstruction_modulo_four": None if compatible else n % 4,
    }


def isolated_c5_record(n: int, edges: set[tuple[str, str]],
                       full_induced_edges: bool) -> dict:
    """Check C5 against the proved edge families or all direct induced edges."""
    require(type(n) is int and n >= 6, n)
    chain = ts.transport_components(n)["C5"]
    chain_set = set(chain)
    require(len(chain) == len(chain_set) == n - 4, (n, "C5 length"))
    internal = set(zip(chain, chain[1:]))
    incident = {edge for edge in edges if edge[0] in chain_set or edge[1] in chain_set}
    require(incident == internal, (n, "C5 external incident edges", incident - internal))
    for left, right in internal:
        require(right in research.local_covers(left), (n, "C5 non-cover", left, right))
        require(research.area(right) == research.area(left) + 1, (n, "C5 area"))

    length = len(chain)
    two_kappa = n * n + 1 - length
    require(two_kappa == n * n - n + 5 and two_kappa % 2 == 1,
            (n, "C5 length parity"))
    require(length % 2 != required_length_residue(n), (n, "C5 target residue"))
    return {
        "n": n,
        "transport_index": 5,
        "vertices": length,
        "internal_edges": length - 1,
        "external_incident_edges": 0,
        "isolated_in_full_induced_graph": True,
        "two_kappa": two_kappa,
        "two_kappa_is_odd": True,
        "forced_whole_path_in_every_minimum_cover": True,
        "minimum_cover_length_parity_obstruction": True,
        "odd_order_vertex_total_obstructs_every_cover": n % 2 == 1,
        "direct_full_induced_edge_check": full_induced_edges,
        "incident_edges_sha256": canonical_digest(sorted(incident)),
    }


def verify_order(n: int, full_induced_edges: bool = True) -> dict:
    """Verify both general certificates at one order without reading a target."""
    validate_order(n)
    vertices = set(ipc.extended_vertices(n))
    require(len(vertices) == vertex_count(n), (n, "vertex formula"))
    expected_edges = ipc.expected_induced_edges(n)
    edges = ipc.induced_cover_edges(n) if full_induced_edges else expected_edges
    if full_induced_edges:
        require(edges == expected_edges, (n, "full induced edge classification"))

    cover = ipc.optimal_path_cover(n)
    flat = [word for path in cover for word in path]
    require(len(cover) == minimum_path_count(n), (n, "minimum path formula"))
    require(len(flat) == len(set(flat)) == len(vertices), (n, "cover is not a partition"))
    require(set(flat) == set(vertices), (n, "wrong cover vertices"))
    for path in cover:
        require(path and set(zip(path, path[1:])) <= edges, (n, "non-cover path"))
    certificate = ipc.verify_sources_and_entry_certificate(n)
    require(certificate["minimum_path_lower_bound"] == len(cover), (n, "minimum bounds"))

    global_record = global_minimum_parity(n)
    c5 = None
    if n >= 6:
        c5 = isolated_c5_record(n, edges, full_induced_edges)
        chain = ts.transport_components(n)["C5"]
        require(chain in cover, (n, "Round-50 cover no longer contains C5"))

    if n == 5:
        require(not global_record["global_total_parity_compatible"], n)
        certificate_kind = "order_five_total_vertex_parity"
    else:
        certificate_kind = "isolated_C5_forced_path"

    # At even n every singleton has L=1, the required odd residue, and
    # kappa=n^2/2.  This is deliberately only a parity/integrality example.
    singleton_parity_example = n % 2 == 0
    if singleton_parity_example:
        singletons = [[word] for word in sorted(vertices)]
        require(len(singletons) == len(vertices), n)
        require(all(len(path) == 1 and len(path) % 2 == required_length_residue(n)
                    for path in singletons), n)
        require(n * n % 2 == 0, n)

    return {
        "n": n,
        "vertices": len(vertices),
        "minimum_paths": len(cover),
        "global_minimum_parity": global_record,
        "isolated_C5": c5,
        "minimum_obstruction_certificate": certificate_kind,
        "fully_length_integral_minimum_cover_exists": False,
        "fully_length_integral_cover_of_any_size_exists_for_odd_n": False if n % 2 else None,
        "singleton_length_parity_example_exists_for_even_n": singleton_parity_example,
        "singleton_kappa_for_even_n": n * n // 2 if singleton_parity_example else None,
        "singleton_example_target_compatibility_claimed": False,
        "target_file_read": False,
        "matching_or_solver_used": False,
        "finite_check_is_not_general_proof": True,
    }


def verify_formula_range(min_n: int, max_n: int) -> dict:
    require(type(min_n) is int and type(max_n) is int and 5 <= min_n <= max_n <= 80,
            (min_n, max_n))
    rows = [verify_order(n, full_induced_edges=False) for n in range(min_n, max_n + 1)]
    global_obstructions = [row["n"] for row in rows
                           if not row["global_minimum_parity"]["global_total_parity_compatible"]]
    require(global_obstructions == [n for n in range(min_n, max_n + 1) if n % 4 in (1, 2)],
            (min_n, max_n, "global residue classes"))
    return {
        "orders_checked": [min_n, max_n],
        "orders_count": len(rows),
        "vertices_checked": sum(row["vertices"] for row in rows),
        "global_total_parity_obstruction_orders": global_obstructions,
        "isolated_C5_orders": [row["n"] for row in rows if row["isolated_C5"] is not None],
        "isolated_C5_vertices_checked": sum(row["isolated_C5"]["vertices"] for row in rows
                                            if row["isolated_C5"] is not None),
        "fully_length_integral_minimum_cover_exists_at_any_order": False,
        "odd_orders_without_fully_length_integral_cover_of_any_size":
            [row["n"] for row in rows if row["n"] % 2 == 1],
        "even_orders_with_singleton_length_parity_example":
            [row["n"] for row in rows if row["n"] % 2 == 0],
        "finite_checks_are_not_general_proof": True,
    }


def build_analysis(case_max_n: int = 10, formula_max_n: int = 40) -> dict:
    require(type(case_max_n) is int and 5 <= case_max_n <= 14, case_max_n)
    require(type(formula_max_n) is int and case_max_n < formula_max_n <= 80,
            (case_max_n, formula_max_n))
    return {
        "metadata": {
            "witness_kind": "minimum-cover-parity-round52-v1",
            "round": 52,
            "date": "2026-11-30",
            "construction_reads_target_coefficients": False,
            "target_file_read": False,
            "solver_used": False,
            "matching_enumeration_used_in_proof_or_witness": False,
            "old_official_family_modified": False,
            "general_proof": "文档/定理/最小覆盖的奇偶性禁阻.md",
            "global_minimum_parity_obstruction_modulo_four": [1, 2],
            "isolated_C5_for_n_at_least_6": True,
            "fully_length_integral_minimum_cover_exists_for_n_at_least_5": False,
            "odd_order_fully_length_integral_cover_of_any_size_exists": False,
            "even_order_singleton_example_is_only_a_parity_check": True,
            "singleton_example_target_compatibility_claimed": False,
            "new_official_chains_added": 0,
            "official_coverage_changed": False,
            "natural_area_partner_found": False,
            "complete_path_decomposition": False,
            "finite_regressions_are_not_general_proofs": True,
        },
        "generation": {"case_max_n": case_max_n, "formula_max_n": formula_max_n},
        "case_regression": [verify_order(n, full_induced_edges=True)
                            for n in range(5, case_max_n + 1)],
        "closed_formula_regression": verify_formula_range(case_max_n + 1, formula_max_n),
    }


def verify_witness(path: str | Path) -> dict:
    raw = json.loads(Path(path).read_text(encoding="utf-8"))
    generation = raw.get("generation", {})
    rebuilt = build_analysis(generation.get("case_max_n"), generation.get("formula_max_n"))
    require(raw == rebuilt, "saved witness differs from deterministic reconstruction")
    return rebuilt["closed_formula_regression"]


def main() -> None:
    if not __debug__:
        raise VerificationError("optimized mode is refused; explicit checks must remain active")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--case-max-n", type=int, default=10)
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
    result = build_analysis(args.case_max_n, args.formula_max_n)
    text = json.dumps(result, ensure_ascii=False, indent=2) + "\n"
    if output is None:
        print(text)
    else:
        output.write_text(text, encoding="utf-8")
        print(json.dumps({"output": str(output),
                          "sha256": hashlib.sha256(text.encode()).hexdigest()}, indent=2))


if __name__ == "__main__":
    main()
