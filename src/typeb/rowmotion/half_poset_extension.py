#!/usr/bin/env python3
"""Round 49: a column extension through the lower half root ideal.

The last Round-47 transport B ends at L_n={(i,j):j<n}.  We add the remaining
roots by columns j=n,...,2n-1, with i decreasing inside each column.  Explicit
N-block words prove saturation.  For n>=5 the new tail meets the old transport
vertices in exactly two words.  Top-order-filter classifications show that two
such intersections are unavoidable, so this tail attains the minimum.

No target coefficient, solver, or old official chain family is read.  Finite
checks are regressions of the arbitrary-order proof, not a substitute for it.
"""

from __future__ import annotations

import argparse
import hashlib
import json
from pathlib import Path

from typeb.rowmotion import band_refinement as br
from typeb.rowmotion import orbit_transport as ot
from typeb.chains import principal_chains as pc
from typeb.core import research
from typeb.rowmotion import singleton_orbit as so
from typeb.rowmotion import terminal_shadow as ts


Cell = tuple[int, int]
Blocks = tuple[int, ...]


class VerificationError(ValueError):
    """A closed formula, root order, intersection, or witness check failed."""


def require(condition: bool, message: object) -> None:
    if not condition:
        raise VerificationError(message)


def canonical_digest(records: object) -> str:
    text = json.dumps(records, ensure_ascii=False, sort_keys=True, separators=(",", ":"))
    return hashlib.sha256(text.encode()).hexdigest()


def validate_order(n: int) -> None:
    require(type(n) is int and n >= 3, n)


def lower_half_ideal(n: int) -> frozenset[Cell]:
    validate_order(n)
    return frozenset((i, j) for i in range(n) for j in range(i + 1, n))


def column_root_order(n: int) -> tuple[Cell, ...]:
    """Roots of T_n\\L_n: e=n,...,1; column j=2n-e; i=e-1,...,0."""
    validate_order(n)
    return tuple((i, 2 * n - e) for e in range(n, 0, -1)
                 for i in range(e - 1, -1, -1))


def U_blocks(n: int, f: int, r: int) -> Blocks:
    """[2n-f-1,0^(r-1),1,0^(f-r)]_f, with 1<=r<=f<=n-1."""
    validate_order(n)
    require(type(f) is int and type(r) is int and 1 <= r <= f <= n - 1, (n, f, r))
    return (2 * n - f - 1,) + (0,) * (r - 1) + (1,) + (0,) * (f - r)


def S_blocks(n: int, f: int) -> Blocks:
    """[2n-f,0^f]_f; f=n is the column tail's initial word."""
    validate_order(n)
    require(type(f) is int and 0 <= f <= n, (n, f))
    return (2 * n - f,) + (0,) * f


def column_tail_blocks(n: int) -> list[Blocks]:
    """All block signatures strictly after B's endpoint N^n E^n."""
    validate_order(n)
    result = []
    for f in range(n - 1, 0, -1):
        result.extend(U_blocks(n, f, r) for r in range(f, 0, -1))
        result.append(S_blocks(n, f))
    result.append(S_blocks(n, 0))
    require(len(result) == n * (n + 1) // 2, (n, len(result)))
    return result


def column_tail(n: int) -> list[str]:
    return [so.word_from_blocks(blocks) for blocks in column_tail_blocks(n)]


def half_poset_chain(n: int) -> list[str]:
    """B followed by the column tail; a longest chain of n^2+1 vertices."""
    B = ot.transport_chain(n, 2 * n - 1)
    return B + column_tail(n)


def block_area(n: int, blocks: Blocks) -> int:
    e = len(blocks) - 1
    return n * n - e * (e + 1) // 2 - sum(i * a for i, a in enumerate(blocks))


def top_cut_words(n: int) -> dict[str, str]:
    """X,Y at area n^2-4 and the unique Z at area n^2-2."""
    validate_order(n)
    return {
        "X": so.word_from_blocks((2 * n - 3, 1, 0)),
        "Y": so.word_from_blocks((2 * n - 4, 3)),
        "Z": so.word_from_blocks((2 * n - 2, 1)),
    }


def expected_tail_intersections(n: int) -> list[str]:
    """Exact ordered intersections with the distinct Round-47 vertex set."""
    validate_order(n)
    extra = []
    if n == 3:
        extra.append(so.word_from_blocks(U_blocks(n, 2, 2)))
    elif n == 4:
        extra.append(so.word_from_blocks(U_blocks(n, 3, 2)))
    X, Z = top_cut_words(n)["X"], top_cut_words(n)["Z"]
    return extra + [X, Z]


def transport_owner(n: int) -> dict[str, tuple[str, int]]:
    components = ts.transport_components(n)
    owner = {}
    for label, chain in components.items():
        for index, word in enumerate(chain):
            require(word not in owner, (n, word, owner.get(word), label))
            owner[word] = (label, index)
    return owner


def verify_tail_block_transitions(n: int) -> dict:
    """Check the closed forms using only the two proved block-cover rules."""
    validate_order(n)
    tail = column_tail_blocks(n)
    current = (n,) + (0,) * n
    index = 0
    terminal_edges = valley_edges = 0
    for e in range(n, 0, -1):
        f = e - 1
        require(current == S_blocks(n, e), (n, e, "column start", current))
        if e == 1:
            current = ts.terminal_block_cover(current)
            terminal_edges += 1
            require(current == tail[index] == S_blocks(n, 0), (n, "last"))
            index += 1
            continue
        current = ts.terminal_block_cover(current)
        terminal_edges += 1
        require(current == tail[index] == U_blocks(n, f, f), (n, e, "first"))
        index += 1
        for r in range(f - 1, 0, -1):
            current = ot.shift_block(current, r + 1)
            valley_edges += 1
            require(current == tail[index] == U_blocks(n, f, r), (n, e, r))
            index += 1
        current = ot.shift_block(current, 1)
        valley_edges += 1
        require(current == tail[index] == S_blocks(n, f), (n, e, "last"))
        index += 1
    require(index == len(tail) and current == (2 * n,), (n, index))
    return {
        "n": n,
        "tail_vertices": len(tail),
        "terminal_edges": terminal_edges,
        "valley_edges": valley_edges,
        "tail_block_transitions_exact": True,
    }


def verify_top_filters(n: int, exhaustive: bool = False) -> dict:
    """Cross-check the proved size-two and size-four top-filter formulas."""
    validate_order(n)
    words = top_cut_words(n)
    X, Y, Z = words["X"], words["Y"], words["Z"]
    T = research.root_poset_cells(n)
    u, v = (0, 2 * n - 1), (0, 2 * n - 2)
    a, b, c = (0, 2 * n - 3), (1, 2 * n - 2), (0, 2 * n - 4)
    require(research.path_cells(X) == T - {u, v, a, b}, (n, "X filter"))
    require(research.path_cells(Y) == T - {u, v, a, c}, (n, "Y filter"))
    require(research.path_cells(Z) == T - {u, v}, (n, "Z filter"))
    require(research.area(X) == research.area(Y) == n * n - 4, (n, "cut area"))
    require(research.area(Z) == n * n - 2, (n, "Z area"))

    owner = transport_owner(n)
    require(owner[X] == (f"C{2*n-3}", n - 1), (n, "X owner", owner.get(X)))
    require(owner[Y] == (f"C{2*n-2}", n - 3), (n, "Y owner", owner.get(Y)))
    require(owner[Z] == (f"C{2*n-2}", n - 1), (n, "Z owner", owner.get(Z)))

    rank_four = rank_two = None
    if exhaustive:
        paths = research.enumerate_paths(n)
        rank_four = sorted(word for word in paths if research.area(word) == n * n - 4)
        rank_two = sorted(word for word in paths if research.area(word) == n * n - 2)
        require(set(rank_four) == {X, Y}, (n, "rank n^2-4", rank_four))
        require(rank_two == [Z], (n, "rank n^2-2", rank_two))
    return {
        "n": n,
        "top_filter_root_checks": 3,
        "rank_n2_minus_4_words": sorted([X, Y]),
        "rank_n2_minus_2_word": Z,
        "both_rank_n2_minus_4_words_are_transport": True,
        "unique_rank_n2_minus_2_word_is_transport": True,
        "exhaustive_path_rank_check": exhaustive,
        "finite_checks_are_not_general_proof": True,
    }


def verify_intersections(n: int) -> dict:
    validate_order(n)
    tail = column_tail(n)
    owner = transport_owner(n)
    actual = [word for word in tail if word in owner]
    expected = expected_tail_intersections(n)
    require(actual == expected, (n, "tail intersections", actual, expected))
    require(len(actual) == len(set(actual)), (n, "merged intersection"))
    B = ot.transport_chain(n, 2 * n - 1)
    chain = half_poset_chain(n)
    full_expected = set(B) | set(expected)
    full_actual = set(chain) & set(owner)
    require(full_actual == full_expected, (n, "full-chain intersection"))
    require(B[-1] == "N" * n + "E" * n and B[-1] not in tail, (n, "join"))
    return {
        "n": n,
        "tail_vertices": len(tail),
        "tail_intersections": actual,
        "tail_intersection_labels": [list(owner[word]) for word in actual],
        "tail_intersection_count": len(actual),
        "full_chain_transport_intersection_count": len(full_actual),
        "minimum_extra_intersections_for_n_at_least_5": 2 if n >= 5 else None,
        "optimal_for_n_at_least_5": len(actual) == 2 if n >= 5 else None,
        "tail_intersections_sha256": canonical_digest(actual),
    }


def extended_path_cover(n: int) -> list[list[str]]:
    """Cover old transport vertices plus the tail, using H and truncated P,Q."""
    require(type(n) is int and n >= 5, n)
    components = ts.transport_components(n)
    P, Q = components[f"C{2*n-3}"], components[f"C{2*n-2}"]
    other = [chain for label, chain in components.items()
             if label not in {"A", "B", f"C{2*n-3}", f"C{2*n-2}"}]
    return [half_poset_chain(n), components["A"], P[:-1], Q[:-1]] + other


def verify_extended_path_cover(n: int) -> dict:
    """Check a 2n-2 path cover of the enlarged vertex set; no minimality claim."""
    require(type(n) is int and n >= 5, n)
    cover = extended_path_cover(n)
    expected = set(transport_owner(n)) | set(column_tail(n))
    flat = [word for path in cover for word in path]
    require(len(cover) == 2 * n - 2, (n, "path count"))
    require(len(flat) == len(set(flat)) == len(expected), (n, "not a partition"))
    require(set(flat) == expected, (n, "wrong vertex set"))
    for path in cover:
        require(path, (n, "empty path"))
        areas = [research.area(word) for word in path]
        require(areas == list(range(areas[0], areas[0] + len(path))), (n, "not saturated"))
        for left, right in zip(path, path[1:]):
            require(right in research.local_covers(left), (n, left, right))
    require(cover[0] == half_poset_chain(n) and len(cover[0]) == n * n + 1,
            (n, "longest chain absent"))
    new_vertices = set(column_tail(n)) - set(transport_owner(n))
    require(len(new_vertices) == n * (n + 1) // 2 - 2, (n, "new vertex count"))
    return {
        "paths": len(cover),
        "vertices": len(flat),
        "new_tail_vertices": len(new_vertices),
        "contains_n2_plus_1_vertex_chain": True,
        "minimum_path_count_claimed": False,
        "cover_sha256": canonical_digest(cover),
    }


def verify_chain_case(n: int, root_check: bool = True) -> dict:
    validate_order(n)
    transitions = verify_tail_block_transitions(n)
    chain = half_poset_chain(n)
    B = ot.transport_chain(n, 2 * n - 1)
    tail = column_tail(n)
    require(chain[:len(B)] == B and chain[len(B):] == tail, (n, "concatenation"))
    require(len(chain) == n * n + 1 and len(set(chain)) == len(chain), (n, "vertices"))
    require(chain[0] == "NE" * n and chain[-1] == "N" * (2 * n), (n, "ends"))
    areas = [research.area(word) for word in chain]
    require(areas == list(range(n * n + 1)), (n, "areas"))
    for left, right in zip(chain, chain[1:]):
        require(right in research.local_covers(left), (n, left, right))

    roots = column_root_order(n)
    require(len(roots) == len(tail) == n * (n + 1) // 2, (n, "tail length"))
    if root_check:
        ideal = lower_half_ideal(n)
        require(research.path_cells(B[-1]) == ideal, (n, "lower half endpoint"))
        for root, left, right in zip(roots, chain[len(B) - 1:-1], tail):
            require(root not in ideal and root in research.root_poset_cells(n), (n, root))
            following = ideal | {root}
            require(research.path_cells(right) == following, (n, root, right))
            matching = [word for word in research.local_covers(left)
                        if research.path_cells(word) == following]
            require(matching == [right], (n, root, "unique selected cover"))
            ideal = following
        require(ideal == research.root_poset_cells(n), (n, "not full"))

    # Every band refinement contains W_(n,1); this chain does not.  Its second
    # word also differs from the preexisting principal chain.
    W1 = br.principal_word(n, 1)
    require(W1 not in chain, (n, "band marker"))
    require(chain[1] != pc.principal_chain(n)[1], (n, "principal second word"))
    intersections = verify_intersections(n)
    if n >= 5:
        require(intersections["tail_intersection_count"] == 2, (n, "optimality"))
    return {
        "n": n,
        "chain_vertices": len(chain),
        "covered_area_ranks": [0, n * n],
        "tail_area_ranks": [n * (n - 1) // 2 + 1, n * n],
        "root_order_checked": root_check,
        "root_additions_checked": len(roots) if root_check else 0,
        "terminal_tail_edges": transitions["terminal_edges"],
        "valley_tail_edges": transitions["valley_edges"],
        "string_parameters": {"m": 0, "L": n * n + 1, "r": 0},
        "distinct_from_preexisting_principal_chain": True,
        "is_pure_band_refinement": False,
        "band_marker_W1_absent": True,
        "chain_sha256": canonical_digest(chain),
        "root_order_sha256": canonical_digest(roots),
        "intersections": intersections,
        "extended_union_path_cover": verify_extended_path_cover(n) if n >= 5 else None,
        "finite_checks_are_not_general_proof": True,
    }


def verify_formula_range(min_n: int, max_n: int) -> dict:
    require(type(min_n) is int and type(max_n) is int and 3 <= min_n <= max_n <= 80,
            (min_n, max_n))
    rows = [verify_chain_case(n, root_check=False) for n in range(min_n, max_n + 1)]
    for row in rows:
        n = row["n"]
        if n >= 5:
            require(row["intersections"]["tail_intersection_count"] == 2, n)
    return {
        "orders_checked": [min_n, max_n],
        "orders_count": len(rows),
        "chain_vertices_checked": sum(row["chain_vertices"] for row in rows),
        "tail_vertices_checked": sum(row["intersections"]["tail_vertices"] for row in rows),
        "tail_intersections_checked": sum(row["intersections"]["tail_intersection_count"]
                                          for row in rows),
        "extended_union_vertices_checked": sum(row["extended_union_path_cover"]["vertices"]
                                               for row in rows if row["n"] >= 5),
        "extended_union_path_cover_formula_for_n_at_least_5": "2n-2",
        "minimum_tail_intersection_formula_for_n_at_least_5": 2,
        "finite_checks_are_not_general_proof": True,
    }


def build_analysis(case_max_n: int = 10, formula_max_n: int = 40) -> dict:
    require(type(case_max_n) is int and 4 <= case_max_n <= 12, case_max_n)
    require(type(formula_max_n) is int and case_max_n < formula_max_n <= 80,
            (case_max_n, formula_max_n))
    return {
        "metadata": {
            "witness_kind": "half-poset-column-extension-round49-v1",
            "round": 49,
            "date": "2026-11-30",
            "construction_reads_target_coefficients": False,
            "target_file_read": False,
            "solver_used": False,
            "old_official_family_modified": False,
            "general_proof": "文档/定理/半poset列延拓与顶部截口.md",
            "new_longest_chain_through_round47_B": True,
            "tail_intersections_for_n_at_least_5": 2,
            "minimum_tail_intersections_for_n_at_least_5": 2,
            "disjoint_extension_avoiding_other_transport_components_exists": False,
            "extended_union_path_cover_for_n_at_least_5": "2n-2 paths; minimality not claimed",
            "extended_union_contains_longest_chain": True,
            "new_official_chains_added": 0,
            "official_coverage_changed": False,
            "natural_area_partner_found": False,
            "complete_path_decomposition": False,
            "finite_regressions_are_not_general_proofs": True,
        },
        "generation": {"case_max_n": case_max_n, "formula_max_n": formula_max_n},
        "top_filter_exhaustive_regression": [verify_top_filters(n, exhaustive=True)
                                               for n in range(3, 8)],
        "case_regression": [verify_chain_case(n, root_check=True)
                            for n in range(3, case_max_n + 1)],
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
