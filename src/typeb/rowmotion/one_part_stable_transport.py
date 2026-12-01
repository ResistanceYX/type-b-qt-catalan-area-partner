#!/usr/bin/env python3
"""Round 77: arbitrary-order one-part stable strings in the frozen family.

For n>=7 and 4<=r<=n-3, closed row actions construct the (r) chain from
(r+3,r,r-3) to size n^2-r.  The prefix has constant simple defect r and ends
at E_{n,r}-e_{r+2}; the suffix is the first T_r-r+1 triangular boundary
actions.  The chains are pairwise disjoint and avoid the complete Round-73
augmented family and both Round-76 third-layer chains.  Each chain has exactly
T_r-r+1 modifications and realizes (qt)^r[n^2+1-4r].

A separate finite order-six census excludes a zero-extra-prefix (4) chain in
the frozen model.  It says nothing about nonexistence with extra modifications.
No saved target or solver is read or called.  No whole fourth layer, general
B_r^+ sharpness, natural partner, or original-problem solution is claimed.
"""

from __future__ import annotations

import argparse
import hashlib
import json
from pathlib import Path

from typeb.core import research
from typeb.rowmotion import defect_preserving_rewiring as dpr
from typeb.rowmotion import defect_top_depth_threshold as dtt
from typeb.rowmotion import global_strict_partition as gsp
from typeb.rowmotion import stable_partition_defect_bound as sp
from typeb.rowmotion import third_layer_double_transport as third
from typeb.rowmotion import triangular_layer_transport as tri

Partition = tuple[int, ...]
ROOT = Path(__file__).resolve().parents[3]
VerificationError = dpr.VerificationError
require = dpr.require


def validate_scope(n: int, r: int) -> None:
    sp.validate_order(n)
    require(type(r) is int and n >= 7 and 4 <= r <= n - 3, (n, r))


def triangular_actions(r: int) -> tuple[int, ...]:
    require(type(r) is int and r >= 1, r)
    return tuple(k for k in range(1, r + 1) for _ in range(r - k + 1))


def prefix_actions(n: int, r: int) -> tuple[int, ...]:
    """All closed actions from (r+3,r,r-3) to E_{n,r}-e_{r+2}."""
    validate_scope(n, r)
    X = 2 * n - r - 1
    actions = [3, 3] + [1] * (X - (r + 3))
    # H_k blocks build (X,r,r-1,...,1).
    for k in range(4, r + 2):
        actions += list(range(4, k + 1))
    # C_k=(2,...,k), with C_{n-1} deliberately repeated.
    for k in range(r + 2, n):
        actions += list(range(2, k + 1))
    actions += list(range(2, n))
    # D_j=(2,j,3,...,j-2), stopping at j=r+3.
    for j in range(n, r + 2, -1):
        actions += [2, j] + list(range(3, j - 1))
    actions += list(range(2, r + 2))
    expected = n * n - dtt.triangular(r) - 1 - 3 * r
    require(len(actions) == expected, (n, r, len(actions), expected))
    return tuple(actions)


def post_extremal_target(n: int, r: int) -> Partition:
    validate_scope(n, r)
    row = list(dtt.extremal_partition(n, r))
    row[r + 1] -= 1
    result = tuple(part for part in row if part)
    third._validate_fitted(n, result)
    require(sum(result) == n * n - dtt.triangular(r) - 1 and
            third._simple_defect(n, result) == r, (n, r, result))
    return result


def suffix_actions(n: int, r: int) -> tuple[int, ...]:
    validate_scope(n, r)
    length = dtt.triangular(r) - r + 1
    return triangular_actions(r)[:length]


def one_part_prefix(n: int, r: int) -> list[Partition]:
    validate_scope(n, r)
    member = (r + 3, r, r - 3)
    members = [member]
    for action in prefix_actions(n, r):
        member = third.apply_action(n, member, action)
        members.append(member)
    require(member == post_extremal_target(n, r), (n, r, member))
    require(len(members) == n * n - dtt.triangular(r) - 3 * r and
            all(third._simple_defect(n, p) == r for p in members),
            (n, r, "prefix length or defect"))
    return members


def one_part_chain(n: int, r: int) -> list[Partition]:
    members = one_part_prefix(n, r)
    member = members[-1]
    for action in suffix_actions(n, r):
        member = third.apply_action(n, member, action)
        members.append(member)
    require(len(members) == n * n + 1 - 4 * r and
            sum(members[-1]) == n * n - r, (n, r, "chain length"))
    return members


def _padded(n: int, partition: Partition) -> tuple[int, ...]:
    return third._padded(n, partition)


def _deficiencies(n: int, partition: Partition) -> tuple[int, ...]:
    return third._deficiencies(n, partition)


def block_certificate(n: int, r: int) -> dict:
    """Replay each closed block and record its exact boundary state."""
    validate_scope(n, r)
    X = 2 * n - r - 1
    member = (r + 3, r, r - 3)
    states = {"entry": member}

    def run(name: str, actions: list[int]) -> None:
        nonlocal member
        for action in actions:
            member = third.apply_action(n, member, action)
        states[name] = member

    run("after_entry_detour", [3, 3])
    require(member == (r + 3, r, r - 1), (n, r, member))
    run("after_first_row", [1] * (X - r - 3))
    require(member == (X, r, r - 1), (n, r, member))
    H = [a for k in range(4, r + 2) for a in range(4, k + 1)]
    run("after_H", H)
    require(member == (X,) + tuple(range(r, 0, -1)), (n, r, member))
    C = [a for k in range(r + 2, n) for a in range(2, k + 1)]
    run("after_C_runs", C)
    require(member == (X,) + tuple(range(n - 2, 0, -1)), (n, r, member))
    run("after_repeated_C", list(range(2, n)))
    require(member == (X,) + tuple(range(n - 1, 1, -1)), (n, r, member))
    D = [a for j in range(n, r + 2, -1)
         for a in ([2, j] + list(range(3, j - 1)))]
    run("after_D_runs", D)
    run("post_extremal_target", list(range(2, r + 2)))
    require(member == post_extremal_target(n, r), (n, r, member))
    require(tuple(a for _, a in _action_phase_list(n, r)) == prefix_actions(n, r),
            (n, r, "phase action mismatch"))
    return {
        "n": n, "r": r,
        "states": {name: list(value) for name, value in states.items()},
        "compressed_state": "X,n-1,n-2,...,2",
        "prefix_old_defect_constant": True,
    }


def _action_phase_list(n: int, r: int) -> list[tuple[str, int]]:
    X = 2 * n - r - 1
    phases: list[tuple[str, int]] = [("entry", 3), ("entry", 3)]
    phases += [("first", 1)] * (X - r - 3)
    phases += [("H", a) for k in range(4, r + 2) for a in range(4, k + 1)]
    phases += [("C", a) for k in range(r + 2, n) for a in range(2, k + 1)]
    phases += [("C_repeat", a) for a in range(2, n)]
    phases += [("D", a) for j in range(n, r + 2, -1)
               for a in ([2, j] + list(range(3, j - 1)))]
    phases += [("C_final", a) for a in range(2, r + 2)]
    return phases


def old_hook_row_count_certificate(n: int, r: int) -> dict:
    """Direct replay of the early-entry and strict row-count separation."""
    validate_scope(n, r)
    prefix = one_part_prefix(n, r)
    old = tri.canonical_interior(n, r)
    old_by_size = {sum(p): p for p in old}
    after_first_size = 2 * n + r - 2
    early = lead = 0
    for member in prefix:
        other = old_by_size.get(sum(member))
        if other is None:
            continue
        require(member != other, (n, r, member, other))
        if sum(member) <= after_first_size:
            early += 1
            if len(member) == len(other):
                require(len(member) == 3 and other[1] > r,
                        (n, r, member, other))
        else:
            lead += 1
            require(len(member) > len(other), (n, r, member, other))
    return {
        "common_interior_sizes": early + lead,
        "early_entry_comparisons": early,
        "strict_row_count_comparisons": lead,
        "old_hook_prefix_disjoint": True,
    }


def higher_boundary_certificate(n: int, r: int) -> dict:
    """At every higher old layer's unique old-defect-r boundary vertex."""
    validate_scope(n, r)
    by_size = {sum(p): p for p in one_part_prefix(n, r)}
    records = []
    for d in range(r + 1, n):
        vertex = list(dtt.extremal_partition(n, d))
        vertex[0] += d - r
        vertex = tuple(vertex)
        require(third._simple_defect(n, vertex) == r, (n, r, d, vertex))
        member = by_size[sum(vertex)]
        difference = tuple(a - b for a, b in
                           zip(_padded(n, member), _padded(n, vertex)))
        expected = [0] * n
        expected[1] = 1
        expected[d] -= 1
        require(list(difference) == expected, (n, r, d, difference))
        records.append({"old_layer": d, "size": sum(vertex),
                        "difference": list(difference)})
    return {"identity": "A=V_{n,d;r}+e_2-e_{d+1}",
            "identities_checked": n - r - 1, "records": records}


def terminal_signature_certificate(n: int, r: int) -> dict:
    """The target and every suffix vertex have c_{r+1}=0,c_{r+2}=1,c_>=0."""
    chain = one_part_chain(n, r)
    suffix_length = len(suffix_actions(n, r))
    terminal = chain[-suffix_length - 1:]
    records = []
    for member in terminal:
        c = _deficiencies(n, member)
        require(c[r] == 0 and c[r + 1] == 1 and
                all(value == 0 for value in c[r + 2:]), (n, r, member, c))
        records.append({"size": sum(member), "deficiencies": list(c)})
    return {"signature": "c_{r+1}=0,c_{r+2}=1,c_j=0 for j>r+2",
            "vertex_count": len(terminal), "records": records}


def _chain_certificate(n: int, r: int, detailed: bool) -> dict:
    members = one_part_chain(n, r)
    old_defects = [third._simple_defect(n, p) for p in members]
    modified = [p for p, defect in zip(members, old_defects) if defect != r]
    expected = dtt.triangular(r) - r + 1
    require(len(modified) == expected, (n, r, len(modified), expected))
    formal = sp.stable_string_parameters(n, (r,))
    if detailed:
        string = dpr.string_defect_certificate(n, members, [r] * len(members))
        terms = string["actual_area_statistic_terms"]
        require(string["target_string_compatible"] and
                (string["entry_size_v"], string["end_size_e"], string["length"]) ==
                (formal["entry_size"], formal["end_size"], formal["L"]),
                (n, r, string, formal))
    else:
        # Every edge has already been checked by the closed action replay.
        # Avoid recomputing all generic shifted covers at every formula order.
        N = n * n
        terms = [[N - sum(p), sum(p) - 2 * r] for p in members]
        require((sum(members[0]), sum(members[-1]), len(members)) ==
                (formal["entry_size"], formal["end_size"], formal["L"]),
                (n, r, "fast formal endpoints"))
        require(terms == [[N - formal["entry_size"] - k,
                           formal["entry_size"] - 2 * r + k]
                          for k in range(len(members))],
                (n, r, "fast formal terms"))
    if detailed:
        words = [gsp.path_from_partition(n, p) for p in members]
        for k, (parent, child) in enumerate(zip(members, members[1:])):
            require(words[k] in research.local_covers(words[k + 1]),
                    (n, r, k, "not an actual path cover"))
        require(all(research.area(word) == n * n - sum(p)
                    for word, p in zip(words, members)), (n, r, "areas"))
    return {
        "r": r, "label": [r], "length": len(members),
        "entry": list(members[0]), "target": list(post_extremal_target(n, r)),
        "end": list(members[-1]), "vertices": [list(p) for p in members],
        "old_defects": old_defects,
        "modification_count": len(modified),
        "modified_vertices": [list(p) for p in modified],
        "formal_parameters": formal,
        "terms": terms,
        "actual_paths_checked": detailed,
        "blocks": block_certificate(n, r),
        "old_hook": old_hook_row_count_certificate(n, r),
        "higher_boundaries": higher_boundary_certificate(n, r),
        "terminal_signature": terminal_signature_certificate(n, r),
    }


def _third_layer_disjointness(n: int, chains: dict[int, list[Partition]]) -> dict:
    comparisons = 0
    for label in third.LABELS:
        other = third.third_layer_chain(n, label)
        other_set = set(other)
        for r, members in chains.items():
            comparisons += 1
            require(not (set(members) & other_set), (n, r, label, "third collision"))
    return {"round_76_labels": [list(label) for label in third.LABELS],
            "comparisons": comparisons, "pairwise_disjoint": True}


def formula_order_certificate(n: int) -> dict:
    require(type(n) is int and n >= 7, n)
    chains = {r: one_part_chain(n, r) for r in range(4, n - 2)}
    rows = []
    occupied = set()
    for r, members in chains.items():
        row = _chain_certificate(n, r, detailed=False)
        rows.append(row)
        overlap = occupied & set(members)
        require(not overlap, (n, r, "cross-layer one-part collision"))
        occupied.update(members)
    third_check = _third_layer_disjointness(n, chains)
    return {
        "n": n, "layers": [row["r"] for row in rows],
        "chain_count": len(rows),
        "lengths": {str(r): len(members) for r, members in chains.items()},
        "modifications": {str(r): dtt.triangular(r) - r + 1 for r in chains},
        "total_vertices": sum(map(len, chains.values())),
        "total_modifications": sum(dtt.triangular(r) - r + 1 for r in chains),
        "pairwise_one_part_disjoint": True,
        "round_76_disjoint": third_check["pairwise_disjoint"],
        "old_hook_and_higher_boundary_certificates_replayed": True,
    }


def detailed_order_certificate(n: int) -> dict:
    require(type(n) is int and 7 <= n <= 16, n)
    chains = {r: one_part_chain(n, r) for r in range(4, n - 2)}
    rows = [_chain_certificate(n, r, detailed=True) for r in chains]
    for i, (r, members) in enumerate(chains.items()):
        for s in list(chains)[:i]:
            require(not (set(members) & set(chains[s])), (n, r, s, "cross collision"))
    old = tri.augmented_chains(n)
    old_comparisons = 0
    for r, members in chains.items():
        for index, chain in enumerate(old):
            old_comparisons += 1
            require(not (set(members) & set(chain)),
                    (n, r, index, "old augmented collision"))
    third_check = _third_layer_disjointness(n, chains)
    return {
        "n": n, "chains": {str(r): row for r, row in zip(chains, rows)},
        "chain_count": len(chains),
        "total_vertices": sum(map(len, chains.values())),
        "total_modifications": sum(row["modification_count"] for row in rows),
        "pairwise_one_part_disjoint": True,
        "complete_round_73_augmented_comparisons": old_comparisons,
        "round_76_disjoint": third_check["pairwise_disjoint"],
        "all_actual_paths_saturate_and_realize_formal_strings": True,
    }


def order_six_zero_extra_prefix_obstruction() -> dict:
    """Finite complete reachability proof; extra prefix modifications are excluded."""
    n, r = 6, 4
    N = n * n
    cut = N - dtt.triangular(r) - 1
    end = N - r
    frozen = set().union(*(set(c) for c in tri.augmented_chains(n)))
    for label in third.LABELS:
        frozen.update(third.third_layer_chain(n, label))
    entries = [p for p in gsp.fitted_strict_partitions(n)
               if p and sum(p) == 3 * r and third._simple_defect(n, p) == r]
    by_size: dict[int, list[Partition]] = {}
    for p in gsp.fitted_strict_partitions(n):
        size = sum(p)
        if (p and size <= end and p not in frozen and
                (size > cut or third._simple_defect(n, p) == r)):
            by_size.setdefault(size, []).append(p)
    good = set(by_size.get(end, []))
    for size in range(end - 1, 3 * r - 1, -1):
        for p in by_size.get(size, []):
            for action in range(1, len(p) + 2):
                try:
                    child = third.apply_action(n, p, action)
                except VerificationError:
                    continue
                if child in good:
                    good.add(p)
                    break
    require(len(entries) == 5 and all(p not in good for p in entries), entries)
    return {
        "n": n, "r": r, "label": [4],
        "entries": [list(p) for p in entries],
        "post_extremal_size": cut, "required_end_size": end,
        "complete_frozen_family_includes_rounds_73_and_76": True,
        "prefix_simple_defect_fixed": 4,
        "zero_extra_prefix_chain_exists": False,
        "extra_modification_or_unfrozen_nonexistence_claimed": False,
        "finite_complete_enumeration_target_free_no_solver": True,
    }


def build_analysis(max_n: int = 12, formula_max_n: int = 40) -> dict:
    require(type(max_n) is int and 7 <= max_n <= 16, max_n)
    require(type(formula_max_n) is int and max_n <= formula_max_n <= 60,
            (max_n, formula_max_n))
    detailed = [detailed_order_certificate(n) for n in range(7, max_n + 1)]
    formulas = [formula_order_certificate(n) for n in range(7, formula_max_n + 1)]
    for row, formula in zip(detailed, formulas):
        require(row["chain_count"] == formula["chain_count"] and
                row["total_vertices"] == formula["total_vertices"] and
                row["total_modifications"] == formula["total_modifications"],
                (row["n"], "detailed/formula mismatch"))
    obstruction = order_six_zero_extra_prefix_obstruction()
    return {
        "metadata": {
            "witness_kind": "one-part-stable-transport-round77-v1",
            "round": 77, "date": "2026-12-01",
            "construction_reads_target_coefficients": False,
            "target_file_read_by_build_or_verify": False,
            "solver_used_by_build_or_verify": False,
            "scope": "n>=7, 4<=r<=n-3",
            "general_one_part_chains_constructed": True,
            "whole_fourth_layer_constructed": False,
            "general_B_r_plus_proved_sharp": False,
            "all_stable_layers_constructed": False,
            "C002_proved": False, "C002_disproved": False,
            "natural_area_partner_found": False,
            "complete_target_string_decomposition": False,
            "original_problem_solved": False,
        },
        "generation": {
            "detailed_orders": [7, max_n], "formula_orders": [7, formula_max_n],
            "reads_saved_target": False, "calls_solver": False,
            "project_dependencies": [
                "defect_preserving_rewiring.py", "defect_top_depth_threshold.py",
                "global_strict_partition.py", "stable_partition_defect_bound.py",
                "third_layer_double_transport.py", "triangular_layer_transport.py",
            ],
        },
        "definitions": {
            "entry": "(r+3,r,r-3)", "X": "2n-r-1",
            "H_r": "product_{k=4}^{r+1}(4,5,...,k)",
            "C_k": "(2,3,...,k)",
            "D_j": "(2,j,3,...,j-2)",
            "prefix_blocks": "3,3; first-row fill; H_r; C_{r+2}...C_{n-1}; C_{n-1}; D_n...D_{r+3}; C_{r+1}",
            "target": "E_{n,r}-e_{r+2}",
            "suffix": "first T_r-r+1 triangular boundary actions",
            "formal_string": "(qt)^r[n^2+1-4r]_{q,t}",
            "modifications": "T_r-r+1",
            "terminal_signature": "c_{r+1}=0,c_{r+2}=1,c_j=0 for j>r+2",
        },
        "detailed_orders": detailed, "formula_orders": formulas,
        "order_six_obstruction": obstruction,
        "summary": {
            "detailed_order_count": len(detailed),
            "formula_order_count": len(formulas),
            "maximum_detailed_order": max_n,
            "maximum_formula_order": formula_max_n,
            "maximum_detailed_chain_count": detailed[-1]["chain_count"],
            "maximum_formula_chain_count": formulas[-1]["chain_count"],
            "detailed_vertex_count": sum(row["total_vertices"] for row in detailed),
            "formula_replay_vertex_count": sum(row["total_vertices"] for row in formulas),
            "one_part_family_pairwise_disjoint": True,
            "avoids_round_73_augmented_and_round_76_chains": True,
            "order_six_zero_extra_prefix_obstruction": True,
            "original_problem_solved": False,
        },
    }


def verify_witness(path: str | Path) -> dict:
    raw = json.loads(Path(path).read_text(encoding="utf-8"))
    generation = raw.get("generation", {})
    maximum = generation.get("detailed_orders", [None, None])[1]
    formula_maximum = generation.get("formula_orders", [None, None])[1]
    rebuilt = build_analysis(maximum, formula_maximum)
    require(raw == rebuilt, "saved witness differs from deterministic reconstruction")
    return rebuilt["summary"]


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--output", type=Path)
    parser.add_argument("--verify", type=Path)
    parser.add_argument("--max-n", type=int, default=12)
    parser.add_argument("--formula-max-n", type=int, default=40)
    parser.add_argument("--force", action="store_true")
    args = parser.parse_args()
    if not __debug__:
        raise VerificationError("optimized mode is refused; explicit checks must remain active")
    if args.verify is not None:
        require(args.output is None, "choose --verify or --output, not both")
        print(json.dumps(verify_witness(args.verify), ensure_ascii=False, indent=2))
        return
    result = build_analysis(args.max_n, args.formula_max_n)
    packed = json.dumps(result, ensure_ascii=False, separators=(",", ":"))
    if args.output is not None:
        if args.output.exists() and not args.force:
            raise VerificationError("refusing to overwrite an existing output without --force")
        args.output.write_text(packed, encoding="utf-8")
    print(json.dumps({"sha256": hashlib.sha256(packed.encode()).hexdigest(),
                      "bytes": len(packed.encode()), "summary": result["summary"]},
                     ensure_ascii=False, indent=2))


if __name__ == "__main__":
    main()
