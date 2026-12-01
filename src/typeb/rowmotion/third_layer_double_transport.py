#!/usr/bin/env python3
"""Round 76: arbitrary-order disjoint transport of the two non-hook third strings.

Closed row-action formulas construct the (3) and (2,1) chains for every n>=6.
Their prefixes end at E_{n,3}-e_4 and E_{n,3}-e_5.  The suffixes add
3e_1+e_2 and 3e_1+2e_2, respectively, and contribute exactly four and five
modifications.  Together with the five old-hook modifications this attains
B_3=B_3^+=14 in every order.  No target file or solver is read or called.
"""

from __future__ import annotations

import argparse
import functools
import hashlib
import json
from pathlib import Path

from typeb.core import research
from typeb.rowmotion import defect_preserving_rewiring as dpr
from typeb.rowmotion import defect_top_depth_threshold as dtt
from typeb.rowmotion import global_strict_partition as gsp
from typeb.rowmotion import stable_partition_defect_bound as sp
from typeb.rowmotion import triangular_layer_transport as tri

Partition = tuple[int, ...]
ROOT = Path(__file__).resolve().parents[3]
VerificationError = dpr.VerificationError
require = dpr.require
LABELS = ((3,), (2, 1))

# The general tail starts at n=8.  These are explicit finite base actions,
# not output from a path search.
BASE_SECOND_ACTIONS = {
    6: (2, 3, 3, 2, 4, 4, 3, 4, 2, 5, 3, 5, 4, 2, 3, 6, 4),
    7: (2, 3, 3, 2, 4, 4, 3, 4, 2, 5, 5, 3, 4, 5, 2,
        6, 3, 6, 4, 5, 6, 2, 3, 4, 2, 3, 7, 4),
}


def validate_scope(n: int, label: Partition) -> None:
    sp.validate_order(n)
    require(n >= 6 and label in LABELS and type(label) is tuple, (n, label))


def _validate_fitted(n: int, partition: Partition) -> None:
    """Linear-time equivalent of strict shifted-diagram containment."""
    require(type(partition) is tuple and 1 <= len(partition) <= n,
            (n, partition))
    require(all(type(part) is int and part > 0 for part in partition),
            (n, partition))
    require(all(partition[i] > partition[i + 1]
                for i in range(len(partition) - 1)), (n, partition))
    require(all(part <= 2 * n - 1 - 2 * i
                for i, part in enumerate(partition)), (n, partition))


def _simple_defect(n: int, partition: Partition) -> int:
    _validate_fitted(n, partition)
    return min(sum(partition[1::2]), 2 * n - 1 - partition[0])


def apply_action(n: int, partition: Partition, action: int) -> Partition:
    """Increment row `action`, or append row len+1=1 at that action number."""
    _validate_fitted(n, partition)
    require(type(action) is int and 1 <= action <= len(partition) + 1,
            (n, partition, action))
    row = list(partition)
    if action == len(partition) + 1:
        row.append(1)
    else:
        row[action - 1] += 1
    child = tuple(row)
    _validate_fitted(n, child)
    require(sum(child) == sum(partition) + 1, (n, partition, action))
    return child


@functools.lru_cache(maxsize=None)
def prefix_actions(n: int, label: Partition) -> tuple[int, ...]:
    """Closed actions after the first row has reached X=2n-4."""
    validate_scope(n, label)
    if label == (3,):
        actions = []
        for k in range(4, n):
            actions += [k] + list(range(2, k + 1))
        # D_j=(2,j,3,...,j-2), j=n,n-1,...,5.
        for j in range(n, 4, -1):
            actions += [2, j] + list(range(3, j - 1))
    elif n in BASE_SECOND_ACTIONS:
        actions = list(BASE_SECOND_ACTIONS[n])
    else:
        actions = [2, 3, 3, 2]
        for k in range(4, n - 1):
            actions += [k, k] + list(range(3, k + 1)) + [2]
        k = n - 1
        actions += [k, 3, k] + list(range(4, k + 1)) + [2]
        actions += list(range(3, n - 1))
        for m in list(range(n - 3, 5, -1)) + [4]:
            actions += list(range(2, m + 1))
        actions += [2, 3, n, 4]
    expected = n * n - 2 * n - 8 + int(label == (2, 1))
    require(len(actions) == expected, (n, label, len(actions), expected))
    return tuple(actions)


def post_extremal_target(n: int, label: Partition) -> Partition:
    validate_scope(n, label)
    row = list(dtt.extremal_partition(n, 3))
    row[3 if label == (3,) else 4] -= 1
    return tuple(row)


@functools.lru_cache(maxsize=None)
def _third_layer_prefix(n: int, label: Partition) -> tuple[Partition, ...]:
    validate_scope(n, label)
    member = (4, 3, 2) if label == (3,) else (4, 3, 1)
    members = [member]
    while member[0] < 2 * n - 4:
        member = apply_action(n, member, 1)
        members.append(member)
    for action in prefix_actions(n, label):
        member = apply_action(n, member, action)
        members.append(member)
    require(member == post_extremal_target(n, label), (n, label, member))
    expected_length = n * n - (15 if label == (3,) else 14)
    require(len(members) == expected_length, (n, label, len(members)))
    require(all(_simple_defect(n, member) == 3 for member in members),
            (n, label, "prefix defect"))
    return tuple(members)


def third_layer_prefix(n: int, label: Partition) -> list[Partition]:
    return list(_third_layer_prefix(n, label))


@functools.lru_cache(maxsize=None)
def _third_layer_chain(n: int, label: Partition) -> tuple[Partition, ...]:
    members = list(_third_layer_prefix(n, label))
    suffix = [1, 1, 1, 2] if label == (3,) else [1, 1, 1, 2, 2]
    member = members[-1]
    for action in suffix:
        member = apply_action(n, member, action)
        members.append(member)
    expected_length = n * n - (11 if label == (3,) else 9)
    require(len(members) == expected_length, (n, label, len(members)))
    return tuple(members)


def third_layer_chain(n: int, label: Partition) -> list[Partition]:
    return list(_third_layer_chain(n, label))


def _padded(n: int, partition: Partition) -> tuple[int, ...]:
    return partition + (0,) * (n - len(partition))


def synchronized_difference_certificate(n: int, detailed: bool = True) -> dict:
    """At every common prefix size, A-B is e_j-e_i for distinct i,j."""
    sp.validate_order(n)
    require(n >= 6, n)
    prefixes = {label: third_layer_prefix(n, label) for label in LABELS}
    by_size = {label: {sum(p): p for p in prefixes[label]} for label in LABELS}
    common = sorted(set(by_size[(3,)]) & set(by_size[(2, 1)]))
    require(common == list(range(9, n * n - 6)), (n, common[:3], common[-3:]))
    records = []
    for size in common:
        left = _padded(n, by_size[(3,)][size])
        right = _padded(n, by_size[(2, 1)][size])
        difference = tuple(a - b for a, b in zip(left, right))
        require(sorted(value for value in difference if value) == [-1, 1],
                (n, size, difference))
        if detailed:
            records.append({"size": size, "difference": list(difference)})
    return {
        "common_sizes": [common[0], common[-1]],
        "common_size_count": len(common),
        "all_equal_size_differences_are_one_cell_transfers": True,
        "final_difference": list(records[-1]["difference"]) if detailed else
                            list(_padded(n, prefixes[(3,)][-1])[i] -
                                 _padded(n, prefixes[(2, 1)][-1])[i]
                                 for i in range(n)),
        "records": records,
    }


def higher_boundary_certificate(n: int, detailed: bool = True) -> dict:
    """Compare both prefixes with every higher-layer old-defect-three vertex."""
    sp.validate_order(n)
    require(n >= 6, n)
    first = {sum(p): p for p in third_layer_prefix(n, (3,))}
    second = {sum(p): p for p in third_layer_prefix(n, (2, 1))}
    records = []
    for d in range(4, n):
        vertex = list(dtt.extremal_partition(n, d))
        vertex[0] += d - 3
        vertex = tuple(vertex)
        require(_simple_defect(n, vertex) == 3, (n, d, vertex))
        size = sum(vertex)
        left = first[size]
        difference = tuple(a - b for a, b in
                           zip(_padded(n, left), _padded(n, vertex)))
        expected = [0] * n
        expected[1] = 1
        expected[d] -= 1  # e_{d+1} in one-based notation.
        require(list(difference) == expected, (n, d, difference, expected))
        require(len(second[size]) < n, (n, d, second[size]))
        if detailed:
            records.append({
                "old_layer": d, "size": size, "vertex": list(vertex),
                "first_prefix_difference": list(difference),
                "second_prefix_row_count": len(second[size]),
            })
    return {
        "old_layers": [4, n - 1],
        "identity": "A=V_{n,d}+e_2-e_{d+1}; len(B)<n",
        "identities_checked": n - 4,
        "records": records,
    }


def old_hook_row_count_certificate(n: int, detailed: bool = True) -> dict:
    """Replay the row-count separation; list the finite/base exceptions."""
    sp.validate_order(n)
    require(n >= 6, n)
    old = {sum(p): p for p in tri.canonical_chain(n, 3)}
    records = []
    for label in LABELS:
        for member in third_layer_prefix(n, label):
            other = old.get(sum(member))
            if other is None:
                continue
            require(member != other, (n, label, member, other))
            if len(member) <= len(other):
                if detailed:
                    records.append({
                        "label": list(label), "size": sum(member),
                        "new_rows": len(member), "old_rows": len(other),
                        "new": list(member), "old": list(other),
                    })
                if n >= 7:
                    require(label == (2, 1) and sum(member) == n * n - 9,
                            (n, label, member, other))
    return {
        "strict_row_count_unless_listed": True,
        "exception_count": len(records) if detailed else None,
        "exceptions": records,
    }


def _deficiencies(n: int, partition: Partition) -> tuple[int, ...]:
    delta = tuple(2 * n + 1 - 2 * i for i in range(1, n + 1))
    return tuple(a - b for a, b in zip(delta, _padded(n, partition)))


def terminal_deficiency_certificate(n: int, label: Partition) -> dict:
    chain = third_layer_chain(n, label)
    suffix_length = 5 if label == (3,) else 6
    suffix = chain[-suffix_length:]
    records = []
    for k, member in enumerate(suffix):
        if label == (3,):
            h = min(k, 3)
            i = int(k == 4)
            expected = [3 - h, 2 - i, 1, 1] + [0] * (n - 4)
        else:
            h = min(k, 3)
            i = max(0, k - 3)
            expected = [3 - h, 2 - i, 1, 0, 1] + [0] * (n - 5)
        actual = list(_deficiencies(n, member))
        require(actual == expected, (n, label, k, actual, expected))
        records.append({"size": sum(member), "deficiencies": actual})
    return {"label": list(label), "suffix": records}


def _chain_certificate(n: int, label: Partition) -> dict:
    members = third_layer_chain(n, label)
    defects = [3] * len(members)
    string = dpr.string_defect_certificate(n, members, defects)
    require(string["target_string_compatible"], (n, label))
    formal = sp.stable_string_parameters(n, label)
    require((string["entry_size_v"], string["end_size_e"], string["length"]) ==
            (formal["entry_size"], formal["end_size"], formal["L"]),
            (n, label, string, formal))
    old_defects = [dpr.defect_parameters(n, member)["simple_defect"]
                   for member in members]
    modified = [member for member, defect in zip(members, old_defects) if defect != 3]
    require(len(modified) == (4 if label == (3,) else 5), (n, label, modified))
    words = [gsp.path_from_partition(n, member) for member in members]
    for k, (parent, child) in enumerate(zip(members, members[1:])):
        require(words[k] in research.local_covers(words[k + 1]),
                (n, label, k, "not an actual path cover"))
    for member, word in zip(members, words):
        require(research.area(word) == n * n - sum(member), (n, label, member))
    return {
        "partition_label": list(label), "length": len(members),
        "entry": list(members[0]), "end": list(members[-1]),
        "prefix_post_extremal_target": list(post_extremal_target(n, label)),
        "prefix_actions": list(prefix_actions(n, label)),
        "vertices": [list(member) for member in members],
        "old_defects": old_defects,
        "modified_vertices": [list(member) for member in modified],
        "modification_count": len(modified),
        "formal_parameters": formal,
        "actual_paths_checked": True,
        "terms": string["actual_area_statistic_terms"],
        "terminal_deficiencies": terminal_deficiency_certificate(n, label),
    }


def family_certificate(n: int) -> dict:
    sp.validate_order(n)
    require(n >= 6, n)
    chains = {label: _chain_certificate(n, label) for label in LABELS}
    member_sets = {label: {tuple(vertex) for vertex in row["vertices"]}
                   for label, row in chains.items()}
    require(not (member_sets[(3,)] & member_sets[(2, 1)]), (n, "new collision"))
    old = tri.augmented_chains(n)
    for label, vertices in member_sets.items():
        for index, chain in enumerate(old):
            require(not (vertices & set(chain)), (n, label, index, "old collision"))
    old_third = tri.canonical_chain(n, 3)
    old_modifications = sum(
        dpr.defect_parameters(n, member)["simple_defect"] != 3
        for member in old_third)
    total = old_modifications + sum(row["modification_count"]
                                    for row in chains.values())
    require(old_modifications == 5 and total == 14, (n, old_modifications, total))
    return {
        "n": n,
        "chains": {str(list(label)): row for label, row in chains.items()},
        "old_hook_modifications": old_modifications,
        "new_chain_modifications": {"4+5": 9},
        "total_third_layer_modifications": total,
        "B_3": 14, "B_3_plus": 14,
        "pairwise_disjoint_with_frozen_augmented_family": True,
        "synchronized_differences": synchronized_difference_certificate(n),
        "higher_boundaries": higher_boundary_certificate(n),
        "old_hook_row_counts": old_hook_row_count_certificate(n),
        "actual_paths_saturate_and_realize_formal_strings": True,
    }


def formula_order_certificate(n: int) -> dict:
    sp.validate_order(n)
    require(n >= 6, n)
    chains = {label: third_layer_chain(n, label) for label in LABELS}
    for label, members in chains.items():
        modified = sum(_simple_defect(n, member) != 3 for member in members)
        require(modified == (4 if label == (3,) else 5), (n, label, modified))
    synchronized = synchronized_difference_certificate(n, detailed=False)
    higher = higher_boundary_certificate(n, detailed=False)
    hook = old_hook_row_count_certificate(n, detailed=False)
    return {
        "n": n,
        "lengths": {str(list(label)): len(members)
                    for label, members in chains.items()},
        "prefix_lengths": {str(list(label)): len(third_layer_prefix(n, label))
                           for label in LABELS},
        "modifications": {"[3]": 4, "[2, 1]": 5, "old_hook": 5, "total": 14},
        "common_sizes_compared": synchronized["common_size_count"],
        "higher_boundary_identities_checked": higher["identities_checked"],
        "old_hook_comparison_replayed": hook["strict_row_count_unless_listed"],
        "B_3_attained": True,
    }


def build_analysis(max_n: int = 12, formula_max_n: int = 80) -> dict:
    require(type(max_n) is int and 6 <= max_n <= 16, max_n)
    require(type(formula_max_n) is int and max_n <= formula_max_n <= 100,
            (max_n, formula_max_n))
    detailed = [family_certificate(n) for n in range(6, max_n + 1)]
    formulas = [formula_order_certificate(n) for n in range(6, formula_max_n + 1)]
    return {
        "metadata": {
            "witness_kind": "third-layer-double-transport-round76-v1",
            "round": 76, "date": "2026-12-01",
            "construction_reads_target_coefficients": False,
            "target_file_read_by_build_or_verify": False,
            "solver_used_by_build_or_verify": False,
            "general_proof": "文档/定理/任意阶第三层双链运输.md",
            "arbitrary_order_nonhook_chains_constructed": True,
            "arbitrary_order_third_layer_sharp_modifications": 14,
            "all_stable_layers_constructed": False,
            "C002_proved": False, "C002_disproved": False,
            "natural_area_partner_found": False,
            "complete_target_string_decomposition": False,
            "original_problem_solved": False,
        },
        "generation": {
            "detailed_chain_orders": [6, max_n],
            "formula_orders": [6, formula_max_n],
            "construction": "closed row actions; no path search",
            "order_six_and_seven_second_prefixes": "explicit finite base actions",
        },
        "detailed_orders": detailed,
        "formula_orders": formulas,
        "summary": {
            "detailed_orders_checked": [6, max_n],
            "formula_orders_checked": [6, formula_max_n],
            "vertices_in_detailed_new_chains": sum(
                row["chains"][label]["length"]
                for row in detailed for label in ("[3]", "[2, 1]")),
            "higher_boundary_identities_checked": sum(
                row["higher_boundaries"]["identities_checked"] for row in detailed),
            "modifications_per_order": {"old_hook": 5, "(3)": 4, "(2,1)": 5,
                                        "total": 14},
            "arbitrary_order_nonhook_construction_claimed": True,
            "original_problem_solved": False,
        },
    }


def verify_witness(path: str | Path) -> dict:
    raw = json.loads(Path(path).read_text(encoding="utf-8"))
    generation = raw.get("generation", {})
    maximum = generation.get("detailed_chain_orders", [None, None])[1]
    formula_maximum = generation.get("formula_orders", [None, None])[1]
    rebuilt = build_analysis(maximum, formula_maximum)
    require(raw == rebuilt, "saved witness differs from deterministic reconstruction")
    return rebuilt["summary"]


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
        print(json.dumps({"output": str(output),
                          "sha256": hashlib.sha256(text.encode()).hexdigest()}, indent=2))


if __name__ == "__main__":
    main()
