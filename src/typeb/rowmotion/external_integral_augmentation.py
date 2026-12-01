#!/usr/bin/env python3
"""Round 53: external one-vertex repairs of all failed length parities.

The fixed Round-50 cover is augmented inside the full path poset.  Every failed
middle chain receives one deterministic predecessor of its source bottom; the
failed A*C3 chain receives the explicit external terminal successor Z_n.  The
bottom-area separation theorem makes all added vertices distinct.  Path count
stays 2*n-3 and every new path passes the target-length integrality condition.

This is a cover of the explicitly enlarged vertex set, not of all E_n.  It is
not claimed to be minimum, to use the minimum possible number of external
vertices, or to realize target strings.  Gaussian capacities are necessary
post-construction checks only.  Saved targets are read only by the separate
``audit_saved_targets`` function, never by the construction or main witness.
"""

from __future__ import annotations

import argparse
import collections
import hashlib
import json
from pathlib import Path

from typeb.core import research
from typeb.rowmotion import half_poset_extension as hpe
from typeb.rowmotion import induced_path_cover as ipc
from typeb.rowmotion import optimal_cover_strings as ocs
from typeb.rowmotion import orbit_transport as ot
from typeb.rowmotion import singleton_orbit as so
from typeb.rowmotion import terminal_shadow as ts


class VerificationError(ValueError):
    """An inverse cover, augmentation, capacity, or witness check failed."""


def require(condition: bool, message: object) -> None:
    if not condition:
        raise VerificationError(message)


def canonical_digest(records: object) -> str:
    text = json.dumps(records, ensure_ascii=False, sort_keys=True, separators=(",", ":"))
    return hashlib.sha256(text.encode()).hexdigest()


def validate_order(n: int) -> None:
    require(type(n) is int and n >= 5, n)


def _valid_path_word(word: str) -> bool:
    try:
        so.validate_path_word(len(word) // 2, word)
    except ValueError:
        return False
    return True


def block_predecessors(word: str) -> list[str]:
    """All predecessors, by inverting the proved tau_k and omega cover rules."""
    blocks = ot.blocks_of_word(word)
    candidates: set[str] = set()
    # Inverse tau_k: move one N from block k-1 back to block k.
    for k in range(1, len(blocks)):
        if blocks[k - 1] > 0:
            changed = list(blocks)
            changed[k - 1] -= 1
            changed[k] += 1
            candidate = so.word_from_blocks(changed)
            if _valid_path_word(candidate):
                candidates.add(candidate)
    # Inverse omega: restore a final E after the last nonzero N-block.
    if word.endswith("N"):
        candidate = word[:-1] + "E"
        if _valid_path_word(candidate):
            candidates.add(candidate)
    return sorted(candidates)


def string_predecessors(word: str) -> list[str]:
    """Independent local-word inversion used only to audit the block rule."""
    candidates: set[str] = set()
    for i in range(len(word) - 1):
        if word[i:i + 2] == "NE":
            candidate = word[:i] + "EN" + word[i + 2:]
            if _valid_path_word(candidate):
                candidates.add(candidate)
    if word.endswith("N"):
        candidate = word[:-1] + "E"
        if _valid_path_word(candidate):
            candidates.add(candidate)
    return sorted(candidates)


def verify_inverse_rules(max_n: int = 6) -> dict:
    """Finite cross-check; the general inverse rules come from cover classification."""
    require(type(max_n) is int and 1 <= max_n <= 7, max_n)
    paths_checked = predecessors_checked = 0
    for n in range(1, max_n + 1):
        for word in research.enumerate_paths(n):
            actual = block_predecessors(word)
            independent = string_predecessors(word)
            require(actual == independent, (n, word, "inverse rule difference"))
            require((research.area(word) > 0) == bool(actual),
                    (n, word, "positive-area predecessor existence"))
            for predecessor in actual:
                require(word in research.local_covers(predecessor),
                        (n, predecessor, word, "not a cover"))
                require(research.area(predecessor) + 1 == research.area(word),
                        (n, predecessor, word, "area"))
            paths_checked += 1
            predecessors_checked += len(actual)
    return {
        "orders_checked": [1, max_n],
        "paths_checked": paths_checked,
        "predecessors_checked": predecessors_checked,
        "block_inverse_equals_independent_string_inverse": True,
        "positive_area_predecessor_existence_checked": True,
        "finite_checks_are_not_general_proof": True,
    }


def f_area(n: int, q: int) -> int:
    return q * n - (q * q) // 4


def delta(q: int) -> int:
    return (q - 1) // 2


def middle_bottom_record(n: int, t: int) -> dict[str, int | str]:
    """Closed bottom area in the common q-coordinate, for 4<=t<=2n-4."""
    validate_order(n)
    require(type(t) is int and 4 <= t <= 2 * n - 4, (n, t))
    if t <= n - 1:
        q = t - 1
        segment = "first"
        m = f_area(n, q)
    else:
        q = t - 2
        segment = "second"
        m = f_area(n, q) - delta(q)
    closed = ocs.closed_parameters(n, f"C{t}")
    require(m == closed["m"], (n, t, m, closed["m"]))
    return {"label": f"C{t}", "t": t, "segment": segment, "q": q, "m": m}


def verify_bottom_area_separation(n: int) -> dict:
    """Check the arbitrary-order area formulas and their two boundary gaps."""
    validate_order(n)
    components = ts.transport_components(n)
    records = [middle_bottom_record(n, t) for t in range(4, 2 * n - 3)]
    for record in records:
        actual = research.area(components[str(record["label"])][0])
        require(actual == record["m"], (n, record["label"], "actual bottom area"))
    areas = [int(record["m"]) for record in records]
    require(len(areas) == len(set(areas)), (n, "bottom-area collision"))
    require(all(area > 0 for area in areas), (n, "nonpositive bottom area"))

    for segment in ("first", "second"):
        rows = [record for record in records if record["segment"] == segment]
        require(all(int(right["m"]) > int(left["m"])
                    for left, right in zip(rows, rows[1:])),
                (n, segment, "not strictly increasing"))

    q0 = n - 2
    first_previous = f_area(n, q0 - 1)
    first_last = f_area(n, q0)
    second_first = f_area(n, q0) - delta(q0)
    second_next = f_area(n, q0 + 1) - delta(q0 + 1)
    require(second_first - first_previous == 3, (n, "first boundary gap"))
    require(second_next - first_last == 2, (n, "second boundary gap"))
    require(first_previous < second_first < first_last < second_next,
            (n, "boundary interlacing"))
    require(ocs.closed_parameters(n, "C4")["m"] == 3 * n - 2,
            (n, "C4 collision anchor"))
    return {
        "middle_paths": len(records),
        "distinct_bottom_areas": len(set(areas)),
        "all_bottom_areas_positive": True,
        "first_segment_strictly_increasing": True,
        "second_segment_strictly_increasing": True,
        "second_first_minus_first_previous": 3,
        "second_next_minus_first_last": 2,
        "boundary_interlacing": True,
        "C4_is_the_unique_bottom_area_3n_minus_2": True,
        "records": records,
        "bottom_area_records_sha256": canonical_digest(records),
        "finite_check_is_not_general_proof": True,
    }


def external_successor_blocks(n: int) -> tuple[int, ...]:
    validate_order(n)
    return (4,) + (1,) * (n - 4) + (0, 2)


def external_successor(n: int) -> str:
    """Z_n=[4,1^(n-4),0,2]=omega(V_(n,3))."""
    return so.word_from_blocks(external_successor_blocks(n))


def c5_external_predecessor(n: int) -> str:
    """Y_n=[4,2,1^(n-4),0], an explicit predecessor of C5's bottom."""
    require(type(n) is int and n >= 6, n)
    return so.word_from_blocks((4, 2) + (1,) * (n - 4) + (0,))


def parity_failure_labels(n: int) -> list[str]:
    validate_order(n)
    return [label for label in ocs.cover_labels(n)
            if int(ocs.closed_parameters(n, label)["two_kappa"]) % 2 == 1]


def augmentation(n: int) -> tuple[list[list[str]], list[dict]]:
    """Construct the augmented paths and record exactly the added vertices."""
    validate_order(n)
    labels = ocs.cover_labels(n)
    old_cover = ipc.optimal_path_cover(n)
    failed = set(parity_failure_labels(n))
    require(len(failed) == 2 * n - 5 - (n - 1) // 2, (n, "failure count"))
    cover: list[list[str]] = []
    additions: list[dict] = []
    for label, path in zip(labels, old_cover):
        if label not in failed:
            cover.append(list(path))
            continue
        if label == "A*C3":
            external = external_successor(n)
            operation = "append"
            require(external in research.local_covers(path[-1]), (n, label, "successor"))
            new_path = list(path) + [external]
        else:
            require(label.startswith("C"), (n, label))
            predecessors = block_predecessors(path[0])
            require(predecessors, (n, label, "no predecessor"))
            if label == "C5" and n >= 6:
                external = c5_external_predecessor(n)
                require(external in predecessors, (n, label, "explicit C5 predecessor"))
            else:
                external = predecessors[0]  # deterministic lexicographic choice
            operation = "prepend"
            require(path[0] in research.local_covers(external), (n, label, "predecessor"))
            new_path = [external] + list(path)
        additions.append({
            "label": label,
            "operation": operation,
            "word": external,
            "blocks": list(ot.blocks_of_word(external)),
            "area": research.area(external),
            "old_path_vertices": len(path),
            "new_path_vertices": len(new_path),
        })
        cover.append(new_path)
    return cover, additions


def augmented_cover(n: int) -> list[list[str]]:
    return augmentation(n)[0]


def path_parameters(n: int, labels: list[str], cover: list[list[str]]) -> list[dict]:
    rows = []
    for label, path in zip(labels, cover):
        require(path, (n, label, "empty path"))
        m = research.area(path[0])
        top = research.area(path[-1])
        length = len(path)
        require(top == m + length - 1, (n, label, "endpoint areas"))
        require((n * n + 1 - length) % 2 == 0, (n, label, "length parity"))
        kappa = (n * n + 1 - length) // 2
        require(0 <= kappa <= n * n // 2, (n, label, "kappa range"))
        rows.append({
            "label": label,
            "m": m,
            "top_area": top,
            "L": length,
            "kappa": kappa,
            "r_req": kappa - m,
        })
    return rows


def expected_rank_owners(n: int) -> dict[int, list[str]]:
    """General Gaussian start-rank grouping after the one-vertex repairs."""
    validate_order(n)
    beta = (n * n - n) // 2
    owners: dict[int, list[str]] = {
        0: ["H"],
        beta - n + 2: ["A*C3"],
        beta: [f"C{t}" for t in range(n, 2 * n - 3)],
        beta + 1: ["P-", "Q-"],
    }
    for u in range(2, (n - 1) // 2 + 1):
        row = [f"C{2 * u}"]
        if 2 * u + 1 <= n - 1:
            row.append(f"C{2 * u + 1}")
        owners[beta + u] = row
    require(len(owners) == (n - 1) // 2 + 3, (n, "rank-group count"))
    return owners


def _successor_certificate(n: int, edges: set[tuple[str, str]]) -> dict:
    top = ts.transport_components(n)["C3"][-1]
    external = external_successor(n)
    old_vertices = set(ipc.extended_vertices(n))
    require(ot.blocks_of_word(top) == (4,) + (1,) * (n - 4) + (0, 1, 0),
            (n, "C3 top signature"))
    require(external in research.local_covers(top), (n, "Z is not omega successor"))
    require(research.area(external) == research.area(top) + 1 == 3 * n - 3,
            (n, "Z area"))
    require(external not in old_vertices, (n, "Z entered the old vertex set"))
    outgoing = sorted(right for left, right in edges if left == top)
    if n == 5:
        expected = [so.word_from_blocks(hpe.U_blocks(n, 4, 3))]
    else:
        expected = []
    require(outgoing == expected, (n, "C3 top induced successors", outgoing, expected))
    require(external not in outgoing, (n, "Z would be an unclassified induced edge"))
    return {
        "top": top,
        "top_blocks": list(ot.blocks_of_word(top)),
        "external": external,
        "external_blocks": list(external_successor_blocks(n)),
        "external_area": research.area(external),
        "old_induced_successors": outgoing,
        "is_external_for_all_n_at_least_5_by_edge_classification": True,
    }


def verify_order(n: int, full_induced_edges: bool = True) -> dict:
    """Verify the complete augmentation and target-free capacity check at one n."""
    validate_order(n)
    labels = ocs.cover_labels(n)
    old_vertices = set(ipc.extended_vertices(n))
    expected_edges = ipc.expected_induced_edges(n)
    edges = ipc.induced_cover_edges(n) if full_induced_edges else expected_edges
    if full_induced_edges:
        require(edges == expected_edges, (n, "full induced edge classification"))
    predecessors = {word: set() for word in old_vertices}
    for left, right in edges:
        predecessors[right].add(left)
    sources = {word for word in old_vertices if not predecessors[word]}
    require(sources == ipc.expected_sources(n), (n, "source classification"))

    old_cover = ipc.optimal_path_cover(n)
    old_flat = [word for path in old_cover for word in path]
    require(len(old_cover) == 2 * n - 3, (n, "old path count"))
    require(len(old_flat) == len(set(old_flat)) == len(old_vertices), (n, "old partition"))
    require(set(old_flat) == old_vertices, (n, "old vertex set"))
    for path in old_cover:
        require(set(zip(path, path[1:])) <= edges, (n, "old non-induced edge"))

    bottom_certificate = verify_bottom_area_separation(n)
    successor_certificate = _successor_certificate(n, edges)
    cover, additions = augmentation(n)
    failed = parity_failure_labels(n)
    require([record["label"] for record in additions] == failed,
            (n, "augmented labels", additions, failed))
    expected_added = 2 * n - 5 - (n - 1) // 2
    require(len(additions) == expected_added, (n, "added count"))
    added_words = [str(record["word"]) for record in additions]
    require(len(added_words) == len(set(added_words)), (n, "added-word collision"))
    require(set(added_words).isdisjoint(old_vertices), (n, "added word is old"))

    components = ts.transport_components(n)
    for record in additions:
        label = str(record["label"])
        external = str(record["word"])
        if record["operation"] == "prepend":
            bottom = components[label][0]
            require(bottom in sources, (n, label, "bottom is not a source"))
            require(bottom in research.local_covers(external), (n, label, "prepend edge"))
            require(research.area(external) == research.area(bottom) - 1,
                    (n, label, "prepend area"))
        else:
            require(label == "A*C3" and external == external_successor(n),
                    (n, label, "unexpected append"))

    flat = [word for path in cover for word in path]
    require(len(cover) == 2 * n - 3, (n, "new path count"))
    require(len(flat) == len(set(flat)) == len(old_vertices) + expected_added,
            (n, "new partition size"))
    require(set(flat) == old_vertices | set(added_words), (n, "new vertex set"))
    for label, old_path, path in zip(labels, old_cover, cover):
        require(path, (n, label, "empty path"))
        for left, right in zip(path, path[1:]):
            require(right in research.local_covers(left), (n, label, "non-cover edge"))
        areas = [research.area(word) for word in path]
        require(areas == list(range(areas[0], areas[-1] + 1)),
                (n, label, "not saturated"))
        require((len(path) - (n * n + 1)) % 2 == 0, (n, label, "length residue"))
        if label in failed:
            require(len(path) == len(old_path) + 1, (n, label, "repair length"))
            require(path == old_path + [path[-1]] if label == "A*C3"
                    else path == [path[0]] + old_path, (n, label, "old path changed"))
        else:
            require(path == old_path, (n, label, "integral path changed"))

    parameters = path_parameters(n, labels, cover)
    actual_owners: dict[int, list[str]] = collections.defaultdict(list)
    for record in parameters:
        actual_owners[int(record["kappa"])].append(str(record["label"]))
    expected_owners = expected_rank_owners(n)
    require(dict(actual_owners) == expected_owners,
            (n, "Gaussian rank owners", dict(actual_owners), expected_owners))

    coefficients = research.central_gaussian_coefficients(n)
    rank_records = []
    excess = []
    zero_capacity_labels = []
    for kappa in sorted(expected_owners):
        previous = coefficients[kappa - 1] if kappa else 0
        capacity = coefficients[kappa] - previous
        owners = expected_owners[kappa]
        demand = len(owners)
        require(capacity >= 0, (n, kappa, "negative Gaussian difference"))
        row = {
            "kappa": kappa,
            "length": n * n + 1 - 2 * kappa,
            "labels": owners,
            "demand": demand,
            "g_previous": previous,
            "g": coefficients[kappa],
            "capacity": capacity,
        }
        rank_records.append(row)
        if capacity == 0:
            zero_capacity_labels.extend(owners)
        if demand > capacity:
            excess.append({"kappa": kappa, "labels": owners, "demand": demand,
                           "capacity": capacity, "excess": demand - capacity})

    a_record = parameters[1]
    require((a_record["m"], a_record["top_area"], a_record["L"]) ==
            (1, 3 * n - 3, 3 * n - 3), (n, "A*C3 augmentation"))
    require(a_record["kappa"] == (n * n - 3 * n + 4) // 2,
            (n, "A*C3 kappa"))
    require(2 * a_record["r_req"] == (n - 1) * (n - 2), (n, "A*C3 r_req"))

    c5_repair = None
    if n >= 6:
        c5_addition = next(record for record in additions if record["label"] == "C5")
        require(c5_addition["word"] == c5_external_predecessor(n),
                (n, "deterministic C5 predecessor"))
        c5 = next(record for record in parameters if record["label"] == "C5")
        require((c5["m"], c5["top_area"], c5["L"]) ==
                (4 * n - 5, 5 * n - 9, n - 3), (n, "C5 parameters"))
        require(2 * c5["kappa"] == n * n - n + 4, (n, "C5 kappa"))
        require(2 * c5["r_req"] == (n - 2) * (n - 7), (n, "C5 r_req"))
        c5_repair = {
            "predecessor_blocks": list(ot.blocks_of_word(c5_external_predecessor(n))),
            "m": c5["m"], "top_area": c5["top_area"], "L": c5["L"],
            "kappa": c5["kappa"], "r_req": c5["r_req"],
        }

    return {
        "n": n,
        "old_vertices": len(old_vertices),
        "paths": len(cover),
        "added_vertices": expected_added,
        "total_vertices": len(flat),
        "parity_failure_labels_repaired": failed,
        "all_paths_fully_length_integral": True,
        "bottom_area_certificate": bottom_certificate,
        "external_successor_certificate": successor_certificate,
        "additions": additions,
        "path_parameters": parameters,
        "rank_records": rank_records,
        "residual_diagonal_compatible": not excess,
        "residual_length_excess": excess,
        "zero_length_multiplicity_labels": zero_capacity_labels,
        "C5_repair": c5_repair,
        "cover_sha256": canonical_digest(cover),
        "additions_sha256": canonical_digest(additions),
        "direct_full_induced_edge_check": full_induced_edges,
        "target_file_read": False,
        "solver_or_matching_used": False,
        "minimum_path_cover_on_enlarged_graph_claimed": False,
        "minimum_external_additions_claimed": False,
        "full_target_compatibility_claimed": False,
        "complete_E_n_cover": False,
        "finite_check_is_not_general_proof": True,
    }


def verify_formula_range(min_n: int, max_n: int) -> dict:
    require(type(min_n) is int and type(max_n) is int and 5 <= min_n <= max_n <= 60,
            (min_n, max_n))
    rows = [verify_order(n, full_induced_edges=False) for n in range(min_n, max_n + 1)]
    require(all(row["all_paths_fully_length_integral"] for row in rows),
            (min_n, max_n, "length integrality"))
    return {
        "orders_checked": [min_n, max_n],
        "orders_count": len(rows),
        "paths_checked": sum(int(row["paths"]) for row in rows),
        "old_vertices_checked": sum(int(row["old_vertices"]) for row in rows),
        "external_vertices_added": sum(int(row["added_vertices"]) for row in rows),
        "total_vertices_checked": sum(int(row["total_vertices"]) for row in rows),
        "middle_bottom_areas_checked": sum(
            int(row["bottom_area_certificate"]["middle_paths"]) for row in rows),
        "rank_groups_checked": sum(len(row["rank_records"]) for row in rows),
        "all_orders_fully_length_integral": True,
        "all_added_vertices_distinct_and_external": True,
        "residual_diagonal_obstruction_orders": [int(row["n"]) for row in rows
                                                 if not row["residual_diagonal_compatible"]],
        "residual_diagonal_passing_orders": [int(row["n"]) for row in rows
                                             if row["residual_diagonal_compatible"]],
        "arbitrary_order_gaussian_capacity_claimed": False,
        "finite_checks_are_not_general_proof": True,
    }


def build_analysis(case_max_n: int = 10, formula_max_n: int = 40) -> dict:
    require(type(case_max_n) is int and 5 <= case_max_n <= 12, case_max_n)
    require(type(formula_max_n) is int and case_max_n < formula_max_n <= 60,
            (case_max_n, formula_max_n))
    return {
        "metadata": {
            "witness_kind": "external-integral-augmentation-round53-v1",
            "round": 53,
            "date": "2026-12-01",
            "construction_reads_target_coefficients": False,
            "target_file_read": False,
            "solver_used": False,
            "matching_enumeration_used": False,
            "old_official_family_modified": False,
            "general_proof": "文档/定理/图外延拓与长度整性.md",
            "arbitrary_order_external_augmentation": True,
            "arbitrary_order_all_paths_length_integral": True,
            "path_count_remains": "2n-3",
            "added_vertex_count": "2n-5-floor((n-1)/2)",
            "minimum_external_additions_proved": False,
            "minimum_path_cover_on_enlarged_graph_claimed": False,
            "complete_E_n_cover": False,
            "arbitrary_order_gaussian_capacity_proved": False,
            "gaussian_capacity_implies_full_target_compatibility": False,
            "postconstruction_saved_target_audit_in_this_witness": False,
            "r_req_is_only_a_model_forced_parameter": True,
            "negative_r_req_alone_used_as_obstruction": False,
            "new_official_chains_added": 0,
            "official_coverage_changed": False,
            "natural_area_partner_found": False,
            "complete_path_decomposition": False,
            "finite_regressions_are_not_general_proofs": True,
        },
        "generation": {"case_max_n": case_max_n, "formula_max_n": formula_max_n},
        "inverse_rule_regression": verify_inverse_rules(6),
        "case_regression": [verify_order(n, full_induced_edges=True)
                            for n in range(5, case_max_n + 1)],
        "closed_formula_regression": verify_formula_range(case_max_n + 1, formula_max_n),
    }


def audit_saved_targets(path: str | Path, max_n: int = 9) -> list[dict]:
    """Independent post-construction audit; never called by ``build_analysis``."""
    require(type(max_n) is int and 5 <= max_n <= 9, max_n)
    # Freeze the construction and its necessary checks before consulting targets.
    frozen = {n: verify_order(n, full_induced_edges=False) for n in range(5, max_n + 1)}
    targets = research.load_targets(path)
    results = []
    for n in range(5, max_n + 1):
        row = frozen[n]
        target_strings = collections.Counter(research.sl2_decompose(targets[n]))
        required = collections.Counter(
            (int(record["m"]), int(record["L"])) for record in row["path_parameters"])
        matches = []
        for record in row["path_parameters"]:
            pair = (int(record["m"]), int(record["L"]))
            if target_strings[pair]:
                matches.append({"label": record["label"], "m": pair[0], "L": pair[1],
                                "target_multiplicity": target_strings[pair]})
        results.append({
            "n": n,
            "target_status": "committed_direct_record" if n <= 6 else "conditional_completion",
            "matches": matches,
            "non_H_matching_paths": sum(item["label"] != "H" for item in matches),
            "whole_augmented_cover_pair_multiset_subset": not bool(required - target_strings),
            "missing_path_pair_multiplicity": sum((required - target_strings).values()),
            "all_paths_fully_length_integral": row["all_paths_fully_length_integral"],
            "residual_diagonal_compatible": row["residual_diagonal_compatible"],
            "construction_frozen_before_target_read": True,
            "finite_audit_is_not_arbitrary_order_proof": True,
        })
    return results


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
