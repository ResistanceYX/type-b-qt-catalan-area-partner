#!/usr/bin/env python3
"""Isolated vertices in the augmented promoted-cover candidate.

Round 40 proves the statements in 成果.md §45.  The candidate consists of all
preserved promoted covers together with the good diagonal unit covers from
round 39.  An explicit promoted word is isolated for every n>=3; away from the
central rank this obstructs a complete rank-symmetric saturated chain
decomposition using only those edges.  A second explicit family shows that the
preserved graph itself has multiple predecessors for every n>=3.

No target coefficients or solvers are used, and no official chain is added.
"""

from __future__ import annotations

import argparse
import collections
import hashlib
import json
from pathlib import Path

from typeb.transport import promotion_covers as pc
from typeb.transport import unit_cover_conflicts as uc


class VerificationError(ValueError):
    """An augmented-cover incidence, area formula, or witness failed."""


def require(condition: bool, message: object) -> None:
    if not condition:
        raise VerificationError(message)


def digest_update(digest: "hashlib._Hash", record: dict) -> None:
    digest.update(json.dumps(record, sort_keys=True, separators=(",", ":")).encode())
    digest.update(b"\n")


def promotion(word: str, promotions: dict[str, dict] | None = None) -> dict:
    promotions = promotions or {}
    return promotions.get(word) or pc.promotion_record(word)


def local_predecessors(word: str) -> list[str]:
    """All area-one cover predecessors, valleys first and terminal last."""
    pc.validate_word(word)
    require(len(word) % 2 == 0, word)
    result = []
    for position in range(len(word) - 1):
        if word[position:position + 2] == "NE":
            predecessor = word[:position] + "EN" + word[position + 2:]
            pc.validate_word(predecessor)
            require(word in pc.local_covers(predecessor), (predecessor, word))
            result.append(predecessor)
    if word.endswith("N"):
        predecessor = word[:-1] + "E"
        pc.validate_word(predecessor)
        require(word in pc.local_covers(predecessor), (predecessor, word))
        result.append(predecessor)
    return result


def cover_record(word: str, cover: str, promotions: dict[str, dict] | None = None) -> dict:
    if word.endswith("E") and cover == word[:-1] + "N":
        return pc.terminal_record(word, cover, promotions)
    return pc.valley_record(word, cover, promotions)


def is_preserved_kind(kind: str) -> bool:
    return kind in {"stable_valley", "preserved_terminal"}


def candidate_original_word(n: int) -> str:
    require(type(n) is int and n >= 3, n)
    return "NNEE" + "N" * (2 * n - 4)


def candidate_promoted_word(n: int) -> str:
    require(type(n) is int and n >= 3, n)
    return "NE" + "N" * (2 * n - 3) + "E"


def valid_tail(word: str, semilength: int) -> bool:
    if len(word) != 2 * semilength:
        return False
    if word:
        pc.validate_word(word)
    return True


def good_original_source_roles(word: str) -> list[str]:
    """Parse the finite side of a diagonal good pair without enumerating pairs.

    A lower source is R S R and an upper source is R S R[:-1] N, where R is
    the primitive first-return block.  These conditions are also sufficient.
    """
    pc.validate_word(word)
    require(len(word) % 2 == 0 and len(word) > 0, word)
    n = len(word) // 2
    k = pc.first_return(word)
    if k is None or 2 * k > n:
        return []
    r_block = word[:2 * k]
    if not uc.is_primitive_dyck_word(r_block, k):
        return []
    tail_semilength = n - 2 * k
    roles = []
    for role, suffix in (("lower", r_block), ("upper", r_block[:-1] + "N")):
        if not word.endswith(suffix):
            continue
        tail_end = len(word) - len(suffix)
        tail = word[2 * k:tail_end]
        if valid_tail(tail, tail_semilength):
            require(word == r_block + tail + suffix, (word, role))
            roles.append(role)
    return roles


def iter_good_pair_records(n: int, promotions: dict[str, dict] | None = None):
    """Enumerate only the diagonal positive class, which gives all good covers."""
    require(type(n) is int and n >= 1, n)
    for k in range(1, n // 2 + 1):
        for a in uc.primitive_dyck_words(k):
            for tail in uc.nonnegative_words(n - 2 * k):
                record = uc.unit_pair_record("positive", k, k, a, a, tail, promotions)
                require(record["good_pair"] and record["lower_is_cover"]
                        and record["upper_is_cover"], record)
                yield record


def good_cover_edges(n: int, promotions: dict[str, dict] | None = None) -> set[tuple[str, str]]:
    edges = set()
    targets = set()
    for record in iter_good_pair_records(n, promotions):
        for source_key, target_key in (
            ("finite_promoted", "no_return_promoted"),
            ("finite_cover_promoted", "no_return_cover_promoted"),
        ):
            source, target = record[source_key], record[target_key]
            require(target in pc.local_covers(source), (source, target))
            require(target not in targets, (target, record))
            targets.add(target)
            edges.add((source, target))
    require(len(edges) == len(targets) == uc.good_cover_edge_count(n), n)
    return edges


def candidate_record(n: int, promotions: dict[str, dict] | None = None) -> dict:
    """The isolated word N E N^(2n-3) E and its complete local incidence."""
    promotions = promotions or {}
    original = candidate_original_word(n)
    expected_promoted = candidate_promoted_word(n)
    original_p = promotion(original, promotions)
    promoted = original_p["image"]
    require(promoted == expected_promoted, (n, original, promoted, expected_promoted))
    require(pc.first_return(original) == 2, original)
    require(pc.area(promoted) == n * (n - 2), (n, promoted, pc.area(promoted)))

    valley_predecessor = "NENE" + "N" * (2 * n - 4)
    terminal_predecessor = "NNEE" + "N" * (2 * n - 5) + "E"
    valley_successor = "NNE" + "NE" + "N" * (2 * n - 5)
    predecessors = local_predecessors(original)
    successors = pc.local_covers(original)
    require(predecessors == [valley_predecessor, terminal_predecessor],
            (n, predecessors, valley_predecessor, terminal_predecessor))
    require(successors == [valley_successor], (n, successors, valley_successor))

    incoming_valley = cover_record(valley_predecessor, original, promotions)
    incoming_terminal = cover_record(terminal_predecessor, original, promotions)
    outgoing_valley = cover_record(original, valley_successor, promotions)
    require(incoming_valley["kind"] == "first_return_cutting_valley", incoming_valley)
    require(incoming_terminal["kind"] == "nonpreserved_terminal", incoming_terminal)
    require(outgoing_valley["kind"] == "first_return_cutting_valley", outgoing_valley)
    require(not any(is_preserved_kind(record["kind"]) for record in (
        incoming_valley, incoming_terminal, outgoing_valley)), n)

    # Good targets have no return on the original side.  A finite-return word
    # can only be a good source; the direct parser excludes both source roles.
    source_roles = good_original_source_roles(original)
    require(source_roles == [], (n, original, source_roles))
    if original.endswith("N"):
        # Make the decisive suffix visible: with R=NNEE, an upper good source
        # would end in R[:-1]N=NNEN, whereas this word ends only in N's.
        require(original.startswith("NNEE") and not original.endswith("NNEN"), original)
    area_value = n * (n - 2)
    central = 2 * area_value == n * n
    require(central == (n == 4), (n, area_value, central))
    return {
        "n": n,
        "original_word": original,
        "promoted_word": promoted,
        "promoted_area": original_p["image_area"],
        "expected_promoted_area": area_value,
        "maximum_rank": n * n,
        "twice_area_minus_maximum_rank": 2 * area_value - n * n,
        "is_central_rank": central,
        "valley_predecessor": valley_predecessor,
        "valley_predecessor_kind": incoming_valley["kind"],
        "terminal_predecessor": terminal_predecessor,
        "terminal_predecessor_kind": incoming_terminal["kind"],
        "valley_successor": valley_successor,
        "valley_successor_kind": outgoing_valley["kind"],
        "original_cover_predecessors_checked": len(predecessors),
        "original_cover_successors_checked": len(successors),
        "preserved_original_indegree": 0,
        "preserved_original_outdegree": 0,
        "good_original_source_roles": source_roles,
        "good_original_target_possible": False,
        "promoted_candidate_isolated_in_augmented_candidate": True,
        "off_center_isolation_obstructs_rank_symmetric_decomposition": not central,
        "order_four_forces_at_most_a_central_singleton_not_an_obstruction": n == 4,
    }


def collision_words(n: int) -> tuple[str, str, str]:
    require(type(n) is int and n >= 3, n)
    prefix = "NE" * (n - 3)
    return (prefix + "NNNENE", prefix + "NNENNE", prefix + "NNNEEN")


def collision_record(n: int, promotions: dict[str, dict] | None = None) -> dict:
    """Two stable-valley predecessors of one target, before and after promotion."""
    promotions = promotions or {}
    target, first, second = collision_words(n)
    require(target != first and target != second and first != second, n)
    left = cover_record(first, target, promotions)
    right = cover_record(second, target, promotions)
    require(left["kind"] == right["kind"] == "stable_valley", (left, right))
    require(left["cover_image"] == right["cover_image"], (left, right))
    require(left["word_image"] != right["word_image"], (left, right))
    return {
        "n": n,
        "original_target": target,
        "first_original_predecessor": first,
        "second_original_predecessor": second,
        "first_kind": left["kind"],
        "second_kind": right["kind"],
        "promoted_target": left["cover_image"],
        "first_promoted_predecessor": left["word_image"],
        "second_promoted_predecessor": right["word_image"],
        "distinct_promoted_predecessors": True,
        "preserved_graph_itself_is_predecessor_unique": False,
    }


def verify_closed_families(max_order: int = 80) -> None:
    require(type(max_order) is int and 3 <= max_order <= 80, max_order)
    for n in range(3, max_order + 1):
        candidate = candidate_record(n)
        require(candidate["promoted_area"] == n * (n - 2), candidate)
        require(candidate["is_central_rank"] == (n == 4), candidate)
        require(candidate["off_center_isolation_obstructs_rank_symmetric_decomposition"]
                == (n != 4), candidate)
        collision = collision_record(n)
        require(collision["distinct_promoted_predecessors"], collision)


def integer_counter(counter: collections.Counter) -> dict[str, int]:
    return {str(key): counter[key] for key in sorted(counter)}


def verify_augmented_graph(max_n: int = 8) -> list[dict]:
    require(type(max_n) is int and 1 <= max_n <= 8, max_n)
    reports = []
    for n in range(1, max_n + 1):
        path_list = pc.paths(n)
        legal = set(path_list)
        promotions = {word: pc.promotion_record(word) for word in path_list}
        require({record["image"] for record in promotions.values()} == legal, n)
        preserved_targets, preserved_edges = uc.preserved_cover_graph(path_list, promotions)
        good_edges = good_cover_edges(n, promotions)
        require(not (preserved_edges & good_edges), n)
        augmented_edges = preserved_edges | good_edges
        indegree = collections.Counter(target for _, target in augmented_edges)
        outdegree = collections.Counter(source for source, _ in augmented_edges)
        preserved_indegree = collections.Counter(target for _, target in preserved_edges)
        isolated = sorted(word for word in path_list
                          if indegree[word] == 0 and outdegree[word] == 0)
        off_center = [word for word in isolated if 2 * pc.area(word) != n * n]
        isolated_digest = hashlib.sha256()
        for word in isolated:
            digest_update(isolated_digest, {
                "word": word,
                "area": pc.area(word),
                "original_preimage": next(record["word"] for record in promotions.values()
                                           if record["image"] == word),
                "is_central_rank": 2 * pc.area(word) == n * n,
            })

        candidate = collision = None
        if n >= 3:
            candidate = candidate_record(n, promotions)
            word = candidate["promoted_word"]
            require(indegree[word] == outdegree[word] == 0, (n, word))
            require(word in isolated, (n, word, isolated))
            require(candidate["is_central_rank"] == (n == 4), candidate)
            collision = collision_record(n, promotions)
            target = collision["promoted_target"]
            require({collision["first_promoted_predecessor"],
                     collision["second_promoted_predecessor"]}
                    <= set(preserved_targets[target]), collision)
            require(preserved_indegree[target] >= 2, collision)

        reports.append({
            "n": n,
            "paths_checked": len(path_list),
            "preserved_cover_edges": len(preserved_edges),
            "good_cover_edges": len(good_edges),
            "augmented_cover_edges": len(augmented_edges),
            "preserved_and_good_edge_duplicates": 0,
            "preserved_targets": len(preserved_targets),
            "preserved_multi_predecessor_targets": sum(
                len(sources) > 1 for sources in preserved_targets.values()),
            "maximum_preserved_indegree": max(
                [0] + [len(sources) for sources in preserved_targets.values()]),
            "preserved_positive_indegree_histogram": integer_counter(collections.Counter(
                len(sources) for sources in preserved_targets.values())),
            "augmented_isolated_vertices": len(isolated),
            "augmented_off_center_isolated_vertices": len(off_center),
            "augmented_isolated_area_histogram": integer_counter(collections.Counter(
                pc.area(word) for word in isolated)),
            "augmented_isolated_rows_sha256": isolated_digest.hexdigest(),
            "explicit_candidate": candidate,
            "explicit_preserved_collision": collision,
            "off_center_isolation_obstructs_rank_symmetric_decomposition": bool(off_center),
            "finite_isolated_count_is_not_a_general_classification": True,
        })
    if max_n == 8:
        require(sum(row["paths_checked"] for row in reports) == 17576, reports)
        require(sum(row["preserved_cover_edges"] for row in reports) == 50747, reports)
        require(sum(row["good_cover_edges"] for row in reports) == 2794, reports)
        require(sum(row["augmented_cover_edges"] for row in reports) == 53541, reports)
        require(sum(row["augmented_isolated_vertices"] for row in reports) == 7, reports)
        require(sum(row["augmented_off_center_isolated_vertices"] for row in reports) == 6,
                reports)
        require(sum(row["preserved_multi_predecessor_targets"] for row in reports) == 16006,
                reports)
        require([row["maximum_preserved_indegree"] for row in reports]
                == [1, 1, 2, 3, 4, 5, 6, 7], reports)
    return reports


def representative_examples() -> dict:
    return {
        "minimum_off_center_isolation": candidate_record(3),
        "central_isolation_at_order_four": candidate_record(4),
        "order_five_off_center_isolation": candidate_record(5),
        "minimum_preserved_collision": collision_record(3),
    }


def build_analysis(max_n: int = 8) -> dict:
    require(type(max_n) is int and 1 <= max_n <= 8, max_n)
    verify_closed_families(80)
    return {
        "metadata": {
            "witness_kind": "augmented-cover-obstruction-round40-v1",
            "round": 40,
            "date": "2026-11-30",
            "max_n": max_n,
            "general_theorem_reference": "成果.md §45",
            "construction_reads_target_coefficients": False,
            "target_file_read": False,
            "solver_used": False,
            "project_dependencies": ["promotion_covers.py", "unit_cover_conflicts.py"],
            "closed_families_checked_through_order": 80,
            "general_results": [
                "For n>=3, promotion(N^2E^2N^(2n-4))=NEN^(2n-3)E is isolated in the preserved-plus-good candidate.",
                "The isolated word has area n(n-2), twice whose value minus n^2 is n(n-4).",
                "For n=3 and every n>=5, the off-center isolated word excludes a complete rank-symmetric saturated chain decomposition using only this candidate edge set.",
                "At n=4 the isolated word is central; it forces a singleton if rank symmetry is required, but is not an impossibility proof.",
                "For every n>=3 the preserved graph itself has an explicit target with two stable-valley predecessors.",
            ],
            "restricted_to_preserved_plus_good_edges": True,
            "additional_nonunit_or_other_nonpreserved_edges_not_excluded": True,
            "positive_rank_chain_starts_are_allowed_in_general": True,
            "missing_predecessor_alone_does_not_obstruct_chain_decomposition": True,
            "finite_isolated_counts_are_general_classification": False,
            "new_chains_added_to_official_family": 0,
            "chain_count_or_coverage_changed": False,
            "natural_area_partner_found": False,
            "complete_path_decomposition": False,
            "finite_regressions_are_not_general_proofs": True,
        },
        "augmented_cover_regression": verify_augmented_graph(max_n),
        "representative_examples": representative_examples(),
    }


def verify_witness(path: str | Path) -> dict:
    saved = json.loads(Path(path).read_text(encoding="utf-8"))
    require(type(saved) is dict and set(saved) == {
        "metadata", "augmented_cover_regression", "representative_examples",
    }, "unexpected top-level fields")
    metadata = saved.get("metadata", {})
    require(metadata.get("witness_kind") == "augmented-cover-obstruction-round40-v1", metadata)
    require(saved == build_analysis(metadata.get("max_n")),
            "saved witness differs from deterministic reconstruction")
    return {
        "n_records": len(saved["augmented_cover_regression"]),
        "paths_checked": sum(row["paths_checked"] for row in saved["augmented_cover_regression"]),
        "preserved_cover_edges": sum(row["preserved_cover_edges"]
                                     for row in saved["augmented_cover_regression"]),
        "good_cover_edges": sum(row["good_cover_edges"]
                                for row in saved["augmented_cover_regression"]),
        "augmented_cover_edges": sum(row["augmented_cover_edges"]
                                     for row in saved["augmented_cover_regression"]),
        "explicit_isolated_family_checked_through_order": metadata[
            "closed_families_checked_through_order"],
        "finite_isolated_vertices": sum(row["augmented_isolated_vertices"]
                                        for row in saved["augmented_cover_regression"]),
        "finite_off_center_isolated_vertices": sum(
            row["augmented_off_center_isolated_vertices"]
            for row in saved["augmented_cover_regression"]),
        "target_file_read": False,
        "restricted_edge_set_obstruction_only": True,
        "new_chains_added_to_official_family": 0,
        "natural_area_partner_claimed": False,
        "complete_decomposition_claimed": False,
    }


def main() -> None:
    if not __debug__:
        raise SystemExit("optimized mode disables construction checks; refusing to run")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--max-n", type=int, default=8)
    parser.add_argument("--output", type=Path)
    parser.add_argument("--force", action="store_true")
    parser.add_argument("--verify", type=Path)
    args = parser.parse_args()
    require(not (args.output and args.verify), "choose --output or --verify")
    if args.verify:
        require(not args.force, "--force is meaningless with --verify")
        print(json.dumps(verify_witness(args.verify), ensure_ascii=False, indent=2))
        return
    result = build_analysis(args.max_n)
    text = json.dumps(result, ensure_ascii=False, indent=2) + "\n"
    if args.output:
        if args.output.exists() and not args.force:
            raise SystemExit(f"refusing to overwrite {args.output}; pass --force explicitly")
        args.output.write_text(text, encoding="utf-8")
    else:
        print(text, end="")


if __name__ == "__main__":
    main()
