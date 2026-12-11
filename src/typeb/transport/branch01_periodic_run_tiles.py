#!/usr/bin/env python3
"""Branch 01, Round 006: periodic run tiles and unrestricted uniqueness.

Run-local words give an exact shifted calculus for even-descent rows R and
odd-zero rows Z.  On the period-three row system, residual mass six bounds
every positive-loss run to length at most ten and value at most seven.  A
finite local signature search leaves nine start-legal tiles.  Their mass
assembly gives exactly two H decorations or one Q decoration plus the
ordinary terminal row.  Consequently the whole periodic R-group has
C(r,2)+(r-1) words in r keys, and the unrestricted target periodic fiber is
exactly the contact family of size C(r,2), for every rank r>=3.

No saved coefficient target or solver is used.  Old witnesses are never read
by the constructor and are never overwritten.  The all-gap-six cross-order
maximum is not settled by this periodic theorem.
"""
from __future__ import annotations

import argparse
import collections
import hashlib
import itertools
import json
import math
from pathlib import Path
import sys

from . import branch01_residual_fixed_gap_fibers as previous

ROOT = Path(__file__).resolve().parents[3]
DEFAULT_WITNESS = ROOT / "见证" / "运输" / "branch01-periodic-run-tiles.json"
VerificationError = previous.VerificationError
require = previous.require
canonical_bytes = previous.canonical_bytes

BRANCH = "01"
ROUND = 6
DATE = "2026-12-11"
PUBLIC_BASE_COMMIT = previous.PUBLIC_BASE_COMMIT
PREVIOUS_ROUND_COMMIT = "8a5771540b7c74af9d8fa5efda41f765411bebcf"
RUN_DECOMPOSITION_ORDERS = tuple(range(1, 9))
FULL_PERIODIC_GROUP_RANKS = tuple(range(3, 11))
FORMULA_REPLAY_RANKS = (3, 4, 5, 6, 7, 8, 10, 25, 100, 1000)
PERIODIC_GAP = 6
MAX_RUN_LENGTH = 10
MAX_LOSS_VALUE = 7


def periodic_parameters(rank: int) -> tuple[int, tuple[int, ...], set[int]]:
    require(type(rank) is int and rank >= 3, rank)
    n = 3 * rank
    rows = tuple(range(0, n, 3))
    closure = set(rows) | {row + 1 for row in rows}
    return n, rows, closure


def run_local_signature(start: int, run, terminal: bool) -> dict:
    """Shift the primitive-component signature by 2*start character positions."""
    require(type(start) is int and start >= 0 and type(terminal) is bool,
            (start, terminal))
    run = tuple(run)
    require(run and all(type(value) is int and value > 0 for value in run), run)
    order = len(run) + int(not terminal)
    beta = run + ((0,) if not terminal else ())
    word = previous.word_from_losses(order, beta)
    signature = previous.descent_signature(word)
    even = {start + position // 2 - 1 for position in signature if position % 2 == 0}
    zero = {start + row for row in range(order) if 2 * row + 1 not in signature}
    return {"start": start, "run": list(run), "terminal": terminal,
            "local_order": order, "local_losses": list(beta), "local_word": word,
            "local_signature": list(signature),
            "even_rows": sorted(even), "zero_rows": sorted(zero)}


def run_signature_decomposition(word: str) -> dict:
    """Rebuild R and Z solely from disjoint run-local primitive words."""
    n = len(word) // 2
    previous.validate_order(n)
    beta = previous.losses_from_word(word)
    signature = previous.descent_signature(word)
    expected_even = set(previous.even_rows_from_signature(n, signature))
    expected_zero = previous.zero_rows_from_signature(n, signature)
    even = set()
    zero = set()
    records = []
    covered = set()
    for start, run, terminal in previous.positive_loss_runs(beta):
        record = run_local_signature(start, run, terminal)
        segment = set(range(start, start + record["local_order"]))
        require(not covered & segment, (word, start, record, covered))
        covered |= segment
        even |= set(record["even_rows"])
        zero |= set(record["zero_rows"])
        records.append(record)
    require(even == expected_even and zero == expected_zero,
            (word, beta, even, expected_even, zero, expected_zero))
    require(previous.signature_from_zero_even(n, zero, sorted(even)) == signature,
            (word, "shifted signature reconstruction"))
    return {"order": n, "word": word, "loss_vector": list(beta),
            "even_rows": sorted(even), "zero_rows": sorted(zero),
            "covered_rows": sorted(covered), "runs": records}


def run_decomposition_census(n: int) -> dict:
    previous.validate_order(n)
    count = run_count = 0
    for word in previous.ballot_words(n):
        record = run_signature_decomposition(word)
        count += 1
        run_count += len(record["runs"])
    require(count == math.comb(2 * n, n), (n, count))
    return {"order": n, "actual_path_count": count,
            "run_local_signature_reconstructions": count,
            "positive_loss_run_count": run_count,
            "even_or_zero_row_mismatches": 0,
            "all_shifted_local_signatures_matched": True}


def periodic_tile_table() -> dict:
    """Exhaust the arbitrary-rank finite run problem inside the proved bounds."""
    tiles = []
    tested = fitted = 0
    for phase in range(3):
        for length in range(1, MAX_RUN_LENGTH + 1):
            for terminal in (False, True):
                if terminal and (phase + length - 1) % 3 != 2:
                    continue
                if not terminal and (phase + length) % 3 == 0:
                    continue
                base = tuple(int((phase + row) % 3 == 0) for row in range(length))
                for mass in range(PERIODIC_GAP + 1):
                    for gamma in previous.residual_vectors(length, mass):
                        if any(base[row] == 0 and gamma[row] == 0
                               for row in range(length)):
                            continue
                        beta = tuple(base[row] + gamma[row] for row in range(length))
                        require(max(beta) <= MAX_LOSS_VALUE, (phase, beta))
                        tested += 1
                        local_order = length + int(not terminal)
                        local_beta = beta + ((0,) if not terminal else ())
                        if previous.fitted_partition_from_beta(local_order, local_beta) is None:
                            continue
                        fitted += 1
                        record = run_local_signature(0, beta, terminal)
                        even = set(record["even_rows"])
                        mandatory = {row for row, value in enumerate(base) if value}
                        if even != mandatory:
                            continue
                        zero = set(record["zero_rows"])
                        closure = even | {row + 1 for row in even}
                        tiles.append({
                            "phase": phase, "run": list(beta), "terminal": terminal,
                            "mass": mass, "gamma": list(gamma),
                            "even_rows": sorted(even), "zero_rows": sorted(zero),
                            "external_zero_rows": sorted(zero - closure),
                            "start_legal": phase != 1,
                            "exact_target_tile": zero == closure,
                            "local_word": record["local_word"],
                            "local_order": local_order,
                        })
    expected_all = {
        (0, (1,), False), (0, (1, 2, 1), True), (0, (1, 3, 1), True),
        (0, (1, 2, 1, 1), False), (0, (1, 2, 1, 1, 2, 1), True),
        (0, (1, 2, 1, 1, 2, 1, 1), False),
        (1, (2, 1), True), (1, (3, 1), True), (1, (2, 1, 1), False),
        (1, (2, 1, 1, 2, 1), True), (1, (2, 1, 1, 2, 1, 1), False),
        (2, (1,), True), (2, (3, 2, 1), False), (2, (3, 2, 1, 1), True),
    }
    actual_all = {(row["phase"], tuple(row["run"]), row["terminal"]) for row in tiles}
    require(actual_all == expected_all and len(tiles) == 14, (actual_all, expected_all))
    legal = [row for row in tiles if row["start_legal"]]
    exact = [row for row in legal if row["exact_target_tile"]]
    require(len(legal) == 9 and len(exact) == 5, (len(legal), len(exact)))
    positive_masses = sorted({row["mass"] for row in legal if row["mass"]})
    mass_combinations = []
    for count in range(1, PERIODIC_GAP + 1):
        for parts in itertools.combinations_with_replacement(positive_masses, count):
            if sum(parts) == PERIODIC_GAP and parts.count(1) <= 1:
                mass_combinations.append(list(parts))
    mass_combinations.sort(key=lambda parts: (max(parts), parts))
    require(mass_combinations == [[3, 3], [1, 5], [6]], mass_combinations)
    return {"proved_bounds": {"maximum_even_rows_per_run": 4,
                               "maximum_non_even_positive_rows_per_run": 6,
                               "maximum_positive_run_length": 10,
                               "maximum_loss_value": 7},
            "tested_candidate_count": tested, "fitted_local_candidate_count": fitted,
            "all_even_preserving_tiles": tiles,
            "start_legal_tile_count": len(legal),
            "start_legal_tile_shapes": [[row["phase"], row["run"], row["terminal"],
                                          row["mass"], row["external_zero_rows"]]
                                         for row in legal],
            "exact_target_tile_count": len(exact),
            "exact_target_tile_shapes": [[row["phase"], row["run"], row["terminal"],
                                           row["mass"]] for row in exact],
            "positive_tile_masses": positive_masses,
            "mass_six_assemblies_with_at_most_one_terminal_tau": mass_combinations,
            "phase_one_start_rows_excluded_by_preceding_periodic_even_row": True,
            "only_H_pair_or_Q_plus_terminal_assemblies": True}


def h_residual(rank: int, heavy_starts) -> tuple[int, ...]:
    n, rows, _ = periodic_parameters(rank)
    heavy = tuple(heavy_starts)
    candidates = tuple(range(1, n, 3))
    require(len(heavy) == 2 and list(heavy) == sorted(set(heavy)) and
            all(row in candidates for row in heavy), (rank, heavy))
    gamma = [0] * n
    for row in heavy:
        gamma[row] = 2
        gamma[row + 1] = 1
    require(sum(gamma) == 6 and not set(rows) & {row for h in heavy for row in (h, h + 1)},
            (rank, heavy))
    return tuple(gamma)


def q_residual(rank: int, heavy: int) -> tuple[int, ...]:
    n, _, _ = periodic_parameters(rank)
    require(heavy in range(2, n - 2, 3), (rank, heavy))
    gamma = [0] * n
    gamma[heavy] = 3
    gamma[heavy + 1] = 1
    gamma[heavy + 2] = 1
    gamma[n - 1] = 1
    require(sum(gamma) == 6, (rank, heavy, gamma))
    return tuple(gamma)


def predicted_periodic_readings(rank: int):
    n, _, _ = periodic_parameters(rank)
    for pair in itertools.combinations(range(1, n, 3), 2):
        yield "H", pair, h_residual(rank, pair)
    for heavy in range(2, n - 2, 3):
        yield "Q", heavy, q_residual(rank, heavy)


def periodic_member(rank: int, kind: str, parameters,
                    check_legacy_root: bool = False) -> dict:
    n, rows, closure = periodic_parameters(rank)
    if kind == "H":
        pair = tuple(parameters)
        gamma = h_residual(rank, pair)
        expected_zero = set(closure)
    else:
        require(kind == "Q", (rank, kind, parameters))
        heavy = parameters
        gamma = q_residual(rank, heavy)
        expected_zero = set(closure) | {heavy, heavy + 3, n - 1}
    beta = previous.residual_beta(n, rows, gamma)
    partition = previous.fitted_partition_from_beta(n, beta)
    require(partition is not None, (rank, kind, parameters, beta))
    word = previous.word_from_losses(n, beta)
    signature = previous.descent_signature(word)
    require(previous.even_rows_from_signature(n, signature) == rows and
            previous.zero_rows_from_signature(n, signature) == expected_zero and
            previous.losses_from_word(word) == beta and sum(beta) == rank + 6,
            (rank, kind, parameters, word, signature))
    skeleton = previous.fast_skeleton(word)
    require(skeleton["actual_gap"] == 6, (rank, kind, parameters, skeleton))
    if kind == "H":
        contact = previous.contact_member(n, pair, rows, check_legacy_root, True)
        require(contact["word"] == word and skeleton["label"] in previous.CONTACT_LABELS,
                (rank, pair, word, contact, skeleton))
    else:
        expected_label = "T(3,2,1,1)" if parameters == n - 4 else "N(3,2,1)+tau"
        require(skeleton["label"] == expected_label,
                (rank, parameters, skeleton["label"], expected_label))
    if check_legacy_root:
        require(previous.previous.root_filter_partition(n, word) == partition and
                previous.previous.path_from_partition(n, partition) == word,
                (rank, kind, parameters, "legacy root inverse"))
    return {"rank": rank, "order": n, "kind": kind,
            "parameters": list(pair) if kind == "H" else parameters,
            "residual_losses": list(gamma), "loss_vector": list(beta),
            "word": word, "area": rank + 6, "even_rows": list(rows),
            "zero_rows": sorted(expected_zero), "signature": list(signature),
            "skeleton": skeleton["label"], "strict_partition": list(partition),
            "legacy_root_checked": check_legacy_root}


def periodic_r_group(rank: int, include_words: bool = False,
                     check_legacy_root: bool = False) -> dict:
    n, rows, closure = periodic_parameters(rank)
    members = [periodic_member(rank, kind, parameters, check_legacy_root)
               for kind, parameters, _ in predicted_periodic_readings(rank)]
    expected_size = math.comb(rank, 2) + rank - 1
    require(len(members) == expected_size and
            len({member["word"] for member in members}) == expected_size and
            len({tuple(member["residual_losses"]) for member in members}) == expected_size,
            (rank, len(members), expected_size))
    groups = collections.defaultdict(list)
    for member in members:
        groups[(member["area"], tuple(member["signature"]))].append(member)
    h_signatures = {tuple(member["signature"]) for member in members if member["kind"] == "H"}
    q_members = [member for member in members if member["kind"] == "Q"]
    require(len(h_signatures) == 1 and len(groups) == rank and
            len(q_members) == rank - 1 and
            len({tuple(member["signature"]) for member in q_members}) == rank - 1 and
            all(tuple(member["signature"]) not in h_signatures for member in q_members),
            (rank, h_signatures, groups))
    target_signature = next(iter(h_signatures))
    target = groups[(rank + 6, target_signature)]
    require(len(target) == math.comb(rank, 2) and
            all(member["kind"] == "H" for member in target) and
            all(len(groups[(member["area"], tuple(member["signature"]))]) == 1
                for member in q_members), (rank, target, q_members))
    key_rows = []
    for (area, signature), group in sorted(groups.items()):
        kinds = collections.Counter(member["kind"] for member in group)
        row = {"area": area, "signature": list(signature), "fiber_size": len(group),
               "kind_histogram": [[kind, kinds[kind]] for kind in sorted(kinds)],
               "is_periodic_target_key": tuple(signature) == target_signature}
        if include_words:
            row["words"] = [member["word"] for member in group]
            row["skeletons"] = [member["skeleton"] for member in group]
        key_rows.append(row)
    return {"rank": rank, "order": n, "area": rank + 6,
            "even_rows": list(rows), "ordinary_closure": sorted(closure),
            "predicted_and_constructed_word_count": expected_size,
            "complete_actual_key_count": len(groups),
            "target_signature": list(target_signature),
            "target_complete_unrestricted_fiber_size": len(target),
            "target_formula": "binomial(rank,2)",
            "exceptional_Q_singleton_key_count": rank - 1,
            "all_exceptional_Q_keys_avoid_target": True,
            "key_rows": key_rows,
            "arbitrary_rank_tile_classification_applies": True}


def actual_periodic_group_audit(rank: int) -> dict:
    """Finite full residual audit, separate from the arbitrary-rank tile proof."""
    n, rows, closure = periodic_parameters(rank)
    predicted = {gamma: (kind, parameters)
                 for kind, parameters, gamma in predicted_periodic_readings(rank)}
    expected = periodic_r_group(rank, False, False)
    fitted = 0
    actual = {}
    for gamma in previous.residual_vectors(n, 6):
        beta = previous.residual_beta(n, rows, gamma)
        if previous.fitted_partition_from_beta(n, beta) is None:
            continue
        fitted += 1
        word = previous.word_from_losses(n, beta)
        signature = previous.descent_signature(word)
        if previous.even_rows_from_signature(n, signature) != rows:
            continue
        require(gamma in predicted, (rank, gamma, word, signature, "unexpected residual"))
        actual[gamma] = (word, signature)
    require(set(actual) == set(predicted), (rank, set(actual) ^ set(predicted)))
    groups = collections.defaultdict(list)
    for gamma, (word, signature) in actual.items():
        kind, parameters = predicted[gamma]
        member = periodic_member(rank, kind, parameters, False)
        require(member["word"] == word and tuple(member["signature"]) == signature,
                (rank, kind, parameters, member, word, signature))
        groups[tuple(signature)].append(member)
    target_signature = tuple(expected["target_signature"])
    require(len(groups) == rank and len(groups[target_signature]) == math.comb(rank, 2) and
            sum(len(group) for group in groups.values()) == len(predicted) and
            all(member["kind"] == "H" for member in groups[target_signature]),
            (rank, groups, expected))
    return {"rank": rank, "order": n,
            "residual_candidate_count": len(previous.residual_vectors(n, 6)),
            "fitted_residual_candidate_count": fitted,
            "even_rows_preserving_word_count": len(actual),
            "predicted_even_rows_preserving_word_count": len(predicted),
            "complete_actual_key_count": len(groups),
            "target_complete_unrestricted_fiber_size": len(groups[target_signature]),
            "exceptional_Q_singleton_key_count": rank - 1,
            "unexpected_or_missing_residual_members": 0,
            "whole_periodic_R_group_matched": True,
            "finite_audit_not_used_as_arbitrary_rank_proof": True}


def periodic_formula_replay(rank: int) -> dict:
    n, _, _ = periodic_parameters(rank)
    h_member = periodic_member(rank, "H", (1, 4), False)
    q_member = periodic_member(rank, "Q", 2, False)
    require(h_member["signature"] != q_member["signature"] and
            set(h_member["zero_rows"]) != set(q_member["zero_rows"]),
            (rank, h_member, q_member))
    return {"rank": rank, "order": n, "area": rank + 6,
            "H_candidate_start_count": rank,
            "H_pair_count": math.comb(rank, 2),
            "Q_singleton_key_count": rank - 1,
            "whole_R_group_word_count": math.comb(rank, 2) + rank - 1,
            "whole_R_group_key_count": rank,
            "target_complete_unrestricted_fiber_size": math.comb(rank, 2),
            "complete_group_readings_enumerated": rank in FULL_PERIODIC_GROUP_RANKS,
            "representative_check_level": "linear_loss_area_signature_skeleton_checked",
            "H_representative_word_sha256": hashlib.sha256(h_member["word"].encode()).hexdigest(),
            "Q_representative_word_sha256": hashlib.sha256(q_member["word"].encode()).hexdigest(),
            "Q_representative_has_extra_zero_rows": True,
            "arbitrary_rank_unrestricted_target_uniqueness": True}


def selected_examples() -> dict:
    rank3 = periodic_r_group(3, True, True)
    rank6 = periodic_r_group(6, False, False)
    require(rank3["predicted_and_constructed_word_count"] == 5 and
            rank3["complete_actual_key_count"] == 3 and
            rank3["target_complete_unrestricted_fiber_size"] == 3 and
            rank6["target_complete_unrestricted_fiber_size"] == 15,
            (rank3, rank6))
    return {"rank_three_complete_R_group_with_words": rank3,
            "rank_six_complete_R_group_summary": rank6,
            "rank_three_is_smallest_nontrivial_periodic_group": True}


def arbitrary_order_theorems() -> list[dict]:
    return [
        {"id": "B01-T034", "name": "run-local shifted signature calculus",
         "statement": "Each positive-loss run has a local primitive word, terminal type and start row. Global R and Z are exactly the disjoint unions of its shifted local even and zero rows; neutral rows outside run segments contribute neither."},
        {"id": "B01-T035", "name": "periodic run bound and nine-tile theorem",
         "statement": "For R={0,3,...,3r-3} and residual mass six, a run with m mandatory even rows has 2(m-1)<=6, hence length<=10 and values<=7. Exhausting the resulting local signatures gives fourteen even-preserving tiles, nine after the start-phase exclusion, and only mass assemblies 3+3, 1+5, or 6 with at most one terminal tau."},
        {"id": "B01-T036", "name": "complete periodic R-group",
         "statement": "For every r>=3, the entire R-group consists of C(r,2) H-pair words sharing Z=B(R), plus one Q word for each h=2,5,...,3r-4 with Z=B(R) union {h,h+3,n-1}. Thus it has C(r,2)+(r-1) words in exactly r keys; every Q key is a singleton."},
        {"id": "B01-T037", "name": "arbitrary-rank unrestricted periodic uniqueness",
         "statement": "The unrestricted actual fiber of the period-three target key is exactly the contact four-skeleton family and has C(r,2) members for every r>=3. The Q words preserve R but their additional zero rows exclude them from this key."},
    ]


def build_analysis() -> dict:
    tile_table = periodic_tile_table()
    decomposition = [run_decomposition_census(n) for n in RUN_DECOMPOSITION_ORDERS]
    full_groups = [actual_periodic_group_audit(rank) for rank in FULL_PERIODIC_GROUP_RANKS]
    formula = [periodic_formula_replay(rank) for rank in FORMULA_REPLAY_RANKS]
    return {
        "metadata": {
            "branch": BRANCH, "round": ROUND, "date": DATE,
            "title": "periodic run tiles and arbitrary-rank unrestricted uniqueness",
            "public_base_commit": PUBLIC_BASE_COMMIT,
            "previous_round_commit": PREVIOUS_ROUND_COMMIT,
            "target_file_read": False, "saved_target_compared": False,
            "solver_used": False, "old_formal_witnesses_modified": False,
            "root_readme_modified": False, "main_registry_modified": False,
            "full_repository_tests_run": False, "cloud_operations_performed": False,
            "next_round_started": False,
            "run_local_signature_calculus_classified": True,
            "periodic_run_tile_classification_proved": True,
            "whole_periodic_R_group_classified": True,
            "arbitrary_rank_unrestricted_periodic_contact_only": True,
            "all_gap_six_cross_order_maximum_classified": False,
            "arbitrary_gap_closed_form_multiplicities_classified": False,
            "original_problem_solved": False,
        },
        "arbitrary_order_theorems": arbitrary_order_theorems(),
        "periodic_tile_classification": tile_table,
        "finite_run_decomposition_census": decomposition,
        "finite_complete_periodic_R_group_audits": full_groups,
        "periodic_formula_replays": formula,
        "selected_examples": selected_examples(),
        "evidence_summary": {
            "run_decomposition_orders": list(RUN_DECOMPOSITION_ORDERS),
            "run_decomposition_path_count": sum(row["actual_path_count"] for row in decomposition),
            "run_local_signature_reconstructions": sum(row["run_local_signature_reconstructions"]
                                                        for row in decomposition),
            "even_or_zero_row_mismatches": sum(row["even_or_zero_row_mismatches"]
                                                for row in decomposition),
            "all_even_preserving_tile_count": len(tile_table["all_even_preserving_tiles"]),
            "start_legal_tile_count": tile_table["start_legal_tile_count"],
            "exact_target_tile_count": tile_table["exact_target_tile_count"],
            "full_periodic_group_ranks": list(FULL_PERIODIC_GROUP_RANKS),
            "full_periodic_group_fitted_candidate_count": sum(
                row["fitted_residual_candidate_count"] for row in full_groups),
            "full_periodic_group_even_rows_preserving_words": sum(
                row["even_rows_preserving_word_count"] for row in full_groups),
            "full_periodic_group_actual_keys": sum(row["complete_actual_key_count"]
                                                    for row in full_groups),
            "unexpected_or_missing_residual_members": sum(
                row["unexpected_or_missing_residual_members"] for row in full_groups),
            "finite_unrestricted_target_sizes": [row["target_complete_unrestricted_fiber_size"]
                                                   for row in full_groups],
            "formula_replay_ranks": list(FORMULA_REPLAY_RANKS),
            "finite_audits_are_not_the_arbitrary_rank_proof": True,
        },
        "scope_boundary": "the arbitrary-rank theorem classifies every actual word with the period-three even-row system and proves unrestricted uniqueness of the target key. It does not classify arbitrary R-systems, does not give the all-gap-six cross-order maximum or arbitrary-gap closed-form multiplicities, and does not construct a natural area partner or solve the original problem",
    }


def write_new(result: dict, path=DEFAULT_WITNESS) -> None:
    path = Path(path)
    require(not path.exists(), (str(path), "refuse to overwrite"))
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_bytes(canonical_bytes(result))


def verify_witness(path=DEFAULT_WITNESS) -> None:
    path = Path(path)
    raw = path.read_bytes()
    result = json.loads(raw)
    require(raw == canonical_bytes(result), (str(path), "noncanonical bytes"))
    require(raw == canonical_bytes(build_analysis()), (str(path), "content mismatch"))


def main(argv=None) -> None:
    parser = argparse.ArgumentParser()
    parser.add_argument("--write", action="store_true")
    parser.add_argument("--verify", action="store_true")
    args = parser.parse_args(argv)
    if args.verify:
        verify_witness()
        print(f"verified {DEFAULT_WITNESS}", file=sys.stderr)
        return
    result = build_analysis()
    if args.write:
        write_new(result)
    sys.stdout.buffer.write(canonical_bytes(result))


if __name__ == "__main__":
    main()
