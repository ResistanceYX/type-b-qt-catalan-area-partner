#!/usr/bin/env python3
"""Standard-library-only independent replay of the Round-113 witness.

No project module is imported, no saved target is read, and no file is written.
The verifier independently enumerates area-three targets, constructs both full
base assignments, checks every eligibility/quota/backlog identity, replays all
stable target censuses, and compares the complete JSON text byte for byte.
"""

from __future__ import annotations

import argparse
import hashlib
import json
import math
from functools import lru_cache
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
DEFAULT_WITNESS = ROOT / "见证" / "行运动" / "面积四全覆盖分配积压.json"
EXPECTED_HASH = "c28fa4e6947c38fae897b057885720c02d2c6c9f5ee1cadcac42a6d5ca34fdc7"
Base = tuple[str, int, int | None, int | None]
Partition = tuple[int, ...]
MAX_LAYER = 60
DIRECT_MAX_ORDER = 12
COVERAGE_CHECK_LAYER = 20


def require(condition: bool, message: object) -> None:
    if not condition:
        raise ValueError(message)


def validate_layer(k: int) -> None:
    require(type(k) is int and k >= 1, k)


def staircase(n: int) -> Partition:
    require(type(n) is int and n >= 1, n)
    return tuple(2 * n - 1 - 2 * row for row in range(n))


def strict(target: Partition) -> None:
    require(all(type(part) is int and part > 0 for part in target), target)
    require(all(target[index] > target[index + 1]
                for index in range(len(target) - 1)), target)


def from_losses(order: int, losses: list[int]) -> Partition:
    require(len(losses) == order and sum(losses) == 3, (order, losses))
    target = tuple(part - loss for part, loss in zip(staircase(order), losses)
                   if part - loss > 0)
    strict(target)
    require(sum(target) == order * order - 3, (order, losses, target))
    return target


def j1_partition(order: int) -> Partition:
    require(type(order) is int and order >= 2, order)
    return from_losses(order, [2, 1] + [0] * (order - 2))


def pair_partition(order: int, i: int, j: int) -> Partition:
    require(type(order) is int and order >= 3 and 2 <= i < j <= order,
            (order, i, j))
    losses = [0] * order
    losses[0] = losses[i - 1] = losses[j - 1] = 1
    return from_losses(order, losses)


def area_three_count(n: int) -> int:
    require(type(n) is int and n >= 1, n)
    return 0 if n == 1 else n - 1 + math.comb(n, 3)


@lru_cache(maxsize=None)
def area_three_records(n: int) -> tuple[dict, ...]:
    """Exhaustive independent three-loss enumeration with strictness filtering."""
    require(type(n) is int and n >= 1, n)
    if n == 1:
        return ()
    full = staircase(n)
    records = []

    def visit(row: int, remaining: int, parts: list[int], losses: list[int]) -> None:
        if row == n:
            if remaining:
                return
            target = tuple(part for part in parts if part)
            if any(target[index] <= target[index + 1]
                   for index in range(len(target) - 1)):
                return
            require(sum(target) == n * n - 3, (n, target))
            records.append({"partition": list(target), "row_losses": losses,
                            "tail_deficit": sum(losses[1:])})
            return
        original = full[row]
        for loss in range(min(3, remaining, original) + 1):
            part = original - loss
            if parts:
                previous = parts[-1]
                if previous == 0:
                    if part != 0:
                        continue
                elif previous <= part:
                    continue
            visit(row + 1, remaining - loss, parts + [part], losses + [loss])

    visit(0, 3, [], [])
    records.sort(key=lambda row: tuple(row["partition"]), reverse=True)
    require(len(records) == area_three_count(n), (n, len(records)))
    require(len(records) == len({tuple(row["partition"]) for row in records}), n)
    return tuple(records)


def j1(order: int) -> Base:
    require(type(order) is int and order >= 2, order)
    return ("j1", order, None, None)


def pair(order: int, i: int, j: int) -> Base:
    require(type(order) is int and order >= 3 and type(i) is int and
            type(j) is int and 2 <= i < j <= order, (order, i, j))
    return ("pair", order, i, j)


def minimum_layer(base: Base) -> int:
    kind, order, _, _ = base
    if kind == "j1":
        require(order >= 2, base)
        return order - 1
    require(kind == "pair" and order >= 3, base)
    return order


def first_deep_order(base: Base) -> int:
    return minimum_layer(base) + 2


def base_record(base: Base) -> dict:
    kind, order, i, j = base
    if kind == "j1":
        require(type(order) is int and order >= 2 and i is None and j is None, base)
    else:
        require(kind == "pair" and type(order) is int and order >= 3 and
                type(i) is int and type(j) is int and 2 <= i < j <= order, base)
    return {"kind": kind, "base_order": order, "pair_i": i, "pair_j": j,
            "minimum_layer": minimum_layer(base),
            "first_deep_order": first_deep_order(base)}


def base_from_record(record: dict) -> Base:
    if record["kind"] == "j1":
        base = j1(record["base_order"])
        require(record["pair_i"] is None and record["pair_j"] is None, record)
    else:
        require(record["kind"] == "pair", record)
        base = pair(record["base_order"], record["pair_i"], record["pair_j"])
    require(record["minimum_layer"] == minimum_layer(base) and
            record["first_deep_order"] == first_deep_order(base), record)
    return base


def recursive_lifts(n: int, base: Base) -> int:
    require(type(n) is int and n >= first_deep_order(base), (n, base))
    lifts = n - 1 - base[1]
    require(lifts >= (0 if base[0] == "j1" else 1), (n, base, lifts))
    return lifts


def recursive_prepend(order: int, base: Partition, lifts: int) -> Partition:
    require(type(order) is int and order >= 2 and type(lifts) is int and lifts >= 0,
            (order, lifts))
    require(sum(base) == order * order - 3, (order, base))
    prefix = tuple(2 * current - 1
                   for current in range(order + lifts, order, -1))
    target = prefix + base
    strict(target)
    require(sum(target) == (order + lifts) ** 2 - 3, (order, lifts, target))
    require(len(prefix) == lifts and
            (not prefix or prefix[-1] == 2 * order + 1), (order, lifts))
    return target


def base_target(n: int, base: Base) -> Partition:
    lifts = recursive_lifts(n, base)
    kind, order, i, j = base
    if kind == "j1":
        partition = j1_partition(order)
        require(i is None and j is None, base)
    else:
        require(i is not None and j is not None, base)
        partition = pair_partition(order, i, j)
    target = (2 * n - 2,) + recursive_prepend(order, partition, lifts)
    strict(target)
    require(sum(target) == n * n - 4, (n, base, target))
    return target


def newborn_bases(k: int) -> list[Base]:
    validate_layer(k)
    rows: list[Base] = [j1(k + 1)]
    if k >= 3:
        rows.extend(pair(k, i, j) for i in range(2, k) for j in range(i + 1, k + 1))
    require(all(minimum_layer(base) == k for base in rows), k)
    require(len(rows) == newborn_count(k), (k, len(rows)))
    return rows


def eligible_bases(k: int) -> list[Base]:
    validate_layer(k)
    rows = [j1(order) for order in range(2, k + 2)]
    rows.extend(pair(order, i, j)
                for order in range(3, k + 1)
                for i in range(2, order) for j in range(i + 1, order + 1))
    require(all(minimum_layer(base) <= k for base in rows), k)
    require(len(rows) == eligible_count(k), (k, len(rows)))
    return rows


def eligible_count(k: int) -> int:
    validate_layer(k)
    return k + math.comb(k, 3)


def newborn_count(k: int) -> int:
    validate_layer(k)
    return 1 + math.comb(k - 1, 2)


def cumulative_quota(k: int) -> int:
    validate_layer(k)
    return math.comb(k, 2)


def backlog_count(k: int) -> int:
    require(type(k) is int and k >= 0, k)
    if k == 0:
        return 0
    value = eligible_count(k) - cumulative_quota(k)
    numerator = k * (k * k - 6 * k + 11)
    require(numerator % 6 == 0 and value == numerator // 6, (k, value))
    require(value >= 1, (k, value))
    return value


def candidate_count(k: int) -> int:
    validate_layer(k)
    value = backlog_count(k - 1) + newborn_count(k)
    require(value == eligible_count(k) - math.comb(k - 1, 2), k)
    require(value - (k - 1) == backlog_count(k), k)
    return value


def oldest_first_assignment(max_layer: int = MAX_LAYER) -> list[list[Base]]:
    validate_layer(max_layer)
    require(max_layer <= 250, max_layer)
    backlog: list[Base] = []
    assignment: list[list[Base]] = []
    for k in range(1, max_layer + 1):
        candidates = backlog + newborn_bases(k)
        require(len(candidates) == candidate_count(k), (k, len(candidates)))
        selected = candidates[:k - 1]
        backlog = candidates[k - 1:]
        require(len(selected) == k - 1 and len(backlog) == backlog_count(k), k)
        require(all(minimum_layer(base) <= k for base in selected), (k, selected))
        assignment.append(selected)
    return assignment


def swapped_assignment(oldest: list[list[Base]]) -> list[list[Base]]:
    require(len(oldest) >= 3, len(oldest))
    swapped = [list(layer) for layer in oldest]
    j2, j3 = j1(2), j1(3)
    require(swapped[1] == [j2] and swapped[2][0] == j3 and
            swapped[2][1] == j1(4), (swapped[1], swapped[2]))
    swapped[1] = [j3]
    swapped[2] = [j2, j1(4)]
    require(len(swapped[1]) == 1 and len(swapped[2]) == 2, swapped[:3])
    require(minimum_layer(j3) == 2 and minimum_layer(j2) <= 3, "swap eligibility")
    for k in range(3, len(oldest)):
        before = {base for layer in oldest[:k + 1] for base in layer}
        after = {base for layer in swapped[:k + 1] for base in layer}
        require(before == after, ("cumulative swap mismatch", k + 1))
    return swapped


def selected_bases(assignment: list[list[Base]], k: int) -> list[Base]:
    validate_layer(k)
    require(k <= len(assignment), (k, len(assignment)))
    return assignment[k - 1]


def layer_exponent(n: int, k: int) -> int:
    require(type(n) is int and n >= 3 and type(k) is int and 1 <= k <= n - 2,
            (n, k))
    return n * n - 2 * n - 2 * (k - 1)


def layer_defect(n: int, k: int) -> int:
    value = (n * n - 4 - layer_exponent(n, k)) // 2
    require(value == n + k - 3, (n, k, value))
    return value


def direct_deep_targets(n: int) -> set[Partition]:
    require(type(n) is int and 3 <= n <= DIRECT_MAX_ORDER, n)
    lower = area_three_records(n - 1)
    rows = [row for row in lower if row["tail_deficit"] in (1, 3)]
    targets = {(2 * n - 2,) + tuple(row["partition"]) for row in rows}
    require(len(targets) == 1 + area_three_count(n - 2), (n, len(targets)))
    return targets


def assignment_certificate(assignment: list[list[Base]], *, name: str,
                           direct_max_order: int = DIRECT_MAX_ORDER) -> dict:
    max_layer = len(assignment)
    require(max_layer >= 3, max_layer)
    selected_flat = [base for layer in assignment for base in layer]
    require(len(selected_flat) == cumulative_quota(max_layer), name)
    require(len(set(selected_flat)) == len(selected_flat), (name, "base collision"))
    layers = []
    for k, bases in enumerate(assignment, 1):
        require(len(bases) == k - 1, (name, k, len(bases)))
        require(all(minimum_layer(base) <= k and first_deep_order(base) <= k + 2
                    for base in bases), (name, k))
        layers.append({"k": k, "quota": k - 1, "candidate_count": candidate_count(k),
                       "newborn_count": newborn_count(k),
                       "selected_bases": [base_record(base) for base in bases],
                       "forced_backlog_after_layer": backlog_count(k)})
    census = []
    for n in range(3, max_layer + 3):
        all_targets: list[Partition] = []
        for k in range(1, n - 1):
            bases = selected_bases(assignment, k)
            require(all(first_deep_order(base) <= n for base in bases), (name, n, k))
            targets = [base_target(n, base) for base in bases]
            require(len(targets) == k - 1, (name, n, k))
            all_targets.extend(targets)
        require(len(all_targets) == math.comb(n - 2, 2), (name, n, len(all_targets)))
        require(len(set(all_targets)) == len(all_targets), (name, n, "target collision"))
        direct = n <= direct_max_order
        if direct:
            deep = direct_deep_targets(n)
            require(set(all_targets) <= deep, (name, n, "outside direct deep class"))
        census.append({"n": n, "stable_layers": n - 2,
                       "selected_target_total": len(all_targets),
                       "all_targets_distinct": True,
                       "direct_deep_membership_checked": direct})
    return {"name": name, "max_layer": max_layer, "layers": layers,
            "stable_census": census,
            "base_descriptors_unique": True,
            "deep_lift_stability": "base fixed; recursive lifts increase with n",
            "full_coverage_proof": "oldest-first eventually selects every finite-rank base"
                                   if name == "oldest_first" else
                                   "same base union as oldest_first; only J_2 and J_3 exchange layers",
            "actual_target_assignment_proved": False}


def coverage_certificate(oldest: list[list[Base]], swapped: list[list[Base]],
                         through_layer: int = COVERAGE_CHECK_LAYER) -> dict:
    validate_layer(through_layer)
    location_rows = []
    for name, assignment in (("oldest_first", oldest), ("swapped_J2_J3", swapped)):
        locations = {base: k for k, layer in enumerate(assignment, 1) for base in layer}
        eligible = eligible_bases(through_layer)
        missing = [base for base in eligible if base not in locations]
        require(not missing, (name, "missing eligible bases", missing[:5]))
        by_minimum = []
        for m in range(1, through_layer + 1):
            cohort = [base for base in eligible_bases(m) if minimum_layer(base) == m]
            latest = max(locations[base] for base in cohort)
            by_minimum.append({"minimum_layer": m, "newborn_count": len(cohort),
                               "all_covered": True, "latest_assigned_layer": latest})
        location_rows.append({"assignment": name,
                              "eligible_bases_checked": len(eligible),
                              "missing_bases": 0,
                              "latest_assigned_layer": max(locations[base] for base in eligible),
                              "by_minimum_layer": by_minimum})
    return {"eligible_through_minimum_layer": through_layer,
            "assignments": location_rows,
            "finite_checks_reinforce_but_do_not_replace_arbitrary_order_proof": True}


def round112_partial_rule_certificate(max_layer: int = MAX_LAYER) -> dict:
    selected: set[Base] = set()
    for k in range(1, max_layer + 1):
        if k >= 2:
            selected.add(j1(k + 1))
        if k >= 3:
            selected.update(pair(k, i, k) for i in range(2, k))
        require(len(selected) == cumulative_quota(k), (k, len(selected)))
    eligible = set(eligible_bases(max_layer))
    omitted = eligible - selected
    require(len(omitted) == backlog_count(max_layer), (max_layer, len(omitted)))
    require(j1(2) not in selected, "J2 must be permanently omitted by the exact rule")
    nonreduced = [base for base in omitted if base[0] == "pair" and base[3] < base[1]]
    require(nonreduced, "nonreduced pairs must be omitted")
    return {"selected_j1": "all J_b with b>=3, at k=b-1",
            "selected_pairs": "exactly the horizontally reduced pairs j=b, at k=b",
            "permanently_omitted": "J_2 and every nonreduced pair 2<=i<j<b",
            "omitted_family_is_infinite": True,
            "full_base_coverage": False,
            "finite_number_of_layer_changes_can_achieve_full_coverage": False,
            "repair_requires_infinitely_many_layer_changes": True,
            "finite_check_through_layer": max_layer,
            "finite_omitted_base_count": len(omitted),
            "first_omitted_bases": [base_record(base) for base in sorted(
                omitted, key=lambda base: (minimum_layer(base), base))[:12]],
            "reason": "every layer quota is already full; infinitely many omitted bases cannot be added by finitely many replacements"}


def nonuniqueness_certificate(oldest: list[list[Base]],
                              swapped: list[list[Base]]) -> dict:
    require(oldest[1] == [j1(2)] and swapped[1] == [j1(3)], "layer-two swap")
    require(oldest[2] == [j1(3), j1(4)] and
            swapped[2] == [j1(2), j1(4)], "layer-three swap")
    rows = []
    for name, assignment in (("oldest_first", oldest), ("swapped_J2_J3", swapped)):
        base = selected_bases(assignment, 2)[0]
        target = base_target(4, base)
        rows.append({"assignment": name, "n": 4, "k": 2,
                     "base": base_record(base), "target": list(target),
                     "conditional_second_exponent": layer_exponent(4, 2),
                     "conditional_size_defect": layer_defect(4, 2)})
    require(rows[0]["target"] == [6, 5, 1] and
            rows[1]["target"] == [6, 3, 2, 1], rows)
    require(rows[0]["conditional_second_exponent"] ==
            rows[1]["conditional_second_exponent"] == 6, rows)
    deep = direct_deep_targets(4)
    require(len(deep) == 2 and {tuple(row["target"]) for row in rows} == deep,
            (deep, rows))
    return {"first_different_order": 4, "first_different_layer": 2,
            "order_4_layer_2_alternatives": rows,
            "order_4_deep_class_has_exactly_two_targets": True,
            "swap_layers": {"J_2": [2, 3], "J_3": [3, 2]},
            "all_other_base_layers_identical": True,
            "cumulative_selected_base_sets_identical_from_layer_3": True,
            "full_assignment_is_not_unique": True,
            "round112_choice_at_order_4": "swapped_J2_J3",
            "actual_target_choice_between_alternatives_proved": False}


def build_analysis() -> dict:
    oldest = oldest_first_assignment()
    swapped = swapped_assignment(oldest)
    oldest_cert = assignment_certificate(oldest, name="oldest_first")
    swapped_cert = assignment_certificate(swapped, name="swapped_J2_J3")
    coverage = coverage_certificate(oldest, swapped)
    partial = round112_partial_rule_certificate()
    nonunique = nonuniqueness_certificate(oldest, swapped)
    require(oldest_cert["stable_census"] == swapped_cert["stable_census"],
            "assignment census fields must agree")
    return {
        "metadata": {
            "witness_kind": "area-four-full-assignment-backlog-round113-v1",
            "round": 113, "date": "2026-12-03",
            "construction_reads_target_coefficients": False,
            "target_file_read": False, "saved_target_compared": False,
            "solver_used": False,
            "full_assignment_criterion_proved": True,
            "forced_backlog_formula_proved": True,
            "oldest_first_full_assignment_constructed": True,
            "second_full_assignment_constructed_by_J2_J3_swap": True,
            "full_assignment_nonunique": True,
            "round112_partial_rule_has_full_base_coverage": False,
            "round112_partial_rule_admits_finite_full_coverage_patch": False,
            "actual_target_assignment_identified": False,
            "actual_individual_target_exponents_proved": False,
            "stable_three_fan_rule_proved": False,
            "Z_n_equals_one_proved": False,
            "natural_area_partner_constructed": False,
            "original_problem_solved": False,
        },
        "generation": {"assignment_layers": [1, MAX_LAYER],
                       "stable_census_orders": [3, MAX_LAYER + 2],
                       "direct_target_orders": [3, DIRECT_MAX_ORDER],
                       "coverage_eligible_layers": [1, COVERAGE_CHECK_LAYER]},
        "definitions": {
            "base_universe": "J_b (b>=2) and P_(b;i,j) (b>=3, 2<=i<j<=b)",
            "earliest_layer": "m(J_b)=b-1; m(P_(b;i,j))=b",
            "first_deep_order": "n=m(base)+2",
            "full_assignment_criterion": "kappa(base)>=m(base) and |kappa^(-1)(k)|=k-1 for every k",
            "eligible_count": "E_k=k+C(k,3)",
            "newborn_count": "N_k=1+C(k-1,2)",
            "backlog": "R_k=E_k-C(k,2)=k(k^2-6k+11)/6",
            "candidate_count": "A_k=R_(k-1)+N_k=E_k-C(k-1,2)",
            "oldest_first": "at layer k choose the k-1 oldest eligible unassigned bases",
            "swap": "oldest-first with kappa(J_2),kappa(J_3) changed from (2,3) to (3,2)",
            "conditional_exponent": "n^2-2n-2(k-1)",
            "conditional_defect": "n+k-3",
        },
        "arbitrary_order_theorems": {
            "eligibility_and_quota_criterion_is_necessary_and_sufficient": True,
            "forced_backlog_after_layers_1_through_k": "k+C(k,3)-C(k,2)",
            "backlog_is_strictly_positive_for_every_k>=1": True,
            "oldest_first_assignment_covers_every_base_eventually": True,
            "J2_J3_swap_preserves_eligibility_quotas_coverage_and_deep_lift_stability": True,
            "at_least_two_full_assignments_exist": True,
            "round112_partial_rule_omits_infinitely_many_base_orbits": True,
            "round112_partial_rule_requires_infinitely_many_changes_for_full_coverage": True,
            "actual_target_rule_determined_by_these_conditions": False,
        },
        "backlog_layers": [{"k": k, "eligible_count": eligible_count(k),
                            "newborn_count": newborn_count(k),
                            "candidate_count": candidate_count(k),
                            "cumulative_quota": cumulative_quota(k),
                            "forced_backlog": backlog_count(k)}
                           for k in range(1, MAX_LAYER + 1)],
        "oldest_first_assignment": oldest_cert,
        "swapped_assignment": {key: value for key, value in swapped_cert.items()
                               if key != "stable_census"},
        "stable_census_shared_by_both_assignments": oldest_cert["stable_census"],
        "coverage_certificate": coverage,
        "nonuniqueness": nonunique,
        "round112_partial_rule": partial,
        "summary": {
            "assignment_layers_certified": MAX_LAYER,
            "direct_target_orders": DIRECT_MAX_ORDER - 2,
            "full_assignments_explicitly_constructed": 2,
            "forced_backlog_at_layer_60": backlog_count(MAX_LAYER),
            "eligible_bases_fully_covered_through_layer_20": eligible_count(COVERAGE_CHECK_LAYER),
            "order_4_full_assignment_alternatives": 2,
            "round112_partial_rule_full_coverage": False,
            "round112_finite_full_coverage_patch_exists": False,
            "actual_target_assignment_identified": False,
            "natural_area_partner_constructed": False,
            "original_problem_solved": False,
        },
    }


def verify(path: Path) -> dict:
    raw_text = path.read_text(encoding="utf-8")
    require(hashlib.sha256(raw_text.encode("utf-8")).hexdigest() == EXPECTED_HASH,
            "witness hash mismatch")
    raw = json.loads(raw_text)
    rebuilt = build_analysis()
    require(raw == rebuilt, "full witness differs from independent reconstruction")
    rebuilt_text = json.dumps(rebuilt, ensure_ascii=False, separators=(",", ":")) + "\n"
    require(rebuilt_text == raw_text, "independent reconstruction is not byte-identical")
    return {"status": "ok", "path": str(path), "bytes": len(raw_text.encode("utf-8")),
            "sha256": EXPECTED_HASH, "full_witness_reconstructed": True,
            "byte_identical_reconstruction": True,
            "project_module_imported": False, "target_file_read": False,
            "solver_used": False, **rebuilt["summary"]}


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--witness", default=str(DEFAULT_WITNESS))
    args = parser.parse_args()
    print(json.dumps(verify(Path(args.witness)), ensure_ascii=False, indent=2))


if __name__ == "__main__":
    main()
