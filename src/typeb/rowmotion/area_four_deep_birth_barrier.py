#!/usr/bin/env python3
"""Round 112: deep base coordinates, birth barriers, and an explicit fan rule.

Every deep area-four target is uniquely a cross-area prepend applied to a
nonrecursive area-three base followed by full-first-row recursive lifts.  If a
layer assignment is invariant under the induced deep lift and realizes the
conditional k-1 deep fan, a j=1 base born at order b must have b<=k+1 and a
j=2 pair base born at order b must have b<=k.  Consequently no such assignment
can also be invariant under horizontal lifts preserving a pair (i,j): the same
pair occurs at every birth order b>=j, contradicting b<=k.

A separate explicit conditional rule saturates both birth barriers.  It uses
j=1 bases with b=k+1 and last-row pair bases (i,k) at b=k.  Hence layers one,
two, and k>=3 have respectively 0, 1, and 1+(k-2)=k-1 targets.  The rule is
stable under the deep lift and supplies explicit target-level predictions, but
it is not proved to be the actual target statistic and is not horizontally
stable.  The main build reads no saved targets and uses no solver.
"""

from __future__ import annotations

import argparse
import hashlib
import json
import math
from pathlib import Path

from typeb.rowmotion import area_four_structural_fan as asf
from typeb.rowmotion import area_three_deficit_capacity as adc
from typeb.rowmotion import high_area_alternating as haa

Partition = tuple[int, ...]
ROOT = Path(__file__).resolve().parents[3]
DEFAULT_WITNESS = ROOT / "见证" / "行运动" / "面积四深层出生障碍.json"


class VerificationError(ValueError):
    """A base-coordinate, birth-barrier, lift, prediction, or witness check failed."""


def require(condition: bool, message: object) -> None:
    if not condition:
        raise VerificationError(message)


def validate_order(n: int) -> None:
    require(type(n) is int and n >= 1, n)


def minimum_exponent(n: int) -> int:
    validate_order(n)
    return n * n - 2 * n


def layer_exponent(n: int, k: int) -> int:
    validate_order(n)
    require(type(k) is int and 1 <= k <= n - 2, (n, k))
    return minimum_exponent(n) - 2 * (k - 1)


def layer_defect(n: int, k: int) -> int:
    value = (n * n - 4 - layer_exponent(n, k)) // 2
    require(value == n + k - 3, (n, k, value))
    return value


def j1_base(order: int) -> Partition:
    """The unique area-three j=1 base, with row losses (2,1,0,...,0)."""
    validate_order(order)
    require(order >= 2, order)
    losses = [2, 1] + [0] * (order - 2)
    target = tuple(part - loss for part, loss in zip(adc.staircase(order), losses)
                   if part - loss > 0)
    haa.validate_partition(target, strict=True)
    require(sum(target) == order * order - 3, (order, target))
    return target


def pair_base(order: int, i: int, j: int) -> Partition:
    validate_order(order)
    require(order >= 3 and type(i) is int and type(j) is int and
            2 <= i < j <= order, (order, i, j))
    return asf.area_three_pair_target(order, i, j)


def recursive_prepend(base_order: int, base: Partition, lifts: int) -> Partition:
    """Prepend full first rows for orders base_order+1 through base_order+lifts."""
    validate_order(base_order)
    require(base_order >= 2 and type(lifts) is int and lifts >= 0,
            (base_order, lifts))
    require(sum(base) == base_order * base_order - 3, (base_order, base))
    prefix = tuple(2 * order - 1
                   for order in range(base_order + lifts, base_order, -1))
    target = prefix + base
    haa.validate_partition(target, strict=True)
    order = base_order + lifts
    require(sum(target) == order * order - 3, (base_order, lifts, target))
    require(len(prefix) == lifts and
            (not prefix or prefix[-1] == 2 * base_order + 1), (base_order, lifts))
    return target


def deep_from_base(n: int, kind: str, birth_order: int, lifts: int,
                   i: int | None = None) -> Partition:
    """C_n R_b^r(eta), the unique base representation of a deep target."""
    validate_order(n)
    require(n >= 3 and kind in ("j1", "pair"), (n, kind))
    require(type(birth_order) is int and type(lifts) is int and lifts >= 0,
            (birth_order, lifts))
    require(birth_order + lifts == n - 1, (n, birth_order, lifts))
    if kind == "j1":
        require(i is None and birth_order >= 2, (birth_order, i))
        base = j1_base(birth_order)
    else:
        require(type(i) is int and birth_order >= 3 and 2 <= i < birth_order,
                (birth_order, i))
        require(lifts >= 1, (n, birth_order, lifts, "pair must be recursive"))
        base = pair_base(birth_order, i, birth_order)
    tail = recursive_prepend(birth_order, base, lifts)
    target = (2 * n - 2,) + tail
    haa.validate_partition(target, strict=True)
    require(sum(target) == n * n - 4, (n, kind, birth_order, lifts, i, target))
    return target


def deep_lift(n: int, target: Partition) -> Partition:
    """L_n((2n-2)+nu)=(2n,2n-1)+nu, increasing only the recursive lift count."""
    validate_order(n)
    require(n >= 3 and type(target) is tuple and target and target[0] == 2 * n - 2,
            (n, target))
    haa.validate_partition(target, strict=True)
    require(sum(target) == n * n - 4, (n, target))
    lifted = (2 * n, 2 * n - 1) + target[1:]
    haa.validate_partition(lifted, strict=True)
    require(sum(lifted) == (n + 1) * (n + 1) - 4, (n, lifted))
    return lifted


def horizontal_pair_lift(order: int, i: int, j: int) -> Partition:
    """Keep pair rows (i,j) and increase the nonrecursive base order by one."""
    require(2 <= i < j <= order, (order, i, j))
    return pair_base(order + 1, i, j)


def selected_deep_target(n: int, k: int, kind: str,
                         i: int | None = None) -> Partition:
    """The latest-birth/last-row conditional target in stable layer k."""
    validate_order(n)
    require(type(k) is int and 1 <= k <= n - 2, (n, k))
    if kind == "j1":
        require(k >= 2 and i is None, (n, k, i))
        return deep_from_base(n, "j1", k + 1, n - k - 2)
    require(kind == "pair" and k >= 3 and type(i) is int and 2 <= i < k,
            (n, k, kind, i))
    return deep_from_base(n, "pair", k, n - k - 1, i)


def selected_descriptors(n: int, k: int) -> list[dict]:
    validate_order(n)
    require(type(k) is int and 1 <= k <= n - 2, (n, k))
    rows = []
    if k >= 2:
        rows.append({"kind": "j1", "birth_order": k + 1, "recursive_lifts": n - k - 2,
                     "pair_i": None, "pair_j": None})
    if k >= 3:
        rows.extend({"kind": "pair", "birth_order": k, "recursive_lifts": n - k - 1,
                     "pair_i": i, "pair_j": k} for i in range(2, k))
    require(len(rows) == k - 1, (n, k, len(rows)))
    return rows


def explicit_target_record(n: int, k: int, descriptor: dict) -> dict:
    target = selected_deep_target(n, k, descriptor["kind"], descriptor["pair_i"])
    return {**descriptor, "k": k, "target": list(target),
            "conditional_second_exponent": layer_exponent(n, k),
            "conditional_size_defect": layer_defect(n, k)}


def selected_layer_records(n: int, k: int) -> list[dict]:
    return [explicit_target_record(n, k, row) for row in selected_descriptors(n, k)]


def decode_deep_record(n: int, lower_record: dict) -> dict:
    """Decode a directly enumerated lower j=1/j=3 tail into (eta,b,r)."""
    validate_order(n)
    require(n >= 3 and lower_record["tail_deficit"] in (1, 3), (n, lower_record))
    losses = lower_record["row_losses"]
    require(len(losses) == n - 1, (n, losses))
    lifts = 0
    while lifts < len(losses) and losses[lifts] == 0:
        lifts += 1
    require(lifts < len(losses), (n, losses, "missing nonrecursive base"))
    base_losses = losses[lifts:]
    birth = n - 1 - lifts
    require(len(base_losses) == birth and sum(base_losses) == 3,
            (n, birth, base_losses))
    if base_losses[0] == 2:
        require(base_losses == [2, 1] + [0] * (birth - 2), (n, base_losses))
        descriptor = {"kind": "j1", "birth_order": birth, "recursive_lifts": lifts,
                      "pair_i": None, "pair_j": None}
        base = j1_base(birth)
    else:
        require(base_losses[0] == 1 and lifts >= 1, (n, lifts, base_losses))
        rows = [index + 1 for index in range(1, birth) if base_losses[index]]
        require(len(rows) == 2 and all(base_losses[index - 1] == 1 for index in rows),
                (n, base_losses))
        i, j = rows
        descriptor = {"kind": "pair", "birth_order": birth, "recursive_lifts": lifts,
                      "pair_i": i, "pair_j": j}
        base = pair_base(birth, i, j)
    tail = recursive_prepend(birth, base, lifts)
    require(tuple(lower_record["partition"]) == tail, (n, descriptor, lower_record))
    target = (2 * n - 2,) + tail
    if descriptor["kind"] == "j1":
        rebuilt = deep_from_base(n, "j1", birth, lifts)
    elif descriptor["pair_j"] == birth:
        rebuilt = deep_from_base(n, "pair", birth, lifts, descriptor["pair_i"])
    else:
        rebuilt = (2 * n - 2,) + tail
    require(rebuilt == target, (n, descriptor, target, rebuilt))
    return {**descriptor, "target": list(target),
            "horizontally_reduced_pair": descriptor["kind"] == "pair" and
                                         descriptor["pair_j"] == birth}


def birth_barrier_certificate(max_birth: int = 40) -> dict:
    require(type(max_birth) is int and 3 <= max_birth <= 200, max_birth)
    orbit = []
    for birth in range(3, max_birth + 1):
        # The horizontally linked pair (2,3) exists at every such birth order.
        target = pair_base(birth, 2, 3)
        if birth > 3:
            require(target == horizontal_pair_lift(birth - 1, 2, 3), birth)
        orbit.append({"birth_order": birth, "pair": [2, 3],
                      "pair_birth_barrier_for_layer_k": "b<=k",
                      "impossible_at_this_birth_if_k_less_than": birth,
                      "base_target": list(target)})
    return {
        "j1_first_deep_appearance": "n=b+1",
        "pair_first_deep_appearance": "n=b+2",
        "j1_barrier": "b<=k+1",
        "pair_barrier": "b<=k",
        "proof": "before a later first appearance, layer k already has k-1 old targets; deep-lift persistence and the new base force at least k",
        "horizontal_pair_orbit_2_3": orbit,
        "double_stability_obstruction": "horizontal invariance gives one k for every b>=3, while the pair barrier requires every b<=k",
        "doubly_stable_assignment_satisfying_deep_fan_exists": False,
        "obstruction_does_not_exclude_lift_only_or_nonstable_rules": True,
    }


def deep_certificate(n: int, *, direct: bool = False) -> dict:
    validate_order(n)
    require(n >= 3, n)
    layers = []
    selected_targets = set()
    for k in range(1, n - 1):
        descriptors = selected_descriptors(n, k)
        targets = [selected_deep_target(n, k, row["kind"], row["pair_i"])
                   for row in descriptors]
        require(len(targets) == len(set(targets)) == k - 1, (n, k))
        selected_targets.update(targets)
        for target in targets:
            require(sum(target) == n * n - 4, (n, k, target))
            require((sum(target) - layer_exponent(n, k)) // 2 == layer_defect(n, k),
                    (n, k, target))
            if n >= 3:
                lifted = deep_lift(n, target)
                require(sum(lifted) == (n + 1) ** 2 - 4, (n, k, lifted))
        layers.append({
            "k": k, "conditional_exponent": layer_exponent(n, k),
            "conditional_size_defect": layer_defect(n, k),
            "j1_latest_birth_count": 1 if k >= 2 else 0,
            "last_row_pair_count": max(0, k - 2),
            "selected_deep_count": len(targets),
            "required_deep_count": k - 1,
            "j1_birth_order": k + 1 if k >= 2 else None,
            "pair_birth_order": k if k >= 3 else None,
            "pair_rows": [[i, k] for i in range(2, k)],
            "birth_barriers_saturated": True,
        })
    capacity = 1 + adc.target_count(n - 2)
    selected_total = math.comb(n - 2, 2)
    require(len(selected_targets) == selected_total, (n, len(selected_targets), selected_total))
    require(sum(row["selected_deep_count"] for row in layers) == selected_total, n)
    result = {
        "n": n, "deep_class_total_capacity": capacity,
        "conditionally_selected_stable_total": selected_total,
        "unselected_deep_capacity": capacity - selected_total,
        "stable_range": "1<=k<=n-2",
        "layers": layers,
        "base_decomposition": "C_n R_b^r(eta), eta nonrecursive area-three; r>=0 for j1 and r>=1 for pairs",
        "selected_rule": "j1: b=k+1; pairs: b=k and rows (i,k), 2<=i<k",
        "selected_rule_is_deep_lift_stable": True,
        "selected_rule_is_horizontal_pair_stable": False,
        "actual_target_assignment_proved": False,
        "direct_target_enumeration_checked": direct,
    }
    if direct:
        lower = adc.area_three_target_records(n - 1)
        deep_records = [row for row in lower if row["tail_deficit"] in (1, 3)]
        decoded = [decode_deep_record(n, row) for row in deep_records]
        require(len(decoded) == capacity, (n, len(decoded), capacity))
        require(len({tuple(row["target"]) for row in decoded}) == capacity,
                (n, "decoded target collision"))
        direct_targets = {tuple(row["target"]) for row in decoded}
        require(selected_targets <= direct_targets, (n, "selected target outside deep class"))
        for row in decoded:
            if row["kind"] == "j1":
                require(row["recursive_lifts"] >= 0, (n, row))
            else:
                require(row["recursive_lifts"] >= 1 and
                        2 <= row["pair_i"] < row["pair_j"] <= row["birth_order"],
                        (n, row))
        # Independently replay the selected descriptors through the decoder.
        decoded_selected = set()
        for row in decoded:
            k = None
            if row["kind"] == "j1" and row["birth_order"] >= 3:
                candidate = row["birth_order"] - 1
                if 1 <= candidate <= n - 2 and row["recursive_lifts"] == n - candidate - 2:
                    k = candidate
            elif (row["kind"] == "pair" and row["pair_j"] == row["birth_order"] and
                  row["birth_order"] >= 3):
                candidate = row["birth_order"]
                if 1 <= candidate <= n - 2 and row["recursive_lifts"] == n - candidate - 1:
                    k = candidate
            if k is not None:
                target = selected_deep_target(n, k, row["kind"], row["pair_i"])
                require(tuple(row["target"]) == target, (n, k, row))
                decoded_selected.add(target)
        require(decoded_selected == selected_targets, (n, "selected decoder mismatch"))
        result.update({
            "direct_deep_census": len(decoded),
            "direct_j1_base_census": sum(row["kind"] == "j1" for row in decoded),
            "direct_pair_base_census": sum(row["kind"] == "pair" for row in decoded),
            "direct_horizontally_reduced_pair_census":
                sum(row["horizontally_reduced_pair"] for row in decoded),
            "direct_selected_census": len(decoded_selected),
            "direct_base_decode_and_selected_membership_checked": True,
        })
    return result


def lift_certificate(n: int, *, direct: bool = False) -> dict:
    validate_order(n)
    require(n >= 3, n)
    checked = 0
    for k in range(1, n - 1):
        for descriptor in selected_descriptors(n, k):
            target = selected_deep_target(n, k, descriptor["kind"], descriptor["pair_i"])
            lifted = deep_lift(n, target)
            expected = selected_deep_target(n + 1, k, descriptor["kind"], descriptor["pair_i"])
            require(lifted == expected, (n, k, descriptor, lifted, expected))
            if descriptor["kind"] == "j1":
                require(descriptor["birth_order"] == k + 1 and
                        descriptor["recursive_lifts"] + 1 == n + 1 - k - 2,
                        (n, k, descriptor))
            else:
                require(descriptor["birth_order"] == k and
                        descriptor["recursive_lifts"] + 1 == n + 1 - k - 1,
                        (n, k, descriptor))
            checked += 1
    require(checked == math.comb(n - 2, 2), (n, checked))
    result = {"n": n, "lifted_selected_targets": checked,
              "layer_and_base_birth_preserved": True,
              "recursive_lifts_increment_by_one": True,
              "direct_target_enumeration_checked": direct}
    if direct:
        current = deep_certificate(n, direct=True)
        following = deep_certificate(n + 1, direct=True)
        require(current["direct_selected_census"] == checked, n)
        require(following["direct_selected_census"] ==
                math.comb(n - 1, 2), n)
        result["direct_lift_membership_checked"] = True
    return result


def full_conditional_layer(n: int, k: int) -> dict:
    deep = selected_layer_records(n, k)
    diagonal = {"kind": "j2_diagonal", "target": list(asf.j2_target(n, k + 2)),
                "conditional_second_exponent": asf.j2_exponent(n, k + 2),
                "conditional_size_defect": asf.j2_defect(n, k + 2)}
    pairs = [{"kind": "shallow_pair_sum", "rows": [i, j],
              "target": list(asf.cross_pair_target(n, i, j)),
              "conditional_second_exponent": asf.pair_exponent(n, i, j),
              "conditional_size_defect": asf.pair_defect(n, i, j)}
             for i, j in asf.stable_pairs(n) if i + j == k]
    total = 1 + len(deep) + len(pairs)
    require(total == asf.fan_value(k), (n, k, total, asf.fan_value(k)))
    targets = [tuple(diagonal["target"])] + [tuple(row["target"]) for row in deep] + \
              [tuple(row["target"]) for row in pairs]
    require(len(targets) == len(set(targets)), (n, k, "cross-component target collision"))
    return {"n": n, "k": k, "conditional_exponent": layer_exponent(n, k),
            "deep_targets": deep, "j2_diagonal_target": diagonal,
            "shallow_pair_targets": pairs, "conditional_coefficient": total,
            "all_component_targets_distinct": True,
            "actual_target_exponents_proved": False}


def prediction_certificate() -> dict:
    order10 = [row for k in range(1, 9) for row in selected_layer_records(10, k)]
    require(len(order10) == math.comb(8, 2) == 28, len(order10))
    ninth = full_conditional_layer(11, 9)
    require(len(ninth["deep_targets"]) == 8 and ninth["conditional_coefficient"] == 12,
            ninth)
    require([row["pair_i"] for row in ninth["deep_targets"] if row["kind"] == "pair"] ==
            list(range(2, 9)), ninth)
    return {
        "order_10_deep_targets_by_layer": order10,
        "order_10_conditionally_selected_deep_total": len(order10),
        "order_11_new_ninth_layer": ninth,
        "order_11_new_deep_target_count": 8,
        "order_11_new_full_conditional_coefficient_at_83": 12,
        "order_11_new_residual_prediction": "C9,6+10; numeric value requires separate audit",
        "predictions_use_saved_target_coefficients": False,
        "predictions_are_actual_target_theorems": False,
        "horizontal_lifts_of_selected_pair_bases_are_not_assigned_the_same_layer": True,
    }


def build_analysis() -> dict:
    certificates = [deep_certificate(n, direct=n <= 12) for n in range(3, 101)]
    lifts = [lift_certificate(n, direct=n <= 11) for n in range(3, 100)]
    barriers = birth_barrier_certificate()
    require(all(row["selected_deep_count"] == row["required_deep_count"]
                for cert in certificates for row in cert["layers"]),
            "explicit deep fan census")
    require(sum(row["lifted_selected_targets"] for row in lifts) ==
            sum(math.comb(n - 2, 2) for n in range(3, 100)), "lift census")
    return {
        "metadata": {
            "witness_kind": "area-four-deep-birth-barrier-round112-v1",
            "round": 112, "date": "2026-12-03",
            "construction_reads_target_coefficients": False,
            "target_file_read": False, "saved_target_compared": False,
            "solver_used": False,
            "unique_base_decomposition_proved": True,
            "birth_barriers_proved_conditionally_on_lift_stable_deep_fan": True,
            "double_stability_obstruction_proved": True,
            "explicit_conditional_deep_rule_constructed": True,
            "explicit_rule_saturates_birth_barriers": True,
            "structural_rule_proved_for_actual_targets": False,
            "actual_individual_target_exponents_proved": False,
            "horizontal_pair_stability_retained_by_explicit_rule": False,
            "stable_three_fan_rule_proved": False,
            "Z_n_equals_one_proved": False,
            "natural_area_partner_constructed": False,
            "original_problem_solved": False,
        },
        "generation": {"deep_orders": [3, 100], "direct_target_orders": [3, 12],
                       "deep_lift_orders": [3, 99], "horizontal_orbit_birth_orders": [3, 40]},
        "definitions": {
            "C_n": "cross-area prepend of 2n-2",
            "R_b": "prepend the full first row 2b+1 to an order-b area-three target",
            "base_coordinate": "tau=C_n R_b^r(eta), b+r=n-1",
            "deep_lift": "L_n((2n-2)+nu)=(2n,2n-1)+nu",
            "horizontal_pair_lift": "eta_(b;i,j) -> eta_(b+1;i,j), preserving pair rows",
            "conditional_deep_fan": "D_(n,k)=k-1 for 1<=k<=n-2",
            "selected_j1": "b=k+1, r=n-k-2, k>=2",
            "selected_pair": "b=j=k, r=n-k-1, rows (i,k), 2<=i<k, k>=3",
        },
        "arbitrary_order_theorems": {
            "unique_nonrecursive_base_after_stripping_full_first_rows": True,
            "j1_birth_barrier": "b<=k+1",
            "pair_birth_barrier": "b<=k",
            "no_deep_lift_and_horizontal_pair_lift_invariant_assignment_realizes_the_fan": True,
            "explicit_latest_birth_last_row_rule_has_k_minus_1_targets": True,
            "explicit_rule_is_deep_lift_stable": True,
            "explicit_rule_conditional_exponent": "m_n-2(k-1)",
            "explicit_rule_conditional_defect": "n+k-3",
            "actual_target_statistic_follows": False,
        },
        "birth_barriers": barriers,
        "deep_orders": certificates,
        "deep_lift_orders": lifts,
        "predictions": prediction_certificate(),
        "summary": {
            "deep_orders": len(certificates), "direct_target_orders": 10,
            "deep_lift_orders": len(lifts),
            "conditional_birth_barriers": 2,
            "doubly_stable_assignment_exists": False,
            "explicit_conditional_rule_deep_lift_stable": True,
            "order_10_explicit_deep_targets": 28,
            "order_11_explicit_deep_targets_at_83": 8,
            "order_11_full_conditional_prediction_at_83": 12,
            "actual_individual_target_exponents_proved": False,
            "natural_area_partner_constructed": False,
            "original_problem_solved": False,
        },
    }


def saved_target_audit(target_path: str | Path = "data/polynomials.json") -> dict:
    """Explicit aggregate-only audit; never called by the main construction."""
    path = Path(target_path)
    require(path.is_file(), f"saved target audit requires an explicit target file: {path}")
    aggregate = asf.saved_target_audit(path)
    return {
        "aggregate_round111_audit": aggregate,
        "target_file_read": True,
        "deep_coordinate_rule_confirmed": False,
        "individual_deep_target_predictions_confirmed": False,
        "double_stability_obstruction_depends_on_saved_targets": False,
        "finite_aggregate_audit_is_not_an_actual_target_theorem": True,
    }


def verify_witness(path: str | Path = DEFAULT_WITNESS) -> dict:
    raw = json.loads(Path(path).read_text(encoding="utf-8"))
    rebuilt = build_analysis()
    require(raw == rebuilt, "saved witness differs from deterministic reconstruction")
    return rebuilt["summary"]


def main() -> None:
    if not __debug__:
        raise VerificationError("optimized mode is refused; explicit checks must remain active")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--output")
    parser.add_argument("--verify", nargs="?", const=str(DEFAULT_WITNESS))
    parser.add_argument("--target-audit", action="store_true")
    parser.add_argument("--target-path", default="data/polynomials.json")
    parser.add_argument("--force", action="store_true")
    args = parser.parse_args()
    if args.verify is not None:
        print(json.dumps(verify_witness(args.verify), ensure_ascii=False, indent=2))
        return
    if args.target_audit:
        print(json.dumps(saved_target_audit(args.target_path), ensure_ascii=False, indent=2))
        return
    output = Path(args.output) if args.output else DEFAULT_WITNESS
    if output.exists() and not args.force:
        raise VerificationError(f"refusing to overwrite existing output: {output}")
    result = build_analysis()
    text = json.dumps(result, ensure_ascii=False, separators=(",", ":")) + "\n"
    output.parent.mkdir(parents=True, exist_ok=True)
    output.write_text(text, encoding="utf-8")
    print(json.dumps({"written": str(output), "bytes": len(text.encode("utf-8")),
                      "sha256": hashlib.sha256(text.encode("utf-8")).hexdigest(),
                      "summary": result["summary"]}, ensure_ascii=False, indent=2))


if __name__ == "__main__":
    main()
