#!/usr/bin/env python3
"""Round 111: a target-level refinement of the conditional area-four fan.

The round-110 fan is V_k=k+p2(k-5).  We refine it into three disjoint
mechanisms: one j=2 diagonal target at every stable layer, a cross-area pair-sum
fan of size p2(k-5), and a deep remainder of size k-1 coming from lower area-three
j=1 or recursive j=3 targets.  The pair-sum count is proved by 2a+b=k-5.
Consequently a shallow pair-only explanation cannot produce the fan: the deep
remainder is unavoidable.  Under the full structural rule the unique minimum is
the adjacent j=2 anchor, with an explicit exponent for every j=2 target.

This is a conditional structural refinement, not an actual target theorem.  The
main build reads no saved targets and uses no solver.  Only --target-audit reads
orders 3 through 9, and it can compare aggregate coefficients but cannot identify
individual target assignments.
"""

from __future__ import annotations

import argparse
import hashlib
import json
import math
from collections import Counter
from functools import lru_cache
from pathlib import Path

from typeb.core import research
from typeb.rowmotion import area_four_residual_origin as aro
from typeb.rowmotion import area_four_recursive_lift as afl
from typeb.rowmotion import area_three_deficit_capacity as adc
from typeb.rowmotion import high_area_alternating as haa

Partition = tuple[int, ...]
ROOT = Path(__file__).resolve().parents[3]
DEFAULT_WITNESS = ROOT / "见证" / "行运动" / "面积四结构三层扇.json"


class VerificationError(ValueError):
    """A structural-fan, target-coordinate, audit, or witness check failed."""


def require(condition: bool, message: object) -> None:
    if not condition:
        raise VerificationError(message)


def validate_order(n: int) -> None:
    require(type(n) is int and n >= 1, n)


@lru_cache(maxsize=None)
def p2(size: int) -> int:
    require(type(size) is int, size)
    return 0 if size < 0 else size // 2 + 1


def minimum_exponent(n: int) -> int:
    validate_order(n)
    return n * n - 2 * n


def fan_value(k: int) -> int:
    require(type(k) is int and k >= 1, k)
    value = k + p2(k - 5)
    require(value == aro.fan_value(k), (k, value, aro.fan_value(k)))
    return value


def pair_fan_value(k: int) -> int:
    require(type(k) is int and k >= 1, k)
    return p2(k - 5)


def deep_remainder_value(k: int) -> int:
    require(type(k) is int and k >= 1, k)
    return k - 1


def shallow_fan_value(k: int) -> int:
    """The diagonal plus pair-sum model before the deep remainder is supplied."""
    require(type(k) is int and k >= 1, k)
    return 1 + pair_fan_value(k)


def j2_target(n: int, row: int) -> Partition:
    """delta_n-2e_1-e_2-e_r, with the third unit loss at row r."""
    validate_order(n)
    require(n >= 3 and type(row) is int and 3 <= row <= n, (n, row))
    losses = [0] * n
    losses[0] = 2
    losses[1] = 1
    losses[row - 1] += 1
    target = tuple(part - loss for part, loss in zip(afl.staircase(n), losses)
                   if part - loss > 0)
    haa.validate_partition(target, strict=True)
    require(sum(target) == n * n - 4 and sum(losses[1:]) == 2, (n, row, target))
    return target


def j2_layer(row: int) -> int:
    require(type(row) is int and row >= 3, row)
    return row - 2


def j2_exponent(n: int, row: int) -> int:
    target = j2_target(n, row)
    value = minimum_exponent(n) - 2 * (j2_layer(row) - 1)
    require(value == n * n - 2 * n - 2 * (row - 3), (n, row, value))
    require((sum(target) - value) % 2 == 0, (n, row, "defect parity"))
    return value


def j2_defect(n: int, row: int) -> int:
    value = (sum(j2_target(n, row)) - j2_exponent(n, row)) // 2
    require(value == n + row - 5, (n, row, value))
    return value


def area_three_pair_target(order: int, i: int, j: int) -> Partition:
    """The area-three j=2 target with tail unit losses at rows i<j."""
    validate_order(order)
    require(order >= 3 and type(i) is int and type(j) is int and 2 <= i < j <= order,
            (order, i, j))
    losses = [0] * order
    losses[0] = 1
    losses[i - 1] = 1
    losses[j - 1] = 1
    target = tuple(part - loss for part, loss in zip(adc.staircase(order), losses)
                   if part - loss > 0)
    haa.validate_partition(target, strict=True)
    require(sum(target) == order * order - 3 and sum(losses[1:]) == 2,
            (order, i, j, target))
    return target


def cross_pair_target(n: int, i: int, j: int) -> Partition:
    """Prepend 2n-2 to the lower-order area-three pair target."""
    validate_order(n)
    require(n >= 4, n)
    tail = area_three_pair_target(n - 1, i, j)
    target = (2 * n - 2,) + tail
    haa.validate_partition(target, strict=True)
    require(sum(target) == n * n - 4, (n, i, j, target))
    return target


def pair_layer(i: int, j: int) -> int:
    require(type(i) is int and type(j) is int and 2 <= i < j, (i, j))
    return i + j


def pair_exponent(n: int, i: int, j: int) -> int:
    target = cross_pair_target(n, i, j)
    k = pair_layer(i, j)
    value = minimum_exponent(n) - 2 * (k - 1)
    require((sum(target) - value) % 2 == 0, (n, i, j, "defect parity"))
    return value


def pair_defect(n: int, i: int, j: int) -> int:
    value = (sum(cross_pair_target(n, i, j)) - pair_exponent(n, i, j)) // 2
    require(value == n + i + j - 3, (n, i, j, value))
    return value


def stable_pairs(n: int) -> list[tuple[int, int]]:
    validate_order(n)
    require(n >= 3, n)
    return [(i, j) for i in range(2, n - 1) for j in range(i + 1, n)
            if i + j <= n - 2]


def pair_count_by_enumeration(k: int) -> int:
    require(type(k) is int and k >= 1, k)
    pairs = [(i, j) for i in range(2, k) for j in range(i + 1, k + 1) if i + j == k]
    # i=2+a, j=i+1+b gives 2a+b=k-5, with a,b nonnegative.
    composition_count = sum(1 for a in range(max(0, k - 5) // 2 + 1)
                            if k - 5 - 2 * a >= 0) if k >= 5 else 0
    require(len(pairs) == composition_count == p2(k - 5), (k, pairs, composition_count))
    return len(pairs)


def structural_rows(n: int) -> list[dict]:
    validate_order(n)
    require(n >= 3, n)
    rows = []
    for k in range(1, n - 1):
        diagonal = 1
        pair = pair_fan_value(k)
        deep = deep_remainder_value(k)
        total = diagonal + pair + deep
        require(total == fan_value(k), (n, k, total, fan_value(k)))
        require(pair == pair_count_by_enumeration(k), (n, k, pair))
        rows.append({
            "k": k, "exponent": minimum_exponent(n) - 2 * (k - 1),
            "j2_diagonal": diagonal, "area_three_pair_sum": pair,
            "deep_j1_or_recursive_j3_remainder": deep,
            "total_conditional_coefficient": total,
            "shallow_diagonal_plus_pair_only": shallow_fan_value(k),
            "shallow_deficit": fan_value(k) - shallow_fan_value(k),
        })
    require(sum(row["area_three_pair_sum"] for row in rows) == len(stable_pairs(n)),
            (n, "stable pair census"))
    return rows


def structural_certificate(n: int, *, direct: bool = False) -> dict:
    rows = structural_rows(n)
    result = {
        "n": n, "stable_range": "1<=k<=n-2", "layers": rows,
        "j2_target_count": n - 2,
        "stable_cross_pair_count": len(stable_pairs(n)),
        "deep_target_class": "lower area-three j=1 or recursive j=3 tails",
        "deep_class_total_capacity": 1 + adc.target_count(n - 2),
        "deep_remainder_required_for_round110_fan": True,
        "aggregate_coefficients_identify_individual_deep_targets": False,
        "structural_assignments_are_conditional_predictions": True,
        "direct_target_enumeration_checked": direct,
    }
    if direct:
        current = afl.area_four_target_records(n)
        current_partitions = {tuple(row["partition"]) for row in current}
        j2_records = [row for row in current if row["tail_deficit"] == 2]
        expected_j2 = {j2_target(n, row) for row in range(3, n + 1)}
        require({tuple(row["partition"]) for row in j2_records} == expected_j2,
                (n, "j2 diagonal target census"))
        lower = adc.area_three_target_records(n - 1)
        pair_records = [row for row in lower if row["tail_deficit"] == 2]
        require(len(pair_records) == math.comb(n - 2, 2), (n, "area-three pair census"))
        decoded = set()
        for record in pair_records:
            losses = record["row_losses"]
            rows_with_loss = [index + 1 for index in range(1, n - 1) if losses[index]]
            require(len(rows_with_loss) == 2 and all(losses[index] == 1
                    for index in range(1, n - 1) if losses[index]), (n, record))
            i, j = rows_with_loss
            target = cross_pair_target(n, i, j)
            require(target == (2 * n - 2,) + tuple(record["partition"]) and
                    target in current_partitions, (n, i, j, target))
            decoded.add((i, j))
        require(len(decoded) == len(pair_records), (n, "pair decoding collision"))
        stable = [(i, j) for i, j in decoded if i + j <= n - 2]
        require(set(stable) == set(stable_pairs(n)), (n, "stable pair mismatch"))
        deep_records = [row for row in lower if row["tail_deficit"] in (1, 3)]
        require(len(deep_records) == result["deep_class_total_capacity"],
                (n, "deep class capacity"))
        result.update({
            "direct_j2_census": len(j2_records),
            "direct_lower_pair_census": len(pair_records),
            "direct_stable_pair_census": len(stable),
            "direct_deep_census": len(deep_records),
            "direct_cross_tail_bijection_checked": True,
        })
    return result


def explicit_pair_prediction(n: int, i: int, j: int) -> dict:
    return {
        "rows": [i, j], "k": pair_layer(i, j),
        "target": list(cross_pair_target(n, i, j)),
        "predicted_second_exponent": pair_exponent(n, i, j),
        "predicted_size_defect": pair_defect(n, i, j),
    }


def prediction_certificate() -> dict:
    order10 = structural_certificate(10)
    detailed10 = []
    for row in order10["layers"]:
        k = row["k"]
        detailed10.append({
            **row,
            "j2_target": list(j2_target(10, k + 2)),
            "j2_target_predicted_exponent": j2_exponent(10, k + 2),
            "explicit_pair_targets": [explicit_pair_prediction(10, i, j)
                                      for i, j in stable_pairs(10) if i + j == k],
        })
    order11_k = 9
    order11_pairs = [(2, 7), (3, 6), (4, 5)]
    require(pair_fan_value(order11_k) == len(order11_pairs) == 3, "order-11 pair fan")
    return {
        "order_10_target_level_layers": detailed10,
        "order_10_unique_minimum_under_full_rule": {
            "target": list(j2_target(10, 3)), "exponent": j2_exponent(10, 3),
            "other_j1_or_recursive_j3_contribution_at_k1": 0,
        },
        "order_11_new_ninth_layer": {
            "k": order11_k, "exponent": minimum_exponent(11) - 2 * (order11_k - 1),
            "predicted_coefficient": fan_value(order11_k),
            "j2_diagonal": 1, "deep_remainder": 8, "pair_sum": 3,
            "pair_rows": [list(pair) for pair in order11_pairs],
            "j2_target": list(j2_target(11, 11)),
            "j2_target_predicted_exponent": j2_exponent(11, 11),
        },
        "order_11_fourth_residual_formula": "C_(11,4)=C_(9,6)+V_(10,5)+V_(11,4)=C_(9,6)+10",
        "order_11_fourth_residual_numeric_value_requires_separate_audit": True,
        "predictions_used_in_pair_counting_proof": False,
        "predictions_are_actual_target_theorems": False,
    }


def build_analysis() -> dict:
    certificates = [structural_certificate(n, direct=n <= 12) for n in range(3, 101)]
    require(all(row["total_conditional_coefficient"] ==
                row["shallow_diagonal_plus_pair_only"] + row["deep_j1_or_recursive_j3_remainder"]
                for cert in certificates for row in cert["layers"]), "deep decomposition")
    return {
        "metadata": {
            "witness_kind": "area-four-structural-three-fan-round111-v1",
            "round": 111, "date": "2026-12-03",
            "construction_reads_target_coefficients": False,
            "target_file_read": False, "saved_target_compared": False,
            "solver_used": False, "pair_sum_bijection_proved": True,
            "deep_remainder_necessity_proved_conditionally": True,
            "structural_rule_proved_for_actual_targets": False,
            "stable_three_fan_rule_proved": False,
            "Z_n_equals_one_proved": False,
            "anchor_exponent_prediction_proved": False,
            "individual_deep_targets_identified": False,
            "natural_area_partner_constructed": False,
            "original_problem_solved": False,
        },
        "generation": {"structural_orders": [3, 100], "direct_target_orders": [3, 12]},
        "general_formulas": {
            "fan_normalization": "V_(n,k)=k+p2(k-5)=1+(k-1)+p2(k-5)",
            "j2_diagonal": "nu_(n,r)=delta_n-2e1-e2-er, k=r-2, s=n^2-2n-2(r-3), 3<=r<=n",
            "pair_coordinates": "lower area-three j=2 rows 2<=i<j; k=i+j",
            "pair_bijection": "i=2+a, j=i+1+b if and only if 2a+b=k-5",
            "pair_count": "p2(k-5), independent of n for k<=n-2",
            "deep_remainder": "k-1 targets with lower area-three j=1 or recursive j=3 tails",
            "generating_function_refinement": "1/(1-x)+x/(1-x)^2+x^4/((1-x)(1-x^2))=(1+x+x^4)/((1-x)(1-x^2))",
            "conditional_anchor": "the full rule makes the r=3 anchor the unique k=1 target",
        },
        "structural_orders": certificates,
        "predictions": prediction_certificate(),
        "summary": {
            "structural_orders": len(certificates), "direct_target_orders": 10,
            "nonrecursive_origin_components": 3,
            "pair_sum_first_nonzero_layer": 5,
            "deep_remainder_at_layer_k": "k-1",
            "shallow_pair_only_explanation_suffices": False,
            "order_11_new_nonrecursive_prediction_at_83": 12,
            "order_11_new_residual_prediction": "C9,6+10; numeric value requires separate audit",
            "unique_anchor_follows_conditionally": True,
            "individual_deep_targets_identified": False,
            "natural_area_partner_constructed": False,
            "original_problem_solved": False,
        },
    }


def clean(poly: Counter[int]) -> Counter[int]:
    return Counter({key: value for key, value in poly.items() if value})


def saved_target_audit(target_path: str | Path = "data/polynomials.json") -> dict:
    """Compare only aggregate saved coefficients after the target-free construction."""
    path = Path(target_path)
    require(path.exists(), f"saved target audit requires an explicit target file: {path}")
    targets = research.load_targets(str(path))
    orders = []
    for n in range(3, 10):
        P, H, E = aro.saved_polynomials(targets, n, 4)
        previous = aro.saved_polynomials(targets, n - 1, 4)[0]
        shifted = Counter({key + 2 * n - 1: value for key, value in previous.items()})
        U = clean(P - shifted)
        require(all(value >= 0 for value in (P - shifted).values()), (n, "negative U"))
        rows = structural_rows(n)
        actual = [U[row["exponent"]] for row in rows]
        expected = [row["total_conditional_coefficient"] for row in rows]
        require(actual == expected, (n, actual, expected, "aggregate fan audit"))
        orders.append({"n": n, "aggregate_coefficients": actual,
                       "structural_class_assignments_confirmed": False})
    P9, H9, E9 = aro.saved_polynomials(targets, 9, 4)
    c9_6 = E9[minimum_exponent(9) - 2 * 5]
    require(c9_6 == 18, c9_6)
    c10_5 = c9_6 + fan_value(5)
    c11_4 = c10_5 + fan_value(4)
    require((c10_5, c11_4) == (24, 28), (c10_5, c11_4))
    return {
        "orders": orders, "target_file_read": True,
        "aggregate_fan_orders_checked": [3, 9],
        "class_level_predictions_confirmed": False,
        "individual_target_predictions_confirmed": False,
        "C9_6": c9_6, "predicted_C10_5": c10_5,
        "new_order_11_fourth_residual_prediction": {
            "exponent": minimum_exponent(11) - 2 * 3, "coefficient": c11_4,
            "formula": "18+6+4=28",
        },
        "orders_7_through_9_remain_conditional": True,
        "audit_is_not_an_arbitrary_order_theorem": True,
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
