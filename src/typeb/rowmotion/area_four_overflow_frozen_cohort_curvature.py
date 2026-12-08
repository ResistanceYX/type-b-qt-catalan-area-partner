#!/usr/bin/env python3
"""Round 132: frozen cohort curvatures and two-boundary reconstruction.

Within round 131's vertical-curvature class, write u_z=k_z(0),
w_z=k_z(1)-k_z(0), and let c_x be the second difference at center x.  Every
c_x is frozen at birth.  The whole triangular rule is equivalently encoded by
(u_z), (w_z), and (c_x), with canonical cohort gauge A(0)=A(1)=0, D(0)=0.
The main construction is target-free.

A strictly isolated saved-target audit extends round 131's explicit table
through order eight with 32 actual paths.  It does not construct order nine,
an arbitrary-order target completion, a natural statistic, or an actual target
assignment.
"""
from __future__ import annotations

import argparse
import hashlib
import json
from collections import Counter, defaultdict
from collections.abc import Callable
from pathlib import Path

from typeb.core import research
from typeb.rowmotion import area_four_overflow_joint_registers as aojr
from typeb.rowmotion import area_four_overflow_register_separability as aors
from typeb.rowmotion import area_four_overflow_triangular_integrability as aoti
from typeb.rowmotion import area_four_overflow_vertical_curvature as aov

ROOT = Path(__file__).resolve().parents[3]
DEFAULT_WITNESS = ROOT / "见证" / "行运动" / "面积四越区cohort曲率冻结.json"
DEFAULT_AUDIT_WITNESS = ROOT / "见证" / "行运动" / "面积四越区cohort曲率冻结有限审计.json"
DEFAULT_TARGETS = ROOT / "data" / "polynomials.json"
FORMULA_MAX_ORDER = 60
DIRECT_MAX_ORDER = 12
AUDIT_MAX_ORDER = 8
IntFunction = Callable[[int, int], int]
Signature = dict[str, tuple[int, ...]]
Tables = dict[str, dict[int, int]]
Completion = dict[int, dict[str, tuple[int, ...]]]


class VerificationError(ValueError):
    """A frozen-curvature, reconstruction, finite audit or witness check failed."""


def require(condition: bool, message: object) -> None:
    if not condition:
        raise VerificationError(message)


def validate_age(age: int) -> None:
    require(type(age) is int and age >= 0, age)


def validate_z(z: int) -> None:
    require(type(z) is int and z >= 0, z)


def second_differences(values: list[int]) -> list[int]:
    return [values[x + 1] - 2 * values[x] + values[x - 1]
            for x in range(1, len(values) - 1)]


def validate_signature(signature: Signature) -> int:
    require(type(signature) is dict and set(signature) == {"u", "w", "c"}, signature)
    for values in signature.values():
        require(type(values) is tuple and all(type(value) is int for value in values), signature)
    max_z = len(signature["u"]) - 1
    require(max_z >= 0 and len(signature["w"]) == max_z and
            len(signature["c"]) == max(0, max_z - 1), signature)
    return max_z


def cohort_signature(age: int, max_z: int, A: IntFunction = aov.demo_A,
                     B: IntFunction = aov.demo_B,
                     D: IntFunction = aov.demo_D) -> Signature:
    """Read (u,w,c) directly from any A+B+xD representative."""
    validate_age(age)
    validate_z(max_z)
    r = aov.anchor(age)
    A0 = A(0, age)
    u = tuple(2 * r + 1 + z - A0 - B(z, age) for z in range(max_z + 1))
    if max_z:
        slope = A(1, age) - A0
        w = tuple(1 - slope - D(z, age) for z in range(1, max_z + 1))
    else:
        w = ()
    c = tuple(-(A(x + 1, age) - 2 * A(x, age) + A(x - 1, age))
              for x in range(1, max_z))
    signature = {"u": u, "w": w, "c": c}
    require(all(type(value) is int for values in signature.values() for value in values),
            signature)
    validate_signature(signature)
    return signature


def signature_from_tables(age: int, tables: Tables) -> Signature:
    require(type(tables) is dict and set(tables) == {"A", "B", "D"}, tables)
    lengths = {name: len(values) for name, values in tables.items()}
    require(len(set(lengths.values())) == 1 and lengths["A"] >= 1, lengths)
    max_z = lengths["A"] - 1
    for values in tables.values():
        require(set(values) == set(range(max_z + 1)) and
                all(type(value) is int for value in values.values()), tables)
    A, B, D = tables["A"], tables["B"], tables["D"]
    r = aov.anchor(age)
    u = tuple(2 * r + 1 + z - A[0] - B[z] for z in range(max_z + 1))
    w = tuple(1 - (A[1] - A[0]) - D[z] for z in range(1, max_z + 1))
    c = tuple(-(A[x + 1] - 2 * A[x] + A[x - 1]) for x in range(1, max_z))
    signature = {"u": u, "w": w, "c": c}
    validate_signature(signature)
    return signature


def layers_from_signature(age: int, z: int, signature: Signature) -> list[int]:
    validate_age(age)
    max_z = validate_signature(signature)
    validate_z(z)
    require(z <= max_z, (z, max_z))
    if z == 0:
        return [signature["u"][0]]
    layers = [signature["u"][z], signature["u"][z] + signature["w"][z - 1]]
    for x in range(1, z):
        layers.append(2 * layers[x] - layers[x - 1] + signature["c"][x - 1])
    require(len(layers) == z + 1, (age, z, signature, layers))
    return layers


def tables_from_signature(age: int, signature: Signature) -> Tables:
    """Canonical cohort gauge: A(0)=A(1)=0 and D(0)=0."""
    validate_age(age)
    max_z = validate_signature(signature)
    r = aov.anchor(age)
    A: dict[int, int] = {0: 0}
    if max_z:
        A[1] = 0
    for x in range(1, max_z):
        A[x + 1] = 2 * A[x] - A[x - 1] - signature["c"][x - 1]
    B = {z: 2 * r + 1 + z - signature["u"][z] for z in range(max_z + 1)}
    D = {0: 0}
    D.update({z: 1 - signature["w"][z - 1] for z in range(1, max_z + 1)})
    tables = {"A": A, "B": B, "D": D}
    require(signature_from_tables(age, tables) == signature, (age, signature, tables))
    return tables


def canonical_H(x: int, z: int, age: int, signature: Signature) -> int:
    require(type(x) is int and type(z) is int and 0 <= x <= z, (x, z))
    tables = tables_from_signature(age, signature)
    require(z < len(tables["A"]), (x, z, signature))
    return tables["A"][x] + tables["B"][z] + x * tables["D"][z]


def prescribed_signature_example() -> Signature:
    return {"u": (3, 4, 5, 6, 7), "w": (1, 0, -1, 2), "c": (2, -3, 5)}


def window_certificate() -> dict:
    positions = scalars = cohorts = births = 0
    for age in range(8):
        signature = cohort_signature(age, 12)
        require(validate_signature(signature) == 12, signature)
        tables = tables_from_signature(age, signature)
        A0, slope = aov.demo_A(0, age), aov.demo_A(1, age) - aov.demo_A(0, age)
        for z in range(13):
            cohorts += 1
            observed = aov.cohort_layers_z(age, z)
            require(layers_from_signature(age, z, signature) == observed, (age, z))
            for x in range(z + 1):
                expected_A = aov.demo_A(x, age) - A0 - x * slope
                expected_B = aov.demo_B(z, age) + A0
                expected_D = 0 if z == 0 else aov.demo_D(z, age) + slope
                require((tables["A"][x], tables["B"][z], tables["D"][z]) ==
                        (expected_A, expected_B, expected_D), (age, x, z, tables))
                require(canonical_H(x, z, age, signature) ==
                        aov.demo_A(x, age) + aov.demo_B(z, age) +
                        x * aov.demo_D(z, age), (age, x, z))
                positions += 1
        scalars += sum(len(values) for values in signature.values())
        births += len(signature["c"])
    prescribed = prescribed_signature_example()
    prescribed_tables = tables_from_signature(0, prescribed)
    require(signature_from_tables(0, prescribed_tables) == prescribed, prescribed_tables)
    prescribed_layers = [layers_from_signature(0, z, prescribed) for z in range(5)]
    require(prescribed_layers[-1] == [7, 9, 13, 14, 20], prescribed_layers)
    return {
        "window": "ages 0..7, z=0..12",
        "triangular_positions_checked": positions,
        "cohorts_reconstructed": cohorts,
        "signature_scalars_checked": scalars,
        "distinct_birth_curvatures_checked": births,
        "signature_scalars_per_age_at_Z12": 36,
        "triangular_positions_per_age_at_Z12": 91,
        "canonical_gauge": "A(0)=A(1)=0, D(0)=0",
        "gauge_A": "A_can(x)=A(x)-A(0)-x(A(1)-A(0))",
        "gauge_B": "B_can(z)=B(z)+A(0)",
        "gauge_D": "D_can(z)=D(z)+A(1)-A(0) for z>=1; D_can(0)=0",
        "arbitrary_prescribed_signature": {key: list(values) for key, values in prescribed.items()},
        "arbitrary_prescribed_cohorts": prescribed_layers,
        "every_signature_gives_a_vertical_curvature_rule": True,
        "finite_replay_is_not_the_arbitrary_order_proof": True,
        "saved_target_read": False,
    }


def frozen_shape_certificate() -> dict:
    cohorts = transitions = positions = curvature_values = 0
    frozen_values = births = 0
    formula_counts = []
    first_nonarithmetic = None
    demo_signature = None
    for n in range(4, FORMULA_MAX_ORDER + 1):
        rows = aors.overflow_records(n)
        by_age = defaultdict(list)
        for row in rows:
            by_age[row["age"]].append(row)
        formula_counts.append(len(rows))
        for age, group in sorted(by_age.items()):
            group.sort(key=lambda row: row["pair_i"])
            coordinates = [(row["pair_i"], row["pair_j"]) for row in group]
            require(coordinates == aov.cohort_coordinates(n, age), (n, age))
            z = len(group) - 1
            signature = cohort_signature(age, z)
            observed = aov.cohort_layers_z(age, z)
            reconstructed = layers_from_signature(age, z, signature)
            require(reconstructed == observed, (n, age, observed, reconstructed))
            seconds = second_differences(observed)
            require(seconds == list(signature["c"]), (n, age, seconds, signature))
            tables = tables_from_signature(age, signature)
            for x, (i, j) in enumerate(coordinates):
                H = tables["A"][x] + tables["B"][z] + x * tables["D"][z]
                require(H == aov.vertical_H(i, j, age), (n, age, x, z, H))
            if z:
                previous = aov.cohort_layers_z(age, z - 1)
                previous_signature = cohort_signature(age, z - 1)
                beta = 1 + aov.demo_B(z - 1, age) - aov.demo_B(z, age)
                rho = aov.demo_D(z, age) - aov.demo_D(z - 1, age)
                differences = [observed[x] - previous[x] for x in range(z)]
                require(differences == [beta - x * rho for x in range(z)],
                        (n, age, differences, beta, rho))
                require(signature["u"][z] - previous_signature["u"][z - 1] == beta,
                        (n, age, "u transport"))
                if z >= 2:
                    require(signature["w"][z - 1] - previous_signature["w"][z - 2] == -rho,
                            (n, age, "w transport"))
                    require(len(signature["c"]) == len(previous_signature["c"]) + 1,
                            (n, age, "one birth"))
                    births += 1
                require(signature["c"][:len(previous_signature["c"])] ==
                        previous_signature["c"], (n, age, "frozen c prefix"))
                old_seconds = second_differences(previous)
                require(seconds[:len(old_seconds)] == old_seconds,
                        (n, age, old_seconds, seconds))
                frozen_values += len(old_seconds)
                transitions += 1
            if first_nonarithmetic is None and any(seconds):
                first_nonarithmetic = {"n": n, "age": age, "layers": observed,
                                       "second_differences": seconds,
                                       "u_z": signature["u"][z],
                                       "w_z": signature["w"][z - 1]}
            if n == 6 and age == 0:
                demo_signature = {key: list(values) for key, values in signature.items()}
                require(demo_signature == {"u": [5, 5, 7], "w": [1, 1], "c": [-2]},
                        demo_signature)
            cohorts += 1
            positions += len(observed)
            curvature_values += len(seconds)
    direct_counts = []
    for n in range(4, DIRECT_MAX_ORDER + 1):
        direct = aors.overflow_records(n, direct=True)
        formula = aors.overflow_records(n)
        require([(row["pair_i"], row["pair_j"], row["age"]) for row in direct] ==
                [(row["pair_i"], row["pair_j"], row["age"]) for row in formula], n)
        require(all(research.area(row["path_word"]) == 4 for row in direct), n)
        direct_counts.append(len(direct))
    require((cohorts, transitions, positions) == (897, 867, 18271),
            (cohorts, transitions, positions))
    require(sum(direct_counts) == 131 and first_nonarithmetic is not None and
            demo_signature is not None, (direct_counts, first_nonarithmetic))
    return {
        "definitions": {
            "u_z": "k_z(0)",
            "w_z": "k_z(1)-k_z(0), z>=1",
            "c_x": "k_z(x+1)-2k_z(x)+k_z(x-1), fixed for every z>=x+1",
        },
        "reconstruction": (
            "k_z(0)=u_z; k_z(1)=u_z+w_z; "
            "k_z(x+1)=2k_z(x)-k_z(x-1)+c_x for 1<=x<z"
        ),
        "boundary_transport": (
            "u_z-u_(z-1)=beta(z); w_z-w_(z-1)=-rho(z) for z>=2"
        ),
        "curvature_birth": "for z>=2 exactly c_(z-1) is appended and then remains fixed",
        "formula_orders": [4, FORMULA_MAX_ORDER],
        "formula_cohort_rows": cohorts,
        "cohort_transitions_checked": transitions,
        "formula_overflow_positions": positions,
        "canonical_H_positions_checked": positions,
        "second_difference_values_checked": curvature_values,
        "old_frozen_values_checked_across_transitions": frozen_values,
        "new_birth_curvatures_checked": births,
        "formula_path_counts_by_order": formula_counts,
        "direct_actual_path_orders": [4, DIRECT_MAX_ORDER],
        "direct_overflow_paths": sum(direct_counts),
        "direct_path_counts_by_order": direct_counts,
        "first_demo_nonarithmetic_cohort": first_nonarithmetic,
        "demo_signature_through_order6_age0": demo_signature,
        "finite_replay_is_not_the_arbitrary_order_proof": True,
        "saved_target_read": False,
    }


def build_analysis() -> dict:
    """Build only the target-free arbitrary-order frozen-curvature witness."""
    shape = frozen_shape_certificate()
    window = window_certificate()
    return {
        "metadata": {
            "witness_kind": "area-four-overflow-frozen-cohort-curvature-round132-v1",
            "round": 132, "date": "2026-12-04",
            "construction_reads_target_coefficients": False,
            "target_file_read": False, "saved_target_compared": False,
            "solver_used": False,
            "cohort_curvature_freezing_proved": True,
            "two_boundary_reconstruction_proved": True,
            "signature_presentation_is_if_and_only_if": True,
            "finite_saved_target_audit_in_main_witness": False,
            "arbitrary_order_saved_target_completion_constructed": False,
            "actual_target_assignment_identified": False,
            "actual_individual_target_exponents_proved": False,
            "natural_area_partner_constructed": False,
            "C002_proved": False, "Z_n_equals_one_proved": False,
            "original_problem_solved": False,
        },
        "generation": {
            "main_build_has_no_saved_target_audit": True,
            "isolated_audit_witness": "见证/行运动/面积四越区cohort曲率冻结有限审计.json",
            "finite_replay_is_not_the_arbitrary_order_proof": True,
        },
        "arbitrary_order_theorems": {
            "second_differences_freeze_at_birth": True,
            "first_entry_and_first_step_determine_the_whole_cohort": True,
            "u_w_c_reconstructs_every_A_B_xD_rule": True,
            "every_u_w_c_signature_gives_an_A_B_xD_rule": True,
            "canonical_cohort_gauge_recovers_the_same_H": True,
            "u_and_w_have_affine_boundary_transport": True,
            "nonarithmetic_shapes_can_persist_without_changing_curvature": True,
            "actual_target_assignment_follows": False,
        },
        "frozen_shape_certificate": shape,
        "window_certificate": window,
        "summary": {
            "formula_orders": FORMULA_MAX_ORDER - 3,
            "formula_cohort_rows": shape["formula_cohort_rows"],
            "cohort_transitions_checked": shape["cohort_transitions_checked"],
            "formula_overflow_positions": shape["formula_overflow_positions"],
            "direct_overflow_paths": shape["direct_overflow_paths"],
            "second_difference_values_checked": shape["second_difference_values_checked"],
            "old_frozen_values_checked_across_transitions": shape[
                "old_frozen_values_checked_across_transitions"],
            "new_birth_curvatures_checked": shape["new_birth_curvatures_checked"],
            "window_triangular_positions_checked": window["triangular_positions_checked"],
            "window_signature_scalars_checked": window["signature_scalars_checked"],
            "finite_saved_target_audit_in_main_witness": False,
            "actual_target_assignment_identified": False,
            "natural_area_partner_constructed": False,
            "original_problem_solved": False,
        },
    }


def integer_items(values: Counter[int]) -> list[list[int]]:
    return [[key, values[key]] for key in sorted(values) if values[key]]


def explicit_frozen_completion() -> Completion:
    """Explicit finite table used only by the isolated saved-target audit."""
    return {
        0: {"A": (0, 0, 0, 0, 0), "B": (2, 2, 2, 2, 2),
            "D": (0, 0, 0, 0, 0)},
        1: {"A": (0, 1, 1, 1), "B": (1, 1, -1, -1), "D": (0, 0, 1, 0)},
        2: {"A": (0, 0, 2), "B": (-1, -1, 0), "D": (0, 0, -1)},
        3: {"A": (0,), "B": (-3,), "D": (0,)},
    }


def validate_completion(completion: Completion) -> None:
    require(set(completion) == {0, 1, 2, 3}, completion)
    lengths = {0: 5, 1: 4, 2: 3, 3: 1}
    old = aov.explicit_vertical_completion()
    for age, tables in completion.items():
        require(set(tables) == {"A", "B", "D"}, (age, tables))
        for name, values in tables.items():
            require(type(values) is tuple and len(values) == lengths[age] and
                    all(type(value) is int for value in values), (age, name, values))
        if age < 3:
            for name in ("A", "B", "D"):
                require(tables[name][:len(old[age][name])] == old[age][name],
                        (age, name, "round-131 prefix changed"))
    require(completion[1]["D"][2] - completion[1]["D"][1] == 1 and
            completion[1]["D"][3] - completion[1]["D"][2] == -1, completion[1])


def audit_functions(completion: Completion, age: int) -> tuple[IntFunction, IntFunction, IntFunction]:
    tables = completion[age]

    def value(name: str) -> IntFunction:
        def result(coordinate: int, actual_age: int) -> int:
            require(actual_age == age and type(coordinate) is int and
                    0 <= coordinate < len(tables[name]), (name, coordinate, actual_age))
            return tables[name][coordinate]
        return result
    return value("A"), value("B"), value("D")


def audit_assignment_rows(n: int, completion: Completion) -> list[dict]:
    rows = []
    for row in aors.overflow_records(n, direct=True):
        i, j, age = row["pair_i"], row["pair_j"], row["age"]
        require(age in completion, (n, i, j, age))
        r = aov.anchor(age)
        x, z = i - r, j - r - 1
        A, B, D = audit_functions(completion, age)
        H = aov.vertical_H(i, j, age, A, B, D)
        layer = i + j - H
        rows.append({"n": n, "pair_i": i, "pair_j": j, "age": age,
                     "x": x, "z": z, "A_value": A(x, age), "B_value": B(z, age),
                     "D_value": D(z, age), "H_value": H, "forced_layer": layer,
                     "path_word": row["path_word"]})
    return rows


def audit_cohorts(completion: Completion) -> dict:
    layers_by_key = {}
    signatures_by_key = {}
    transitions = []
    for age in sorted(completion):
        A, B, D = audit_functions(completion, age)
        for z in range(len(completion[age]["A"])):
            n = aov.birth_order(age) + z
            layers = aov.cohort_layers_z(age, z, A, B, D)
            signature = cohort_signature(age, z, A, B, D)
            require(layers_from_signature(age, z, signature) == layers, (age, z))
            require(second_differences(layers) == list(signature["c"]), (age, z))
            key = f"{n}:{age}"
            layers_by_key[key] = layers
            signatures_by_key[key] = {name: list(values) for name, values in signature.items()}
            if z:
                previous = aov.cohort_layers_z(age, z - 1, A, B, D)
                previous_signature = cohort_signature(age, z - 1, A, B, D)
                beta = 1 + B(z - 1, age) - B(z, age)
                rho = D(z, age) - D(z - 1, age)
                differences = [layers[x] - previous[x] for x in range(z)]
                require(differences == [beta - x * rho for x in range(z)], (age, z))
                require(signature["u"][z] - previous_signature["u"][z - 1] == beta,
                        (age, z, "u"))
                if z >= 2:
                    require(signature["w"][z - 1] - previous_signature["w"][z - 2] == -rho,
                            (age, z, "w"))
                old_seconds = second_differences(previous)
                new_seconds = second_differences(layers)
                require(new_seconds[:len(old_seconds)] == old_seconds, (age, z))
                transitions.append({"age": age, "z": z, "order": n,
                                    "previous_layers": previous, "layers": layers,
                                    "beta": beta, "rho": rho,
                                    "old_prefix_differences": differences,
                                    "old_second_differences": old_seconds,
                                    "new_second_differences": new_seconds,
                                    "new_tail_curvature": (new_seconds[-1] if z >= 2 else None)})
    expected8 = {"8:0": [7, 8, 9, 10, 11], "8:1": [9, 9, 10, 11],
                 "8:2": [7, 9, 9], "8:3": [10]}
    for key, layers in expected8.items():
        require(layers_by_key[key] == layers, (key, layers_by_key[key]))
    require(layers_by_key["7:1"] == [8, 7, 7] and
            second_differences(layers_by_key["7:1"]) == [1], layers_by_key)
    require(second_differences(layers_by_key["8:1"]) == [1, 0], layers_by_key)
    return {"layers_by_order_and_age": layers_by_key,
            "signatures_by_order_and_age": signatures_by_key,
            "transitions": transitions}


def build_saved_target_audit(target_path: str | Path = DEFAULT_TARGETS) -> dict:
    """Explicit finite saved-target audit; never called by build_analysis()."""
    path = Path(target_path)
    require(path.is_file(), f"saved target audit requires an explicit target file: {path}")
    previous = aojr.saved_target_audit(path)
    residual = {int(n): Counter({layer: multiplicity
                                 for layer, multiplicity in rows})
                for n, rows in previous["residual_layers"].items()
                if 4 <= int(n) <= AUDIT_MAX_ORDER}
    expected = {4: Counter({3: 1}), 5: Counter({4: 2, 5: 1}),
                6: Counter({5: 3, 6: 2, 7: 1}),
                7: Counter({6: 1, 7: 4, 8: 3, 9: 1}),
                8: Counter({7: 2, 8: 1, 9: 5, 10: 3, 11: 2})}
    require(residual == expected, residual)
    completion = explicit_frozen_completion()
    validate_completion(completion)
    cohorts = audit_cohorts(completion)
    assignments = {n: audit_assignment_rows(n, completion) for n in range(4, 9)}
    for n, rows in assignments.items():
        require(Counter(row["forced_layer"] for row in rows) == residual[n],
                (n, rows, residual[n]))
    flat = [row for n in range(4, 9) for row in assignments[n]]
    require(len(flat) == 32 and len({row["path_word"] for row in flat}) == 32, len(flat))

    A1, B1, D1 = audit_functions(completion, 1)
    audit_H = lambda i, j, age: aov.vertical_H(i, j, age, A1, B1, D1)
    old_corners = ((2, 4), (3, 4), (2, 5), (3, 5))
    old_values = [audit_H(i, j, 1) for i, j in old_corners]
    old_defect = aoti.unit_defect(audit_H, 2, 4, 1)
    new_corners = ((2, 5), (3, 5), (2, 6), (3, 6))
    new_values = [audit_H(i, j, 1) for i, j in new_corners]
    new_defect = aoti.unit_defect(audit_H, 2, 5, 1)
    require(old_values == [1, 2, -1, 1] and old_defect == 1, (old_values, old_defect))
    require(new_values == [-1, 1, -1, 0] and new_defect == -1,
            (new_values, new_defect))
    layers = cohorts["layers_by_order_and_age"]
    require(Counter(layers["8:0"] + layers["8:1"] + layers["8:2"] + layers["8:3"]) ==
            residual[8], "order-eight cohorts do not fill the residual")
    return {
        "metadata": {
            "witness_kind": "area-four-overflow-frozen-cohort-curvature-finite-audit-round132-v1",
            "round": 132, "date": "2026-12-04",
            "target_file_read": True, "used_in_main_construction": False,
            "solver_used": False, "binary_assignment_variables_used": False,
            "artificial_coefficient_bound_used": False,
            "round131_table_preserved_as_a_strict_prefix": True,
            "finite_completion_constructed_through_order_8": True,
            "total_actual_paths_through_order8": 32,
            "order8_paths_added": 13,
            "old_age1_curvature_1_remains_frozen_at_order8": True,
            "nonconstant_vertical_curvature_at_orders7_and8": True,
            "completion_beyond_order8_constructed": False,
            "minimum_failure_order_determined": False,
            "arbitrary_order_completion_constructed": False,
            "saved_target_provenance_independently_recomputed": False,
            "actual_individual_target_exponents_identified": False,
            "actual_target_assignment_identified": False,
            "natural_area_partner_constructed": False,
            "C002_proved": False, "Z_n_equals_one_proved": False,
            "original_problem_solved": False,
        },
        "rule": "H=A(x,a)+B(z,a)+xD(z,a); cohorts obey frozen-curvature reconstruction",
        "explicit_A_B_D": {str(age): {name: list(values) for name, values in tables.items()}
                           for age, tables in sorted(completion.items())},
        "residual_layers": {str(n): integer_items(residual[n]) for n in sorted(residual)},
        "orders_with_exact_residual_match": [4, 5, 6, 7, 8],
        "path_counts_by_order": {str(n): len(assignments[n]) for n in assignments},
        "total_actual_paths": len(flat),
        "all_32_actual_path_words_are_distinct": True,
        "cohort_certificate": cohorts,
        "low_order_assignments": flat,
        "layer_distributions": {str(n): integer_items(Counter(
            row["forced_layer"] for row in assignments[n])) for n in assignments},
        "order8_frozen_shape": {
            "age0": {"layers": layers["8:0"], "second_differences": [0, 0, 0]},
            "age1": {"layers": layers["8:1"], "second_differences": [1, 0],
                     "old_c1": 1, "new_c2": 0},
            "age2": {"layers": layers["8:2"], "second_differences": [-2],
                     "new_c1": -2},
            "age3": {"layers": layers["8:3"], "second_differences": []},
            "age1_order7_c1": 1,
            "age1_order8_c1": second_differences(layers["8:1"])[0],
            "the_old_curvature_did_not_change": True,
        },
        "nonconstant_unit_curvature": {
            "age": 1,
            "old_order6_to7_corners_n_i_j": [[j + 2, i, j] for i, j in old_corners],
            "old_corner_H_values": old_values, "old_unit_defect": old_defect,
            "new_order7_to8_corners_n_i_j": [[j + 2, i, j] for i, j in new_corners],
            "new_corner_H_values": new_values, "new_unit_defect": new_defect,
            "successive_defects_are_1_and_minus1": True,
            "not_the_constant_curvature_round130_subclass": True,
        },
        "finite_completion_is_not_a_natural_statistic": True,
        "order9_or_arbitrary_order_extension_is_not_constructed": True,
        "actual_target_assignment_follows": False,
    }


def verify_witness(path: str | Path = DEFAULT_WITNESS) -> dict:
    raw = json.loads(Path(path).read_text(encoding="utf-8"))
    rebuilt = build_analysis()
    require(raw == rebuilt, "saved witness differs from deterministic reconstruction")
    return rebuilt["summary"]


def verify_audit_witness(path: str | Path = DEFAULT_AUDIT_WITNESS,
                         target_path: str | Path = DEFAULT_TARGETS) -> dict:
    raw = json.loads(Path(path).read_text(encoding="utf-8"))
    rebuilt = build_saved_target_audit(target_path)
    require(raw == rebuilt, "saved audit witness differs from deterministic reconstruction")
    return {"finite_completions_through_order8": 1, "paths_per_completion": 32,
            "order8_path_count": 13,
            "age1_frozen_second_differences": [1, 0],
            "successive_unit_defects": [1, -1],
            "original_problem_solved": rebuilt["metadata"]["original_problem_solved"]}


def write_new(result: dict, output: Path) -> None:
    if output.exists():
        raise VerificationError(f"refusing to overwrite existing output: {output}")
    text = json.dumps(result, ensure_ascii=False, sort_keys=True,
                      separators=(",", ":")) + "\n"
    output.parent.mkdir(parents=True, exist_ok=True)
    output.write_text(text, encoding="utf-8")
    print(json.dumps({"written": str(output), "bytes": len(text.encode("utf-8")),
                      "sha256": hashlib.sha256(text.encode("utf-8")).hexdigest()},
                     ensure_ascii=False, indent=2))


def main() -> None:
    if not __debug__:
        raise VerificationError("optimized mode is refused; explicit checks must remain active")
    parser = argparse.ArgumentParser(description=__doc__)
    action = parser.add_mutually_exclusive_group(required=True)
    action.add_argument("--output")
    action.add_argument("--verify", nargs="?", const=str(DEFAULT_WITNESS))
    action.add_argument("--audit-output")
    action.add_argument("--verify-audit", nargs="?", const=str(DEFAULT_AUDIT_WITNESS))
    action.add_argument("--target-audit", nargs="?", const=str(DEFAULT_TARGETS))
    args = parser.parse_args()
    if args.verify is not None:
        print(json.dumps(verify_witness(args.verify), ensure_ascii=False, indent=2))
    elif args.verify_audit is not None:
        print(json.dumps(verify_audit_witness(args.verify_audit), ensure_ascii=False, indent=2))
    elif args.target_audit is not None:
        print(json.dumps(build_saved_target_audit(args.target_audit), ensure_ascii=False, indent=2))
    elif args.audit_output:
        write_new(build_saved_target_audit(), Path(args.audit_output))
    else:
        write_new(build_analysis(), Path(args.output))


if __name__ == "__main__":
    main()
