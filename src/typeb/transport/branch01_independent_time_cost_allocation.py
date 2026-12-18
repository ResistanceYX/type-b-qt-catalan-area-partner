"""Branch 01, round 116: existence, construction and uniqueness of zero-residual cost allocations."""
from __future__ import annotations

import argparse
import copy
from fractions import Fraction
import hashlib
import json
from pathlib import Path
import sys

from typeb.transport import branch01_independent_time_scalarization as previous

ROOT = Path(__file__).resolve().parents[3]
WITNESS = ROOT / "见证/运输/branch01-independent-time-cost-allocation.json"
INPUT_SCHEMA = "typeb.branch01.independent-time-cost-allocation-query.v1"
OUTPUT_SCHEMA = "typeb.branch01.independent-time-cost-allocation.result.v1"
AUDIT_SCHEMA = "typeb.branch01.independent-time-cost-allocation.audit.v1"
WITNESS_SCHEMA = AUDIT_SCHEMA
CLAIM_IDS = ["B01-T272", "B01-T273"]
PREVIOUS_WITNESS_SHA256 = "d81c57386b09eb3f40c5e336597696eaef9b53af5a2f8d19430468126146de9c"

require = previous.require
canonical_bytes = previous.canonical_bytes
sha256 = previous.sha256
path_label = previous.path_label
parse_json = previous.parse_json
strict_object = previous.strict_object
read_witness = lambda: parse_json(WITNESS.read_bytes())
nonnegative_rational = previous.nonnegative_rational
vector_text = previous.vector_text


def audit_payload(audit):
    return {key: value for key, value in audit.items() if key != "status"}


def _rows_digest(rows):
    return sha256(canonical_bytes(rows))


def make_query(components=(("fast", 1, 0, ()), ("middle", 1, 0, ()), ("slow", 1, 0, ())),
               times=None, cost=2, component_costs=None,
               cost_exponent=1, candidate_log_powers=()):
    if times is None:
        times = {name: 0 for name, *_ in components}
    return {"schema": INPUT_SCHEMA,
            "components": [{"component": name, "amplitude": amplitude,
                            "order": order, "log_powers": list(powers)}
                           for name, amplitude, order, powers in components],
            "times": [{"component": name, "time": times[name]} for name, *_ in components],
            "cost": cost,
            "component_costs": (None if component_costs is None else
                [{"component": name, "cost": component_costs[name]} for name, *_ in components]),
            "candidate_modulus": {"cost_exponent": cost_exponent,
                                  "log_powers": list(candidate_log_powers)}}


def sample_query():
    return make_query(times={"fast": 1, "middle": 2, "slow": 3},
                      component_costs={"fast": "1/3", "middle": "2/3", "slow": 1})


def to_previous_query(query):
    answer = copy.deepcopy(query)
    answer["schema"] = previous.INPUT_SCHEMA
    return answer


def normalize_query(query):
    strict_object(query, {"schema", "components", "times", "cost", "component_costs",
                          "candidate_modulus"}, "query")
    require(query["schema"] == INPUT_SCHEMA, "query schema")
    return previous.normalize_query(to_previous_query(query))


def from_previous_query(query):
    answer = copy.deepcopy(query)
    answer["schema"] = INPUT_SCHEMA
    return answer


def _components(specification):
    query = make_query(components=specification)
    components, _, _, _, _, _ = normalize_query(query)
    return components


def permuted_query(query):
    answer = copy.deepcopy(query)
    answer["components"].reverse()
    answer["times"].reverse()
    if answer["component_costs"] is not None:
        answer["component_costs"].reverse()
    return answer


def _zero_allocation(names):
    return {name: Fraction(0) for name in names}


def _allocation_rows(names, exact_costs, expressions=None):
    rows = []
    for name in names:
        exact = None if exact_costs is None else str(exact_costs[name])
        expression = "0" if expressions is None else expressions[name]
        if exact is not None:
            expression = exact
        rows.append({"component": name, "cost_exact_rational": exact,
                     "cost_expression": expression})
    return rows


def _check_exact_allocation(names, times, total_cost, scalar_time, costs):
    require(set(costs) == set(names), "allocation coverage")
    require(all(value >= 0 for value in costs.values()), "allocation nonnegative")
    require(sum(costs.values(), Fraction(0)) == total_cost, "allocation sum")
    require(all(costs[name] == 0 for name in names if times[name] == 0),
            "finite allocation must vanish at zero times")
    raw = sum((costs[name] / times[name] for name in names if times[name] > 0), Fraction(0))
    require(scalar_time is not None and scalar_time > 0, "positive exact scalar time")
    require(raw == total_cost / scalar_time, "zero residual allocation")
    return raw


def two_term_allocation(names, times, total_cost, scalar_time, scalar_expression,
                        fast, slow, conditional=False):
    a, b = times[fast], times[slow]
    require(a < b and a > 0, "ordered positive endpoints")
    exact_costs = None
    if scalar_time is not None:
        require(a < scalar_time < b, "strict scalar-time interior")
        exact_costs = _zero_allocation(names)
        exact_costs[fast] = total_cost * a * (b - scalar_time) / (scalar_time * (b - a))
        exact_costs[slow] = total_cost * b * (scalar_time - a) / (scalar_time * (b - a))
        require(exact_costs[fast] > 0 and exact_costs[slow] > 0, "two-term positivity")
        _check_exact_allocation(names, times, total_cost, scalar_time, exact_costs)
    expressions = {name: "0" for name in names}
    expressions[fast] = (f"({total_cost})*({a})*(({b})-s)/(s*(({b})-({a})))")
    expressions[slow] = (f"({total_cost})*({b})*(s-({a}))/(s*(({b})-({a})))")
    return {"kind": "two_term_interior", "conditional_on_strict_interior": conditional,
            "support": [fast, slow], "fast_time": str(a), "slow_time": str(b),
            "required_scalar_time_condition": f"({a})<s<({b})",
            "scalar_time_exact_rational": None if scalar_time is None else str(scalar_time),
            "scalar_time_expression": scalar_expression,
            "fast_weight_formula": "x_a=a*(b-s)/(s*(b-a))",
            "slow_weight_formula": "x_b=b*(s-a)/(s*(b-a))",
            "sum_identity": "x_a+x_b=1",
            "reciprocal_identity": "x_a/a+x_b/b=1/s",
            "rows": _allocation_rows(names, exact_costs, expressions),
            "exact_rational_costs_certified": exact_costs is not None,
            "symbolic_formula_certified_without_numeric_inverse": True,
            "numeric_root_finding_used": False}


def boundary_allocation(names, times, total_cost, scalar_time, fastest):
    require(scalar_time is not None and times[fastest] == scalar_time and scalar_time > 0,
            "boundary allocation")
    costs = _zero_allocation(names)
    costs[fastest] = total_cost
    raw = _check_exact_allocation(names, times, total_cost, scalar_time, costs)
    return {"kind": "boundary_single_time_level", "support": [fastest],
            "boundary_rule": "if s=t_min_positive, every finite zero-residual allocation puts all cost on the fastest positive-time level",
            "rows": _allocation_rows(names, costs),
            "independent_T": str(raw), "common_Theta": str(total_cost / scalar_time),
            "exact_rational_costs_certified": True, "numeric_root_finding_used": False}


def arbitrary_common_allocation(names, times, total_cost, scalar_time, costs):
    chosen = _zero_allocation(names) if costs is None else dict(costs)
    if costs is None:
        chosen[names[0]] = total_cost
    if scalar_time == 0:
        if total_cost > 0:
            require(any(chosen[name] > 0 for name in names), "positive total at common zero")
            raw = "infinity"
            common = "infinity"
        else:
            raw = common = "0"
    else:
        raw = _check_exact_allocation(names, times, total_cost, scalar_time, chosen)
        common = str(total_cost / scalar_time)
        raw = str(raw)
    return {"kind": "every_allocation_lossless", "rows": _allocation_rows(names, chosen),
            "actual_allocation_reused_when_supplied": costs is not None,
            "independent_T": raw, "common_Theta": common,
            "common_zero_infinity_convention": scalar_time == 0 and total_cost > 0,
            "exact_rational_costs_certified": True, "numeric_root_finding_used": False}


def monotone_full_support_allocation(components, times, total_cost, scalarization):
    monotone = previous.exact_monotone_class(components)
    applicable = monotone and all(value > 0 for value in times.values()) and total_cost > 0
    base = {"applicable": applicable, "monotone_class": monotone,
            "all_times_strictly_positive": all(value > 0 for value in times.values()),
            "formula": "c_alpha=C*q_0,alpha*t_alpha/(Q_0*s)",
            "proof": "Q_0*s=sum q_0,alpha*t_alpha gives sum c=C, and sum c_alpha/t_alpha=C/(Q_0*s)*sum q_0,alpha=C/s",
            "deep_H_j_1_factors_preserved": True,
            "zero_time_extension_claimed": False, "numeric_root_finding_used": False}
    if not applicable:
        base.update({"rows": None, "exact_rational_costs_certified": False,
                     "reason": "requires the all-nonpositive monotone class, strictly positive times and C>0"})
        return base
    weighted = scalarization["weighted_mean_certificate"]
    q_rows = {row["component"]: row for row in weighted["components"]}
    scalar_text = scalarization["value"]
    scalar_time = None if scalar_text is None else Fraction(scalar_text)
    q_sum_text = weighted["Q_0_exact_rational"]
    exact = scalar_time is not None and q_sum_text is not None
    exact_costs = _zero_allocation(components) if exact else None
    expressions = {}
    rows = []
    for name in components:
        q_expression = q_rows[name]["q_0"]
        expressions[name] = (f"({total_cost})*({q_expression})*({times[name]})/"
                             f"(({weighted['Q_0']})*s)")
        if exact:
            q_value = Fraction(q_rows[name]["q_0_exact_rational"])
            exact_costs[name] = total_cost * q_value * times[name] / (Fraction(q_sum_text) * scalar_time)
            require(exact_costs[name] > 0, "full support")
        rows.append({"component": name, "q_0": q_expression,
                     "q_0_exact_rational": q_rows[name]["q_0_exact_rational"],
                     "time": str(times[name]),
                     "cost_exact_rational": None if not exact else str(exact_costs[name]),
                     "cost_expression": expressions[name]})
    if exact:
        raw = _check_exact_allocation(list(components), times, total_cost, scalar_time, exact_costs)
    else:
        raw = None
    base.update({"rows": rows, "Q_0": weighted["Q_0"],
                 "Q_0_exact_rational": q_sum_text,
                 "scalar_time_exact_rational": scalar_text,
                 "scalar_time_expression": scalarization["expression"],
                 "exact_rational_costs_certified": exact,
                 "independent_T": None if raw is None else str(raw),
                 "common_Theta": None if raw is None else str(total_cost / scalar_time),
                 "full_support": True, "symbolic_formula_certified_without_numeric_inverse": True})
    return base


def cost_allocation_certificate(components, times, total_cost, costs, scalarization):
    names = list(components)
    zero = [name for name in names if times[name] == 0]
    positive = [name for name in names if times[name] > 0]
    common = scalarization["status"] == "common_time_direct"
    scalar_text = scalarization["value"]
    scalar_time = None if scalar_text is None else Fraction(scalar_text)
    scalar_expression = scalarization["expression"]
    min_positive = None if not positive else min(times[name] for name in positive)
    max_positive = None if not positive else max(times[name] for name in positive)
    if positive:
        rate_interval = {"lower_reciprocal": str(Fraction(1, 1) / max_positive),
                         "upper_reciprocal": str(Fraction(1, 1) / min_positive),
                         "lower_T": str(total_cost / max_positive),
                         "upper_T": str(total_cost / min_positive),
                         "sharp": True,
                         "proof": "T/C is a convex combination of the positive-time reciprocals; endpoint and interior values are attained on the cost simplex"}
    else:
        rate_interval = None
    certificate = {
        "total_cost": str(total_cost), "component_times": {name: str(times[name]) for name in names},
        "zero_time_components": zero, "positive_time_components": positive,
        "minimum_positive_time": None if min_positive is None else str(min_positive),
        "maximum_positive_time": None if max_positive is None else str(max_positive),
        "scalarization_status": scalarization["status"],
        "scalar_time_exact_rational": scalar_text, "scalar_time_expression": scalar_expression,
        "common_time": common, "finite_raw_rate_interval": rate_interval,
        "zero_time_finite_allocation_rule": "if C>0 and s>0, every finite allocation assigns zero cost to every zero-time component",
        "positive_cost_at_zero_time_gives_infinite_raw_modulus": bool(zero) and total_cost > 0,
        "common_zero_double_infinity_residual_convention": "if all times and s are zero with C>0, every allocation has T=Theta=+infinity and the round115 residual convention is zero",
        "existence_criterion": "C=0: directly; s=0: common-zero convention; s>0: iff C/s belongs to the sharp finite T interval, equivalently s>=t_min_positive",
        "numeric_root_finding_used": False, "numeric_minimization_used": False, "solver_used": False,
    }
    explicit = None
    conditional = None
    if total_cost == 0:
        status = "zero_total_cost"
        exists, unique = True, True
        exact_costs = _zero_allocation(names)
        if costs is not None:
            require(costs == exact_costs, "zero total forces zero component costs")
        explicit = {"kind": "unique_zero_allocation", "rows": _allocation_rows(names, exact_costs),
                    "independent_T": "0", "common_Theta": "0",
                    "exact_rational_costs_certified": True, "numeric_root_finding_used": False}
        condition = "C=0"
    elif common:
        require(scalar_time is not None, "common scalar time is exact")
        exists = True
        unique = len(names) == 1
        status = "common_zero_all_allocations" if scalar_time == 0 else "common_positive_all_allocations"
        explicit = arbitrary_common_allocation(names, times, total_cost, scalar_time, costs)
        condition = "all component times equal s; every nonnegative allocation summing to C is lossless"
    elif not zero:
        require(positive == names and len(names) >= 2, "noncommon all-positive domain")
        fast = min(names, key=lambda name: (times[name], name))
        slow = max(names, key=lambda name: (times[name], name))
        require(times[fast] < times[slow], "distinct extreme times")
        exists = True
        unique = len(names) == 2
        status = "all_positive_exact_two_term" if scalar_time is not None else "all_positive_symbolic_two_term"
        explicit = two_term_allocation(names, times, total_cost, scalar_time, scalar_expression, fast, slow)
        condition = "strict min_time<s<max_time holds without evaluating H^(-1), so the two-term formula is feasible"
    else:
        require(positive and scalar_time != 0, "noncommon with zero times has positive scalar time")
        fast = min(positive, key=lambda name: (times[name], name))
        slow = max(positive, key=lambda name: (times[name], name))
        a, b = times[fast], times[slow]
        if a == b:
            status = "zero_time_infeasible_single_positive_level"
            exists, unique = False, None
            condition = "H(a)-F=sum_zero(G_alpha(a)-G_alpha(0))>0 forces s<a=t_min_positive"
        elif scalar_time is None:
            status = "zero_time_symbolic_boundary_condition"
            exists, unique = None, None
            condition = f"s>=({a}); if s=({a}) use the fastest-level boundary allocation, if s>({a}) use the symbolic two-term allocation"
            conditional = {"boundary_case": f"s=({a}) puts all cost on the time-({a}) level",
                           "interior_case": two_term_allocation(names, times, total_cost, None,
                                                               scalar_expression, fast, slow, conditional=True),
                           "undecided_because_general_inverse_is_symbolic": True}
        elif scalar_time < a:
            status = "zero_time_below_min_positive"
            exists, unique = False, None
            condition = f"s={scalar_time}<t_min_positive={a}; every finite T<=C/a<C/s"
        elif scalar_time == a:
            status = "zero_time_boundary_single_level"
            exists = True
            unique = sum(times[name] == a for name in positive) == 1
            explicit = boundary_allocation(names, times, total_cost, scalar_time, fast)
            condition = "s=t_min_positive; only the fastest positive-time level may receive cost in a finite zero-residual allocation"
        else:
            require(scalar_time < b, "strict upper scalar-time bound")
            status = "zero_time_interior_exact_two_term"
            exists = True
            unique = len(positive) == 2
            explicit = two_term_allocation(names, times, total_cost, scalar_time,
                                           scalar_expression, fast, slow)
            condition = "t_min_positive<s<t_max; the exact two-term allocation is feasible"
    if costs is None:
        actual = {"specified": False, "lossless": None, "equals_explicit_allocation": None}
    else:
        modulus = previous.independent_time_modulus(components, times, total_cost, costs, scalarization)
        fixed = modulus["fixed_actual_cost_exact_transfer"]
        exact_costs = None
        if explicit is not None and explicit.get("exact_rational_costs_certified"):
            exact_costs = {row["component"]: Fraction(row["cost_exact_rational"])
                           for row in explicit["rows"]}
        actual = {"specified": True,
                  "lossless": fixed if type(fixed) is bool else None,
                  "symbolic_condition": None if type(fixed) is bool else fixed,
                  "independent_T": modulus["independent_T"], "common_Theta": modulus["common_Theta"],
                  "residual": modulus["residual"], "residual_status": modulus["residual_status"],
                  "equals_explicit_allocation": None if exact_costs is None else costs == exact_costs}
    certificate.update({
        "status": status, "lossless_allocation_exists": exists,
        "existence_condition_for_this_input": condition,
        "unique_lossless_allocation": unique,
        "uniqueness_scope": "among all nonnegative component-cost allocations summing to C; no allocation means uniqueness is null, and a symbolic undecided existence means uniqueness is null",
        "explicit_allocation": explicit, "conditional_allocation": conditional,
        "actual_allocation": actual,
        "monotone_full_support_allocation": monotone_full_support_allocation(
            components, times, total_cost, scalarization),
        "all_finite_residuals_negative_when_s_below_min_positive": exists is False and bool(zero) and not common,
        "existence_does_not_imply_universal_all_cost_transfer": exists is True and not common,
        "fixed_actual_cost_and_existential_allocation_are_distinct": True,
        "general_symbolic_inverse_numerically_evaluated": False,
    })
    return certificate


def analyze_target(query):
    components, times, cost, costs, delta, lam = normalize_query(query)
    previous_result = previous.analyze_target(to_previous_query(query))
    scalarization = previous.scalarization_certificate(components, times)
    require(previous_result["canonical_common_time"] == scalarization, "round115 scalarization embedding")
    allocation = cost_allocation_certificate(components, times, cost, costs, scalarization)
    return {"schema": OUTPUT_SCHEMA, "claim_ids": CLAIM_IDS,
            "round115_scalarized_result": previous_result,
            "cost_allocation_realizability": allocation,
            "round115_result_exactly_embedded": True,
            "previous_witness_sha256": PREVIOUS_WITNESS_SHA256,
            "mathematical_parameter_scope": "every finite round115 all-real-order independent-time input and every nonnegative exact cost simplex at fixed total cost",
            "machine_exact_parameter_scope": "round115 exact rational syntax; allocations use exact rational values when s and q_0 are certified rational, otherwise exact formulas in the symbolic s",
            "finite_query_infers_sequence_limit": False, "finite_stage_or_grid_limit_inference_used": False,
            "arbitrary_real_parameter_text_accepted": False, "floating_point_accepted": False,
            "numeric_root_finding_used": False, "numeric_minimization_used": False, "solver_used": False,
            "general_symbolic_inverse_numerically_evaluated": False,
            "cost_allocation_changes_total_cost_envelope_scalar_time_or_recovery_modulus": False,
            "zero_residual_existence_implies_universal_all_cost_transfer_claimed": False,
            "cost_allocation_identifiable_from_declared_observables_claimed": False,
            "old_17_regions_projection_tower_or_fibers_reproduced": False}


def analyze_input_bytes(raw):
    require(type(raw) is bytes, "input bytes")
    return analyze_target(parse_json(raw))


def calibrated_query(specification, times, cost=2, component_costs=None):
    components = _components(specification)
    signature = previous.previous.unified_signature(components)
    return make_query(components=specification, times=times, cost=cost,
                      component_costs=component_costs, cost_exponent=str(signature["d"]),
                      candidate_log_powers=vector_text(signature["ell"]))


def constant_specification(names):
    return tuple((name, 1, 0, ()) for name in names)


def cost_range_and_existence_audit():
    constant3 = constant_specification(("fast", "middle", "slow"))
    cases = [
        ("all_positive_three", sample_query(), True, False, "all_positive_exact_two_term", "2"),
        ("all_positive_two_unique", calibrated_query(constant_specification(("a", "b")),
            {"a": 1, "b": 3}, 2, {"a": "1/2", "b": "3/2"}), True, True,
         "all_positive_exact_two_term", "2"),
        ("common_positive", calibrated_query(constant3, {"fast": 2, "middle": 2, "slow": 2},
            2, {"fast": 1, "middle": 0, "slow": 1}), True, False, "common_positive_all_allocations", "2"),
        ("common_zero", calibrated_query(constant3, {"fast": 0, "middle": 0, "slow": 0},
            2, {"fast": 1, "middle": 0, "slow": 1}), True, False, "common_zero_all_allocations", "0"),
        ("zero_total", calibrated_query(constant_specification(("zero", "positive")),
            {"zero": 0, "positive": 3}, 0, {"zero": 0, "positive": 0}), True, True,
         "zero_total_cost", "3/2"),
        ("zero_time_infeasible", calibrated_query(constant3,
            {"fast": 2, "middle": 0, "slow": 3}, 2), False, None,
         "zero_time_below_min_positive", "5/3"),
        ("zero_time_boundary_unique", calibrated_query(constant3,
            {"fast": 2, "middle": 0, "slow": 4}, 2,
            {"fast": 2, "middle": 0, "slow": 0}), True, True,
         "zero_time_boundary_single_level", "2"),
        ("zero_time_interior_unique", calibrated_query(constant3,
            {"fast": 2, "middle": 0, "slow": 5}, 21,
            {"fast": 16, "middle": 0, "slow": 5}), True, True,
         "zero_time_interior_exact_two_term", "7/3"),
        ("zero_time_boundary_nonunique", calibrated_query(constant_specification(("a", "b", "c", "d")),
            {"a": 0, "b": 2, "c": 2, "d": 4}, 2), True, False,
         "zero_time_boundary_single_level", "2"),
        ("general_all_positive_symbolic", calibrated_query((("decay", 1, 1, ()), ("grow", 1, -1, ())),
            {"decay": 1, "grow": 3}, 2), True, True, "all_positive_symbolic_two_term", None),
        ("general_zero_symbolic_undecided", calibrated_query(
            (("decay", 1, 1, ()), ("grow", 1, -1, ()), ("constant", 1, 0, ())),
            {"decay": 0, "grow": 2, "constant": 5}, 2), None, None,
         "zero_time_symbolic_boundary_condition", None),
        ("general_zero_single_level_infeasible", calibrated_query(
            (("decay", 1, 1, ()), ("grow", 1, -1, ()), ("constant", 1, 0, ())),
            {"decay": 0, "grow": 2, "constant": 2}, 2), False, None,
         "zero_time_infeasible_single_positive_level", None),
    ]
    rows = []
    for name, query, exists, unique, status, scalar in cases:
        result = analyze_target(query)
        certificate = result["cost_allocation_realizability"]
        require(certificate["status"] == status, name)
        require(certificate["lossless_allocation_exists"] is exists, name)
        require(certificate["unique_lossless_allocation"] is unique, name)
        require(certificate["scalar_time_exact_rational"] == scalar, name)
        require(result["numeric_root_finding_used"] is False and
                certificate["numeric_root_finding_used"] is False, name)
        if certificate["positive_time_components"]:
            interval = certificate["finite_raw_rate_interval"]
            require(interval["sharp"] is True, name)
        if exists is True and not common_status(status):
            require(certificate["existence_does_not_imply_universal_all_cost_transfer"] is True, name)
        if exists is False:
            require(certificate["all_finite_residuals_negative_when_s_below_min_positive"] is True, name)
        rows.append({"name": name, "status": status, "exists": exists, "unique": unique,
                     "scalar_time": scalar,
                     "explicit_kind": None if certificate["explicit_allocation"] is None else
                                      certificate["explicit_allocation"]["kind"],
                     "output_sha256": sha256(canonical_bytes(result))})
    return {"rows": rows, "rows_sha256": _rows_digest(rows),
            "counts": {"case_count": len(rows), "existence_yes": sum(row["exists"] is True for row in rows),
                       "existence_no": sum(row["exists"] is False for row in rows),
                       "existence_symbolic_undecided": sum(row["exists"] is None for row in rows)},
            "violation_count": 0, "finite_examples_replace_general_proof": False}


def common_status(status):
    return status in ("zero_total_cost", "common_zero_all_allocations", "common_positive_all_allocations")


def explicit_allocation_uniqueness_audit():
    rows = []
    queries = [
        ("three_component_nonunique", sample_query(), {"fast": "1/2", "middle": 0, "slow": "3/2"}, False),
        ("two_component_unique", calibrated_query(constant_specification(("a", "b")),
            {"a": 1, "b": 3}, 2), {"a": "1/2", "b": "3/2"}, True),
        ("zero_boundary_unique", calibrated_query(constant_specification(("fast", "middle", "slow")),
            {"fast": 2, "middle": 0, "slow": 4}, 2), {"fast": 2, "middle": 0, "slow": 0}, True),
        ("zero_interior_unique", calibrated_query(constant_specification(("fast", "middle", "slow")),
            {"fast": 2, "middle": 0, "slow": 5}, 21), {"fast": 16, "middle": 0, "slow": 5}, True),
        ("duplicate_boundary_nonunique", calibrated_query(constant_specification(("a", "b", "c", "d")),
            {"a": 0, "b": 2, "c": 2, "d": 4}, 2), None, False),
        ("common_positive_nonunique", calibrated_query(constant_specification(("a", "b")),
            {"a": 2, "b": 2}, 2), None, False),
        ("common_zero_nonunique", calibrated_query(constant_specification(("a", "b")),
            {"a": 0, "b": 0}, 2), None, False),
        ("zero_total_unique", calibrated_query(constant_specification(("a", "b")),
            {"a": 0, "b": 3}, 0), {"a": 0, "b": 0}, True),
    ]
    for name, query, expected_costs, unique in queries:
        result = analyze_target(query)
        certificate = result["cost_allocation_realizability"]
        require(certificate["unique_lossless_allocation"] is unique, name)
        explicit = certificate["explicit_allocation"]
        require(explicit is not None and explicit["exact_rational_costs_certified"] is True, name)
        actual = {row["component"]: Fraction(row["cost_exact_rational"]) for row in explicit["rows"]}
        if expected_costs is not None:
            expected = {key: Fraction(value) for key, value in expected_costs.items()}
            require(actual == expected, (name, actual, expected))
        if certificate["scalar_time_exact_rational"] != "0":
            components, times, cost, _, _, _ = normalize_query(query)
            _check_exact_allocation(list(components), times, cost,
                                    Fraction(certificate["scalar_time_exact_rational"]), actual)
        rows.append({"name": name, "unique": unique,
                     "costs": {key: str(value) for key, value in actual.items()},
                     "status": certificate["status"]})
    return {"rows": rows, "rows_sha256": _rows_digest(rows),
            "counts": {"allocation_case_count": len(rows),
                       "unique_case_count": sum(row["unique"] for row in rows),
                       "nonunique_case_count": sum(not row["unique"] for row in rows)},
            "uniqueness_classification_proved_not_brute_forced": True,
            "violation_count": 0}


def monotone_full_support_audit():
    cases = [
        ("constant_full_support", sample_query(), True, True),
        ("rational_negative_order", calibrated_query((("a", 1, -1, ()), ("b", 2, -1, ())),
            {"a": 2, "b": 4}, 6), True, True),
        ("deep_symbolic_factors", calibrated_query(
            (("deep", 3, -1, (-1, -2)), ("zero", 2, 0, ())),
            {"deep": 2, "zero": 5}, 3), True, False),
        ("zero_time_not_applicable", calibrated_query(constant_specification(("a", "b", "c")),
            {"a": 0, "b": 2, "c": 4}, 2), False, False),
        ("common_monotone_also_applicable", calibrated_query((("a", 1, -1, ()), ("b", 2, 0, ())),
            {"a": 2, "b": 2}, 4), True, True),
    ]
    rows = []
    for name, query, applicable, exact in cases:
        result = analyze_target(query)
        certificate = result["cost_allocation_realizability"]["monotone_full_support_allocation"]
        require(certificate["applicable"] is applicable, name)
        require(certificate["exact_rational_costs_certified"] is exact, name)
        require(certificate["deep_H_j_1_factors_preserved"] is True and
                certificate["zero_time_extension_claimed"] is False, name)
        if name == "constant_full_support":
            require({row["component"]: row["cost_exact_rational"] for row in certificate["rows"]} ==
                    {"fast": "1/3", "middle": "2/3", "slow": "1"}, name)
        if name == "rational_negative_order":
            require({row["component"]: row["cost_exact_rational"] for row in certificate["rows"]} ==
                    {"a": "6/5", "b": "24/5"}, name)
        if name == "deep_symbolic_factors":
            require("log(e+1)^2" in certificate["Q_0"] and
                    certificate["scalar_time_exact_rational"] is None, name)
            require(certificate["full_support"] is True, name)
        if applicable and exact:
            components, times, cost, _, _, _ = normalize_query(query)
            costs = {row["component"]: Fraction(row["cost_exact_rational"]) for row in certificate["rows"]}
            scalar = Fraction(result["cost_allocation_realizability"]["scalar_time_exact_rational"])
            _check_exact_allocation(list(components), times, cost, scalar, costs)
        rows.append({"name": name, "applicable": applicable, "exact": exact,
                     "Q_0": certificate.get("Q_0"),
                     "scalar_time": certificate.get("scalar_time_exact_rational")})
    return {"rows": rows, "rows_sha256": _rows_digest(rows),
            "counts": {"full_support_case_count": len(rows),
                       "applicable_case_count": sum(row["applicable"] for row in rows),
                       "exact_rational_case_count": sum(row["exact"] for row in rows)},
            "violation_count": 0, "numeric_evaluation_used": False}


def _declared_cost_observables(result):
    base = result["round115_scalarized_result"]
    modulus = base["independent_time_modulus"]
    return {"total_cost": base["total_cost"],
            "independent_envelope": base["independent_envelope"],
            "canonical_common_time": base["canonical_common_time"],
            "candidate_modulus_value": base["candidate_modulus_value"],
            "calibrated_modulus_value": base["calibrated_modulus_value"],
            "independent_T": modulus["independent_T"], "common_Theta": modulus["common_Theta"],
            "residual": modulus["residual"]}


def cost_allocation_nonidentifiability_audit():
    specification = constant_specification(("fast", "middle", "slow"))
    times = {"fast": 1, "middle": 2, "slow": 3}
    costs_a = {"fast": "1/2", "middle": 0, "slow": "3/2"}
    costs_b = {"fast": "1/3", "middle": "2/3", "slow": 1}
    query_a = calibrated_query(specification, times, 2, costs_a)
    query_b = calibrated_query(specification, times, 2, costs_b)
    result_a, result_b = analyze_target(query_a), analyze_target(query_b)
    observable_a, observable_b = _declared_cost_observables(result_a), _declared_cost_observables(result_b)
    require(observable_a == observable_b, "shared declared observables")
    require(observable_a["total_cost"] == "2" and
            observable_a["independent_envelope"]["exact_rational_value"] == "9", "shared C and F")
    require(observable_a["canonical_common_time"]["value"] == "2" and
            observable_a["calibrated_modulus_value"]["value"] == "2/3", "shared s and R")
    require(observable_a["independent_T"] == observable_a["common_Theta"] == "1" and
            observable_a["residual"] == "0", "shared raw modulus and zero residual")
    require(canonical_bytes(result_a) != canonical_bytes(result_b), "different complete cost results")
    for costs, result in ((costs_a, result_a), (costs_b, result_b)):
        normalized = {key: Fraction(value) for key, value in costs.items()}
        require(result["cost_allocation_realizability"]["actual_allocation"]["lossless"] is True,
                "both actual allocations lossless")
        components, parsed_times, cost, _, _, _ = normalize_query(
            query_a if costs is costs_a else query_b)
        _check_exact_allocation(list(components), parsed_times, cost, Fraction(2), normalized)
    require(result_a["cost_allocation_realizability"]["unique_lossless_allocation"] is False,
            "nonunique interior allocation")
    require(result_a["cost_allocation_realizability"]["actual_allocation"]["equals_explicit_allocation"] is True,
            "extreme allocation identified")
    require(result_b["cost_allocation_realizability"]["actual_allocation"]["equals_explicit_allocation"] is False,
            "full support differs from extreme allocation")
    unique_query = calibrated_query(constant_specification(("a", "b")), {"a": 1, "b": 3}, 2)
    unique_result = analyze_target(unique_query)
    require(unique_result["cost_allocation_realizability"]["unique_lossless_allocation"] is True,
            "two-component unique contrast")
    sign_rows = []
    for name, actual_costs, expected_residual in (
            ("actual_negative_despite_existence", {"fast": 0, "middle": 0, "slow": 2}, "-1/3"),
            ("actual_positive_despite_existence", {"fast": 2, "middle": 0, "slow": 0}, "1")):
        sign_result = analyze_target(calibrated_query(specification, times, 2, actual_costs))
        sign_certificate = sign_result["cost_allocation_realizability"]
        require(sign_certificate["lossless_allocation_exists"] is True, name)
        require(sign_certificate["actual_allocation"]["lossless"] is False, name)
        require(sign_certificate["actual_allocation"]["residual"] == expected_residual, name)
        sign_rows.append({"name": name, "costs": actual_costs, "residual": expected_residual})
    rows = [
        {"name": "extreme_two_term", "costs": costs_a, "support_size": 2,
         "observables_sha256": sha256(canonical_bytes(observable_a))},
        {"name": "monotone_full_support", "costs": costs_b, "support_size": 3,
         "observables_sha256": sha256(canonical_bytes(observable_b))},
        {"name": "two_component_unique_contrast", "costs": {"a": "1/2", "b": "3/2"},
         "support_size": 2, "unique": True},
    ]
    rows = rows + sign_rows
    return {"rows": rows, "rows_sha256": _rows_digest(rows),
            "shared_observables": observable_a,
            "shared_observable_field_count": len(observable_a),
            "fixed_actual_sign_contrast_count": len(sign_rows),
            "cost_vector_recoverable_from_declared_observables": False,
            "support_recoverable_from_declared_observables": False,
            "other_observables_claimed_nonidentifying": False,
            "violation_count": 0}


def round115_exact_embedding_audit():
    specifications = [
        (("negative", 1, -1, ()),),
        (("negative", 2, "-1/2", (-1,)),),
        (("negative_deep", 3, -2, (0, -2, -1)),),
        (("negative_mixed", 5, -1, (-1, 2, -3)),),
        (("negative", 2, -1, ()), ("zero", 4, 0, ())),
        (("negative", 2, -1, (-1,)), ("decay", 4, 0, (1, -2))),
        (("negative", 2, -1, ()), ("positive", 4, 1, (-1, 2))),
        (("zero_grow", 2, 0, (-1, -2)),),
    ]
    queries = []
    for index, specification in enumerate(specifications):
        names = [row[0] for row in specification]
        common_times = {name: str(Fraction(index, 3)) for name in names}
        queries.append(calibrated_query(specification, common_times, index + 1))
        independent_times = {name: index + position + 1 for position, name in enumerate(names)}
        queries.append(calibrated_query(specification, independent_times, index + 1))
    rows = []
    for index, query in enumerate(queries):
        result = analyze_target(query)
        embedded = previous.analyze_target(to_previous_query(query))
        require(result["round115_scalarized_result"] == embedded, index)
        require(result["round115_result_exactly_embedded"] is True, index)
        permuted = analyze_target(permuted_query(query))
        require(canonical_bytes(permuted) == canonical_bytes(result), index)
        require(result["previous_witness_sha256"] == PREVIOUS_WITNESS_SHA256, index)
        rows.append({"index": index,
                     "scalarization_status": result["cost_allocation_realizability"]["scalarization_status"],
                     "allocation_status": result["cost_allocation_realizability"]["status"],
                     "round115_result_sha256": sha256(canonical_bytes(embedded)),
                     "full_output_sha256": sha256(canonical_bytes(result))})
    require(len(rows) == 16, "embedding count")
    return {"rows": rows, "rows_sha256": _rows_digest(rows),
            "counts": {"round115_full_result_exact_count": len(rows),
                       "permutation_check_count": len(rows)},
            "previous_witness_sha256": PREVIOUS_WITNESS_SHA256,
            "round115_result_modified": False, "violation_count": 0}


def finite_target_semantics_audit():
    queries = [
        sample_query(),
        calibrated_query(constant_specification(("a", "b")), {"a": 1, "b": 3}, 2),
        calibrated_query(constant_specification(("a", "b")), {"a": 0, "b": 3}, 2),
        calibrated_query(constant_specification(("a", "b", "c")), {"a": 0, "b": 2, "c": 4}, 2),
        calibrated_query(constant_specification(("a", "b", "c")), {"a": 0, "b": 2, "c": 5}, 21),
        calibrated_query((("a", 1, 1, ()), ("b", 1, -1, ())), {"a": 1, "b": 3}, 2),
        calibrated_query((("a", 1, 1, ()), ("b", 1, -1, ()), ("c", 1, 0, ())),
                         {"a": 0, "b": 2, "c": 5}, 2),
        calibrated_query((("deep", 3, -1, (-1, -2)),), {"deep": 2}, 3),
    ]
    rows, checks = [], 0
    for index, query in enumerate(queries):
        result = analyze_target(query)
        certificate = result["cost_allocation_realizability"]
        require(result["schema"] == OUTPUT_SCHEMA and result["claim_ids"] == CLAIM_IDS, index)
        require(result["finite_query_infers_sequence_limit"] is False and
                result["finite_stage_or_grid_limit_inference_used"] is False, index)
        require(result["numeric_root_finding_used"] is False and result["solver_used"] is False, index)
        require(result["cost_allocation_changes_total_cost_envelope_scalar_time_or_recovery_modulus"] is False,
                index)
        require(result["zero_residual_existence_implies_universal_all_cost_transfer_claimed"] is False, index)
        require(result["cost_allocation_identifiable_from_declared_observables_claimed"] is False, index)
        require(certificate["fixed_actual_cost_and_existential_allocation_are_distinct"] is True, index)
        require(certificate["general_symbolic_inverse_numerically_evaluated"] is False, index)
        checks += 8
        require(canonical_bytes(analyze_target(permuted_query(query))) == canonical_bytes(result), index)
        rows.append({"index": index, "status": certificate["status"],
                     "exists": certificate["lossless_allocation_exists"],
                     "unique": certificate["unique_lossless_allocation"],
                     "output_sha256": sha256(canonical_bytes(result))})
    return {"rows": rows, "rows_sha256": _rows_digest(rows),
            "counts": {"finite_query_count": len(rows), "semantic_field_check_count": checks,
                       "permutation_check_count": len(rows)},
            "violation_count": 0, "finite_examples_replace_general_proof": False}


def failure_classification_audit():
    preserved = ["duplicate JSON keys", "nonfinite JSON constants", "floats and decimal text",
                 "nonpositive amplitudes", "negative independent time or cost", "incomplete time or cost coverage",
                 "component costs not summing to total cost", "nonfinite component lists"]
    refined = ["sharp finite raw-time-modulus interval on the fixed-total-cost simplex",
               "zero-time components forced to zero cost in every finite positive-cost allocation",
               "zero-residual existence iff the common reciprocal lies in the reciprocal convex hull",
               "all-positive noncommon strict interior and zero-time minimum-positive boundary",
               "exact or symbolic two-term allocation without numerical inversion",
               "all-nonpositive monotone full-support cost-time proportional allocation",
               "lossless allocation uniqueness by time levels and positive-time component count",
               "cost vector and support nonidentifiability from the declared shared observables"]
    forbidden = ["numerical root finding for H^(-1)(F)", "solver-derived allocations or candidates",
                 "reading the saved target to infer formulas", "using a finite grid as a general proof",
                 "dropping H_j(1) factors from deep negative powers",
                 "treating a symbolic inverse as a numerically evaluated scalar time",
                 "assigning positive cost to a zero-time component in a finite allocation",
                 "inferring allocation existence from one fixed actual cost allocation",
                 "inferring universal all-cost transfer from existential zero-residual allocation",
                 "claiming every lossless allocation is unique",
                 "extending the full-support q_0 formula to zero times without the feasibility condition",
                 "identifying cost vectors or supports from the declared shared observables",
                 "treating dual-route closure PASS as a substitute for mathematical proof",
                 "overwriting round112 round113 round114 or round115 witnesses reports or claims"]
    return {"preserved": preserved, "requires_cost_allocation_proof": refined,
            "forbidden_or_failed_steps": forbidden,
            "counts": {"preserved_category_count": len(preserved), "refined_category_count": len(refined),
                       "forbidden_step_count": len(forbidden)},
            "violation_count": 0, "finite_examples_replace_general_proof": False}


def external_examples():
    specifications = [
        (("negative", 1, -1, ()),),
        (("negative", 2, "-1/2", (-1,)),),
        (("negative_deep", 3, -2, (0, -2, -1)),),
        (("negative_mixed", 5, -1, (-1, 2, -3)),),
        (("negative", 2, -1, ()), ("zero", 4, 0, ())),
        (("negative", 2, -1, (-1,)), ("decay", 4, 0, (1, -2))),
        (("negative", 2, -1, ()), ("positive", 4, 1, (-1, 2))),
        (("negative", 2, -1, ()), ("zero_grow", 3, 0, (-1, -2)), ("positive", 4, 2, (1,))),
        (("zero", 1, 0, ()),),
        (("zero_grow", 2, 0, (-1, -2)),),
        (("zero_decay", 2, 0, (0, 1, -3)),),
        (("a", 2, 1, (-1, 2, -1)), ("b", 4, 1, (-1, 2, -1))),
    ]
    rows, checks = [], 0
    for index, specification in enumerate(specifications):
        names = [row[0] for row in specification]
        times = {name: index + 2 * position for position, name in enumerate(names)}
        query = calibrated_query(specification, times, index)
        result = analyze_target(query)
        base = result["round115_scalarized_result"]
        certificate = result["cost_allocation_realizability"]
        require(base["calibration_certificate"]["classification"] == "calibrated", index)
        require(base["canonical_common_time"]["numeric_inverse_or_root_finding_used"] is False, index)
        require(base["asymptotic_transfer"]["numeric_root_finding_used"] is False, index)
        require(result["finite_stage_or_grid_limit_inference_used"] is False, index)
        require(result["cost_allocation_changes_total_cost_envelope_scalar_time_or_recovery_modulus"] is False,
                index)
        require(certificate["numeric_root_finding_used"] is False and certificate["solver_used"] is False, index)
        require(certificate["lossless_allocation_exists"] in (True, False, None), index)
        require(certificate["fixed_actual_cost_and_existential_allocation_are_distinct"] is True, index)
        checks += 8
        require(canonical_bytes(analyze_target(permuted_query(query))) == canonical_bytes(result), index)
        checks += 1
        rows.append({"index": index, "regime": base["unified_regime"],
                     "scalarization_status": base["canonical_common_time"]["status"],
                     "allocation_status": certificate["status"],
                     "exists": certificate["lossless_allocation_exists"],
                     "unique": certificate["unique_lossless_allocation"],
                     "output_sha256": sha256(canonical_bytes(result))})
    return {"rows": rows, "rows_sha256": _rows_digest(rows),
            "counts": {"external_example_count": len(rows), "permutation_check_count": len(rows),
                       "semantic_field_check_count": checks},
            "violation_count": 0, "finite_examples_replace_general_proof": False}


_MISSING = object()


def alter(query, path, value=_MISSING, delete=False):
    result = copy.deepcopy(query)
    target = result
    for key in path[:-1]:
        target = target[key]
    if delete:
        del target[path[-1]]
    else:
        target[path[-1]] = value
    return result


def invalid_input_audit():
    sample = sample_query()
    power_sample = copy.deepcopy(sample)
    power_sample["components"][0]["log_powers"] = [-1]
    cases = []

    def add(name, value):
        cases.append((name, value))

    add("query_null", None)
    add("query_list", [])
    for key in ("schema", "components", "times", "cost", "component_costs", "candidate_modulus"):
        add("missing_" + key, alter(sample, (key,), delete=True))
    add("extra_query_field", alter(sample, ("extra",), 1))
    add("wrong_schema", alter(sample, ("schema",), previous.INPUT_SCHEMA))
    add("schema_int", alter(sample, ("schema",), 1))
    add("components_object", alter(sample, ("components",), {}))
    add("components_empty", alter(sample, ("components",), []))
    add("components_string", alter(sample, ("components",), "x"))
    add("component_null", alter(sample, ("components", 0), None))
    for key in ("component", "amplitude", "order", "log_powers"):
        add("missing_component_" + key, alter(sample, ("components", 0, key), delete=True))
    add("extra_component_field", alter(sample, ("components", 0, "extra"), 1))
    add("component_empty", alter(sample, ("components", 0, "component"), ""))
    add("component_int", alter(sample, ("components", 0, "component"), 1))
    duplicate = copy.deepcopy(sample)
    duplicate["components"][1]["component"] = duplicate["components"][0]["component"]
    add("duplicate_component", duplicate)
    for key in ("amplitude", "order"):
        for tag, value in (("null", None), ("bool", True), ("float", 1.0), ("list", []),
                           ("decimal", "0.5"), ("empty", ""), ("space", " 1"),
                           ("leading_zero", "01"), ("nan", "NaN")):
            add(key + "_" + tag, alter(sample, ("components", 0, key), value))
    for tag, value in (("zero", 0), ("negative", -1), ("negative_text", "-1/2")):
        add("amplitude_" + tag, alter(sample, ("components", 0, "amplitude"), value))
    for tag, value in (("double_sign", "--1"), ("mixed_sign", "+-1"), ("internal_space", "- 1"),
                       ("negative_leading_zero", "-01"), ("slash_zero", "1/0")):
        add("order_" + tag, alter(sample, ("components", 0, "order"), value))
    add("component_powers_object", alter(sample, ("components", 0, "log_powers"), {}))
    add("component_powers_string", alter(sample, ("components", 0, "log_powers"), "1"))
    for tag, value in (("null", None), ("bool", False), ("float", 0.0), ("list", []),
                       ("decimal", "-0.5"), ("empty", ""), ("slash_zero", "1/0")):
        add("component_power_" + tag, alter(power_sample, ("components", 0, "log_powers", 0), value))
    for tag, value in (("null", None), ("object", {}), ("string", "x"), ("empty", [])):
        add("times_" + tag, alter(sample, ("times",), value))
    add("time_row_null", alter(sample, ("times", 0), None))
    for key in ("component", "time"):
        add("missing_time_" + key, alter(sample, ("times", 0, key), delete=True))
    add("extra_time_field", alter(sample, ("times", 0, "extra"), 1))
    add("time_component_unknown", alter(sample, ("times", 0, "component"), "unknown"))
    duplicate_time = copy.deepcopy(sample)
    duplicate_time["times"][1]["component"] = duplicate_time["times"][0]["component"]
    add("time_component_duplicate", duplicate_time)
    missing_time = copy.deepcopy(sample)
    missing_time["times"].pop()
    add("time_coverage_incomplete", missing_time)
    for tag, value in (("null", None), ("bool", True), ("float", 0.0), ("negative", -1),
                       ("negative_text", "-1/2"), ("decimal", "0.5"), ("list", []),
                       ("empty", ""), ("space", " 1"), ("leading_zero", "01"), ("slash_zero", "1/0")):
        add("time_" + tag, alter(sample, ("times", 0, "time"), value))
    for tag, value in (("null", None), ("bool", True), ("float", 0.0), ("negative", -1),
                       ("negative_text", "-1/2"), ("decimal", "0.5"), ("list", [])):
        add("cost_" + tag, alter(sample, ("cost",), value))
    for tag, value in (("object", {}), ("string", "x"), ("empty", [])):
        add("component_costs_" + tag, alter(sample, ("component_costs",), value))
    add("component_cost_row_null", alter(sample, ("component_costs", 0), None))
    for key in ("component", "cost"):
        add("missing_component_cost_" + key, alter(sample, ("component_costs", 0, key), delete=True))
    add("extra_component_cost_field", alter(sample, ("component_costs", 0, "extra"), 1))
    add("component_cost_unknown", alter(sample, ("component_costs", 0, "component"), "unknown"))
    duplicate_cost = copy.deepcopy(sample)
    duplicate_cost["component_costs"][1]["component"] = duplicate_cost["component_costs"][0]["component"]
    add("component_cost_duplicate", duplicate_cost)
    missing_cost = copy.deepcopy(sample)
    missing_cost["component_costs"].pop()
    add("component_cost_coverage_incomplete", missing_cost)
    add("component_cost_sum_mismatch", alter(sample, ("component_costs", 0, "cost"), 2))
    for tag, value in (("null", None), ("bool", True), ("float", 0.0), ("negative", -1),
                       ("negative_text", "-1/2"), ("decimal", "0.5"), ("list", []),
                       ("empty", ""), ("leading_zero", "01"), ("slash_zero", "1/0")):
        add("component_cost_" + tag, alter(sample, ("component_costs", 0, "cost"), value))
    add("candidate_null", alter(sample, ("candidate_modulus",), None))
    for key in ("cost_exponent", "log_powers"):
        add("missing_candidate_" + key, alter(sample, ("candidate_modulus", key), delete=True))
    add("extra_candidate_field", alter(sample, ("candidate_modulus", "extra"), 1))
    for tag, value in (("zero", 0), ("negative", -1), ("null", None), ("bool", True),
                       ("float", 1.0), ("decimal", "1.0"), ("empty", "")):
        add("candidate_delta_" + tag, alter(sample, ("candidate_modulus", "cost_exponent"), value))
    add("candidate_powers_object", alter(sample, ("candidate_modulus", "log_powers"), {}))
    for tag, value in (("null", None), ("bool", True), ("float", 0.0),
                       ("decimal", "0.5"), ("list", []), ("slash_zero", "1/0")):
        add("candidate_power_" + tag, alter(sample, ("candidate_modulus", "log_powers"), [value]))
    rows = []
    for name, query in cases:
        try:
            analyze_target(query)
        except (ValueError, KeyError, IndexError, TypeError):
            rows.append({"name": name, "rejected": True})
        else:
            rows.append({"name": name, "rejected": False})
    raw_cases = [
        ("invalid_utf8", b"\xff"), ("json_duplicate", b'{"schema":1,"schema":2}'),
        ("json_nan", b'{"x":NaN}'), ("json_infinity", b'{"x":Infinity}'),
        ("json_float", b'{"x":1.0}'), ("json_trailing", b'{}x'),
    ]
    for name, raw in raw_cases:
        try:
            analyze_input_bytes(raw)
        except (ValueError, UnicodeDecodeError, json.JSONDecodeError):
            rows.append({"name": name, "rejected": True})
        else:
            rows.append({"name": name, "rejected": False})
    require(all(row["rejected"] for row in rows), "all invalid inputs rejected")
    require(len(rows) == len({row["name"] for row in rows}), "unique invalid names")
    accepted_orders = []
    for value in (-1, "-1/2", 0, "2/3", "+1", "-0"):
        query = make_query(components=(("component", 1, value, ()),), times={"component": 1})
        result = analyze_target(query)["round115_scalarized_result"]
        accepted_orders.append({"input": str(value), "normalized": result["components"][0]["order"]})
    accepted_times = []
    for value in (0, "-0", "+0", "1/2", 2, "+3/2"):
        query = make_query(components=(("component", 1, 0, ()),), times={"component": value})
        result = analyze_target(query)["round115_scalarized_result"]
        accepted_times.append({"input": str(value), "normalized": result["components"][0]["independent_time"]})
    unspecified = alter(sample, ("component_costs",), None)
    require(analyze_target(unspecified)["round115_scalarized_result"]["independent_time_modulus"]["status"] ==
            "cost_allocation_not_specified", "optional component costs")
    return {"rows": rows, "rows_sha256": _rows_digest(rows), "invalid_case_count": len(rows),
            "all_invalid_cases_rejected": True, "violation_count": 0,
            "accepted_order_syntax": accepted_orders, "accepted_time_syntax": accepted_times,
            "zero_order_itself_rejected": False, "negative_order_rejected": False,
            "zero_time_itself_rejected": False, "component_costs_may_be_unspecified": True,
            "signed_powers_rejected": False, "float_and_decimal_text_rejected": True,
            "legacy_round115_schema_accepted_by_round116": False}


def build_audit():
    ranges = cost_range_and_existence_audit()
    allocations = explicit_allocation_uniqueness_audit()
    monotone = monotone_full_support_audit()
    nonidentifiability = cost_allocation_nonidentifiability_audit()
    embedding = round115_exact_embedding_audit()
    finite = finite_target_semantics_audit()
    failures = failure_classification_audit()
    external = external_examples()
    invalid = invalid_input_audit()
    sections = [ranges, allocations, monotone, nonidentifiability, embedding, finite,
                failures, external, invalid]
    violation_count = sum(section["violation_count"] for section in sections)
    sample = analyze_target(sample_query())
    certificate = sample["cost_allocation_realizability"]
    require(sample["schema"] == OUTPUT_SCHEMA and sample["claim_ids"] == CLAIM_IDS, "sample identity")
    require(sample["round115_scalarized_result"]["canonical_common_time"]["value"] == "2", "sample scalar time")
    require(certificate["lossless_allocation_exists"] is True and
            certificate["unique_lossless_allocation"] is False, "sample existence and uniqueness")
    require(certificate["actual_allocation"]["lossless"] is True and
            certificate["actual_allocation"]["equals_explicit_allocation"] is False, "sample actual allocation")
    require(certificate["monotone_full_support_allocation"]["exact_rational_costs_certified"] is True,
            "sample full support")
    require(ranges["counts"] == {"case_count": 12, "existence_yes": 9, "existence_no": 2,
                                 "existence_symbolic_undecided": 1}, "range counts")
    require(allocations["counts"]["allocation_case_count"] == 8, "allocation count")
    require(monotone["counts"]["full_support_case_count"] == 5, "monotone count")
    require(nonidentifiability["shared_observable_field_count"] == 8, "shared observable count")
    require(embedding["counts"] == {"round115_full_result_exact_count": 16,
                                    "permutation_check_count": 16}, "embedding counts")
    require(invalid["invalid_case_count"] == 132 and invalid["all_invalid_cases_rejected"] is True,
            "invalid count")
    return {"schema": AUDIT_SCHEMA, "branch": "branch01", "round": 116,
            "claim_ids": CLAIM_IDS, "previous_witness_sha256": PREVIOUS_WITNESS_SHA256,
            "sample_analysis": sample,
            "theorem_certificate": {
                "model": "fixed finite round115 component family, fixed independent nonnegative times and fixed total nonnegative cost C; component costs range over the nonnegative simplex sum c_alpha=C",
                "finite_range": "for C>0 and s>0, finite allocations vanish on zero-time components and T/C ranges exactly over the convex hull [1/t_max,1/t_min_positive], hence T ranges over [C/t_max,C/t_min_positive]",
                "existence": "zero residual is attainable iff C/s belongs to that interval; s<=t_max is automatic, so the only new obstruction is s<t_min_positive; all-positive noncommon inputs always satisfy strict min_time<s<max_time",
                "zero_time": "with zero times, positive cost at any zero-time component makes T infinite; if all times are zero, T=Theta=infinity and the round115 common-zero residual convention applies",
                "two_term": "for a<s<b, c_a=C*a*(b-s)/(s*(b-a)), c_b=C*b*(s-a)/(s*(b-a)), all other costs zero; the formulas prove sum c=C and sum c/t=C/s",
                "boundary": "if s=t_min_positive, every finite zero-residual allocation puts all cost on the fastest positive-time level",
                "monotone_full_support": "on the all-nonpositive monotone class with all times positive, c_alpha=C*q_0,alpha*t_alpha/(Q_0*s) is a full-support zero-residual allocation; deep H_j(1) factors remain in q_0",
                "uniqueness": "C=0 has only the zero allocation; common positive or common zero time permits every allocation; noncommon strict interior is unique iff exactly two positive-time components exist; the s=t_min_positive boundary is unique iff that fastest level contains exactly one component",
                "nonidentifiability": "three q_k=1 components with times (1,2,3), C=2 share F=9,s=2,R=2/3,T=Theta=1 under both costs (1/2,0,3/2) and (1/3,2/3,1), so the declared observables do not identify the cost vector or its support",
                "round115_relation": "the fixed-actual-cost Delta=0 criterion and universal-all-cost common-time criterion are preserved; this round answers the distinct existential allocation and uniqueness questions",
                "scope": "finite round115 all-real-order components, arbitrary nonnegative independent times and exact nonnegative cost simplices; symbolic general inverses are never numerically evaluated"},
            "cost_range_and_existence_audit": ranges,
            "explicit_allocation_uniqueness_audit": allocations,
            "monotone_full_support_audit": monotone,
            "cost_allocation_nonidentifiability_audit": nonidentifiability,
            "round115_exact_embedding_audit": embedding,
            "finite_target_semantics_audit": finite,
            "failure_classification_audit": failures, "external_examples": external,
            "invalid_input_audit": invalid,
            "migration_tiers": {"preserved": failures["preserved"],
                                "requires_cost_allocation_proof": failures["requires_cost_allocation_proof"],
                                "forbidden_or_failed_steps": failures["forbidden_or_failed_steps"]},
            "construction": {
                "main_uses_round115_for_the_entire_scalarized_core": True,
                "round115_result_embedded_without_modification": True,
                "candidate_uniqueness_audit_separately_named": True,
                "finite_target_audit_separately_named": True,
                "reads_saved_round115_target_for_formula": False, "reads_saved_round116_target": False,
                "solver_used": False, "numeric_root_finding_used": False,
                "numeric_minimization_used": False, "floating_point_used": False,
                "general_symbolic_inverse_numerically_evaluated": False,
                "round112_round113_round114_or_round115_write_witness_entry_called": False},
            "boundaries": {
                "finite_raw_time_modulus_interval_sharp_proved": True,
                "zero_time_positive_cost_forces_infinite_raw_modulus_proved": True,
                "zero_residual_allocation_existence_criterion_proved": True,
                "all_positive_noncommon_zero_residual_allocation_exists_proved": True,
                "zero_time_minimum_positive_boundary_classified": True,
                "two_term_exact_and_symbolic_allocation_proved": True,
                "monotone_full_support_allocation_proved": True,
                "deep_initial_factor_preserved_for_full_support_allocation": True,
                "lossless_allocation_uniqueness_classified": True,
                "cost_vector_and_support_nonidentifiability_proved": True,
                "round115_fixed_actual_cost_criterion_preserved": True,
                "round115_universal_all_cost_criterion_preserved": True,
                "round115_result_exactly_embedded": True,
                "round115_fixed_cost_theorem_claimed_as_first_discovery": False,
                "fixed_actual_cost_existential_and_universal_allocations_conflated": False,
                "zero_time_components_allowed_positive_cost_in_finite_allocation": False,
                "zero_time_full_support_formula_claimed_without_condition": False,
                "all_lossless_allocations_claimed_unique": False,
                "cost_allocation_identifiable_from_declared_observables_claimed": False,
                "symbolic_boundary_numerically_decided": False,
                "finite_grid_used_as_general_proof": False,
                "numeric_root_finding_minimization_or_solver_used": False,
                "dual_route_closure_interpreted_as_complete_mathematical_correctness": False,
                "infinite_component_families_covered": False, "infinite_depth_components_covered": False,
                "old_17_regions_projection_tower_or_fibers_covered": False,
                "round112_round113_round114_or_round115_witness_or_reports_overwritten": False,
                "round066_formal_objects_created": False,
                "round112_formal_objects_created": True, "round113_formal_objects_created": True,
                "round114_formal_objects_created": True, "round115_formal_objects_created": True,
                "round116_formal_objects_created": True, "round117_formal_objects_created": False,
                "NO_GIT_METADATA": "local commit not performed"},
            "violation_count": violation_count, "status": "PASS" if violation_count == 0 else "FAIL"}


def write_witness(audit=None):
    if audit is None:
        audit = build_audit()
    require(audit["status"] == "PASS" and audit["violation_count"] == 0, "audit must pass")
    with WITNESS.open("xb") as stream:
        stream.write(canonical_bytes(audit))


def main(argv=None):
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--audit", action="store_true")
    parser.add_argument("--verify", action="store_true")
    parser.add_argument("--replay-read-only", action="store_true")
    parser.add_argument("--analyze")
    parser.add_argument("--sample", action="store_true")
    parser.add_argument("--write-witness", action="store_true")
    args = parser.parse_args(argv)
    if args.analyze is not None:
        raw = sys.stdin.buffer.read() if args.analyze == "-" else Path(args.analyze).read_bytes()
        sys.stdout.buffer.write(canonical_bytes(analyze_input_bytes(raw)) + b"\n")
        return 0
    if args.sample:
        sys.stdout.buffer.write(canonical_bytes(sample_query()) + b"\n")
        return 0
    if args.verify or args.replay_read_only:
        saved = read_witness()
        sys.stdout.buffer.write(canonical_bytes(audit_payload(saved)) + b"\n")
        return 0
    audit = build_audit()
    if args.write_witness:
        write_witness(audit)
        sys.stdout.buffer.write(canonical_bytes({"status": "WROTE_ONCE", "path": path_label(WITNESS),
            "bytes": WITNESS.stat().st_size, "sha256": sha256(WITNESS.read_bytes())}) + b"\n")
    else:
        sys.stdout.buffer.write(canonical_bytes(audit if args.audit else audit_payload(audit)) + b"\n")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
