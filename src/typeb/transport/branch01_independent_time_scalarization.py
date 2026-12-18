"""Branch 01, round 115: unique common-time scalarization of arbitrary independent component times."""
from __future__ import annotations

import argparse
import copy
from fractions import Fraction
import hashlib
import json
from pathlib import Path
import sys

from typeb.transport import branch01_all_real_order_terminal_growth as previous

ROOT = Path(__file__).resolve().parents[3]
WITNESS = ROOT / "见证/运输/branch01-independent-time-scalarization.json"
INPUT_SCHEMA = "typeb.branch01.independent-time-scalarization-query.v1"
OUTPUT_SCHEMA = "typeb.branch01.independent-time-scalarization.result.v1"
AUDIT_SCHEMA = "typeb.branch01.independent-time-scalarization.audit.v1"
WITNESS_SCHEMA = AUDIT_SCHEMA
CLAIM_IDS = ["B01-T270", "B01-T271"]
PREVIOUS_WITNESS_SHA256 = "e19aa424ebda1a212a3326bb17880b6ed9c480ed1d5a7d534df83018b81a9f7a"

require = previous.require
canonical_bytes = previous.canonical_bytes
sha256 = previous.sha256
path_label = previous.path_label
parse_json = previous.parse_json
strict_object = previous.strict_object
read_witness = lambda: parse_json(WITNESS.read_bytes())
nonnegative_rational = previous.nonnegative_rational
positive_rational = previous.positive_rational
canonical_powers = previous.canonical_powers
vector_text = previous.vector_text


def audit_payload(audit):
    return {key: value for key, value in audit.items() if key != "status"}


def _rows_digest(rows):
    return sha256(canonical_bytes(rows))


def make_query(components=(("negative_deep", 3, -1, (-1, -2)),
                           ("zero", 2, 0, ()),
                           ("negative_fractional", 1, "-1/2", ())),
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
    return make_query(times={"negative_deep": 2, "zero": 5, "negative_fractional": 7},
                      component_costs={"negative_deep": 1, "zero": "1/2",
                                       "negative_fractional": "1/2"})


def previous_query(components, time=0, cost=0, delta=1, lam=()):
    return {"schema": previous.INPUT_SCHEMA,
            "components": [{"component": name, "amplitude": str(row["amplitude"]),
                            "order": str(row["order"]), "log_powers": vector_text(row["log_powers"])}
                           for name, row in components.items()],
            "time": str(time), "cost": str(cost),
            "candidate_modulus": {"cost_exponent": str(delta), "log_powers": vector_text(lam)}}


def normalize_query(query):
    strict_object(query, {"schema", "components", "times", "cost", "component_costs",
                          "candidate_modulus"}, "query")
    require(query["schema"] == INPUT_SCHEMA, "query schema")
    require(type(query["times"]) is list, "times")
    old_query = {"schema": previous.INPUT_SCHEMA, "components": copy.deepcopy(query["components"]),
                 "time": 0, "cost": query["cost"],
                 "candidate_modulus": copy.deepcopy(query["candidate_modulus"])}
    components, _, cost, delta, lam = previous.normalize_query(old_query)
    times = {}
    for row in query["times"]:
        strict_object(row, {"component", "time"}, "time row")
        name = row["component"]
        require(type(name) is str and name in components and name not in times, "time component")
        require(type(row["time"]) is int or type(row["time"]) is str, "external time syntax")
        times[name] = nonnegative_rational(row["time"], "component time")
    require(set(times) == set(components), "time coverage")
    raw_costs = query["component_costs"]
    if raw_costs is None:
        costs = None
    else:
        require(type(raw_costs) is list, "component costs")
        costs = {}
        for row in raw_costs:
            strict_object(row, {"component", "cost"}, "component cost row")
            name = row["component"]
            require(type(name) is str and name in components and name not in costs, "cost component")
            require(type(row["cost"]) is int or type(row["cost"]) is str, "external component cost syntax")
            costs[name] = nonnegative_rational(row["cost"], "component cost")
        require(set(costs) == set(components), "component cost coverage")
        require(sum(costs.values(), Fraction(0)) == cost, "component costs must sum to total cost")
    return components, {name: times[name] for name in sorted(times)}, cost, costs, delta, lam


def from_round114_query(query):
    components, time, cost, delta, lam = previous.normalize_query(query)
    return {"schema": INPUT_SCHEMA,
            "components": [{"component": name, "amplitude": str(row["amplitude"]),
                            "order": str(row["order"]), "log_powers": vector_text(row["log_powers"])}
                           for name, row in components.items()],
            "times": [{"component": name, "time": str(time)} for name in components],
            "cost": str(cost), "component_costs": None,
            "candidate_modulus": {"cost_exponent": str(delta), "log_powers": vector_text(lam)}}


def exact_monotone_class(components):
    return all(row["order"] <= 0 and all(power <= 0 for power in row["log_powers"])
               for row in components.values())


def _parenthesize(expression):
    return expression if expression == "1" else "(" + expression + ")"


def monotone_weighted_certificate(components, times):
    require(exact_monotone_class(components), "exact monotone class")
    rows = []
    rational = True
    q0_sum = Fraction(0)
    weighted_sum = Fraction(0)
    for name, row in components.items():
        initial = previous.initial_tail_certificate(row["amplitude"], row["log_powers"])
        expression = initial["expanded_expression"]
        q0 = Fraction(initial["exact_rational_value"]) if initial["exact_rational_certified"] else None
        rational = rational and q0 is not None
        if q0 is not None:
            q0_sum += q0
            weighted_sum += q0 * times[name]
        rows.append({"component": name, "order": str(row["order"]),
                     "log_powers": vector_text(row["log_powers"]),
                     "q_0": expression, "time": str(times[name]),
                     "q_0_exact_rational": None if q0 is None else str(q0),
                     "global_q_nondecreasing": True,
                     "exact_envelope": "G_alpha(t_alpha)=q_0,alpha*(1+t_alpha) for every t_alpha>=0",
                     "initial_tail_certificate": initial})
    q0_expressions = [row["q_0"] for row in rows]
    denominator = "+".join(q0_expressions)
    numerator = "+".join(f"{_parenthesize(row['q_0'])}*({row['time']})" for row in rows)
    expression = "(" + numerator + ")/(" + denominator + ")"
    value = weighted_sum / q0_sum if rational else None
    require(value is None or value >= 0, "weighted mean")
    envelope_expression = "(" + denominator + ")*(1+s)"
    envelope_value = None if value is None else str(q0_sum * (1 + value))
    return {"class": "nonpositive_order_and_all_nonpositive_log_powers",
            "components": rows, "Q_0": denominator,
            "Q_0_exact_rational": str(q0_sum) if rational else None,
            "weighted_numerator": numerator,
            "canonical_time_expression": expression,
            "canonical_time_exact_rational": None if value is None else str(value),
            "weighted_mean_definition": "s=(sum_alpha q_0,alpha*t_alpha)/(sum_alpha q_0,alpha)",
            "weights": [{"component": row["component"], "weight": f"q_0,{row['component']}/Q_0"}
                        for row in rows],
            "independent_envelope_exact_expression": envelope_expression,
            "independent_envelope_exact_rational": envelope_value,
            "all_time_ratio_identity": "R=C/(1+s)=Q_0*C/F exactly for every s>=0",
            "q_0_equals_amplitude_for_deep_negative_powers_claimed": False,
            "numeric_evaluation_used": False}


def scalarization_certificate(components, times):
    values = list(times.values())
    common = all(value == values[0] for value in values)
    monotone = exact_monotone_class(components)
    weighted = None
    if monotone:
        weighted = monotone_weighted_certificate(components, times)
    if common:
        status = "common_time_direct"
        value = values[0]
        expression = str(value)
    elif monotone:
        status = "exact_weighted_mean"
        value_text = weighted["canonical_time_exact_rational"]
        value = None if value_text is None else Fraction(value_text)
        expression = weighted["canonical_time_expression"]
    else:
        status = "symbolic_inverse"
        value = None
        expression = "H^(-1)(F)"
    return {"status": status, "value": None if value is None else str(value),
            "expression": expression,
            "H_definition": "H(s)=sum_alpha G_alpha(s), where G_alpha is the round114 all-real-order envelope",
            "identity": "H(s)=F=sum_alpha G_alpha(t_alpha)",
            "symbolic_inverse": "s=H^(-1)(F)",
            "existence": "each G_alpha is continuous strictly increasing and unbounded; F>=H(0), so H(s)=F has a solution",
            "uniqueness": "strict increase makes the solution unique",
            "continuity_proof": "on each bounded time interval, k=0 gives a finite bound, so only finitely many affine lines can attain the minimum",
            "strict_increase_proof": "if u<v and k_v attains G(v), then G(u)<=k_v+(1+u)q_k_v<G(v), because q_k_v>0",
            "unbounded_proof": "if G were bounded by M, only finitely many k<=M could matter, but each fixed positive-q_k affine line eventually exceeds M",
            "initial_range": "H maps [0,infinity) continuously and bijectively onto [H(0),infinity), with H(0)>0",
            "minimum_time_bound": str(min(values)), "maximum_time_bound": str(max(values)),
            "bounds": "min_alpha t_alpha<=s<=max_alpha t_alpha",
            "zero_equivalence": "s=0 iff every t_alpha=0",
            "infinity_equivalence": "for sequences, s_n->infinity iff max_alpha t_alpha,n->infinity iff F_n->infinity",
            "boundedness_equivalence": "s_n stays bounded iff every component-time sequence stays bounded",
            "exact_monotone_subclass": monotone,
            "weighted_mean_certificate": weighted,
            "round114_diagonal_embedding": common,
            "round102_positive_integer_algebraic_special_case_extended": True,
            "numeric_inverse_or_root_finding_used": False,
            "general_symbolic_inverse_numerically_evaluated": False}


def modulus_value(cost, scalarization, delta, lam, components, calibrated=False):
    value = scalarization["value"]
    if value is not None:
        if calibrated:
            signature = previous.unified_signature(components)
            return previous.recovery_modulus(cost, Fraction(value), signature["m"], signature["ell"])
        return previous.candidate_modulus(cost, Fraction(value), delta, lam)
    s = scalarization["expression"]
    if calibrated:
        signature = previous.unified_signature(components)
        delta, lam = signature["d"], signature["ell"]
    exponent_name = "ell_*j" if calibrated else "lambda_j"
    expression = (f"({cost})^({delta})*prod_(j=1)^{len(lam)} L_j(s)^({exponent_name})/(1+s); "
                  f"s={s}")
    return {"kind": "symbolic_exact", "value": expression, "canonical_time": s,
            "cost_exponent": str(delta), "log_powers": vector_text(lam),
            "canonicalization": "trailing zero log powers removed" if not calibrated else
                                "effective round114 parameters, with trailing zeros removed",
            "numeric_evaluation_used": False}


def _extended_local(cost, time):
    if cost == 0:
        return Fraction(0), "zero"
    if time == 0:
        return "infinity", "infinite_zero_time_positive_cost"
    return cost / time, "finite_positive"


def _extended_text(value):
    return value if value == "infinity" else str(value)


def independent_time_modulus(components, times, cost, costs, scalarization):
    common = scalarization["status"] == "common_time_direct"
    if costs is None:
        return {"status": "cost_allocation_not_specified", "local_terms": None,
                "independent_T": None, "common_Theta": None, "residual": None,
                "fixed_actual_cost_exact_transfer": None,
                "zero_cost_transfer_rule": "C=0 implies T=Theta=0",
                "universal_all_cost_exact_transfer": common,
                "universal_common_time_forcing_proof": "if s>0, unit costs at each component force 1/t_alpha=1/s; if s=0, H(s)=F and strict increase force all t_alpha=0"}
    local = []
    total = Fraction(0)
    infinite = False
    for name in components:
        value, status = _extended_local(costs[name], times[name])
        if value == "infinity":
            infinite = True
        else:
            total += value
        local.append({"component": name, "cost": str(costs[name]), "time": str(times[name]),
                      "local_c_over_t": _extended_text(value), "status": status})
    independent = "infinity" if infinite else total
    s_value = scalarization["value"]
    if cost == 0:
        common_value = Fraction(0)
    elif s_value is not None and Fraction(s_value) == 0:
        common_value = "infinity"
    elif s_value is not None:
        common_value = cost / Fraction(s_value)
    else:
        common_value = None
    if independent == "infinity" and common_value == "infinity":
        residual = Fraction(0)
        residual_status = "zero_both_infinite"
    elif independent == "infinity" and common_value is not None:
        residual = "infinity"
        residual_status = "positive_infinite"
    elif common_value == "infinity":
        residual = "-infinity"
        residual_status = "negative_infinite"
    elif common_value is None:
        residual = None
        residual_status = "symbolic_delta_condition"
    else:
        residual = independent - common_value
        residual_status = "zero" if residual == 0 else ("positive" if residual > 0 else "negative")
    if cost == 0:
        exact = True
    elif residual is None:
        exact = "iff_Delta_equals_zero"
    else:
        exact = residual == 0
    return {"status": "evaluated" if common_value is not None else "symbolic",
            "local_terms": local, "independent_T": _extended_text(independent),
            "common_Theta": None if common_value is None else _extended_text(common_value),
            "common_Theta_symbolic": None if common_value is not None else f"{cost}/s",
            "residual": None if residual is None else _extended_text(residual),
            "residual_status": residual_status,
            "residual_definition": "Delta=T-Theta(C,s), with infinity-infinity at the common positive-cost zero-time singularity conventionally equal to zero",
            "fixed_actual_cost_exact_transfer": exact,
            "fixed_cost_transfer_rule": "C=0 transfers directly; for C>0 exact lossless transfer iff Delta=0",
            "universal_all_cost_exact_transfer": common,
            "universal_common_time_forcing_proof": "unit-cost tests force every positive component time to equal s; the zero scalar-time case forces all independent times to zero",
            "automatic_numeric_inverse_used": False}


def to_round114_scalarized_query(query):
    components, times, cost, costs, delta, lam = normalize_query(query)
    scalarization = scalarization_certificate(components, times)
    require(scalarization["value"] is not None,
            "only a common-time or rationally evaluated weighted-mean scalarization has a rational round114 input")
    return previous_query(components, Fraction(scalarization["value"]), cost, delta, lam)


def analyze_target(query):
    components, times, cost, costs, delta, lam = normalize_query(query)
    scalarization = scalarization_certificate(components, times)
    signature = previous.unified_signature(components)
    core = {
        "dominance_signature": previous.dominance_signature(components),
        "component_envelope_asymptotics": [
            dict(component=name, **previous.component_envelope_asymptotic(
                row["amplitude"], row["order"], row["log_powers"]))
            for name, row in components.items()],
        "asymptotic_transfer": previous.asymptotic_transfer(components),
        "calibration_certificate": previous.calibration_certificate(components, delta, lam),
        "embedding_certificate": previous.embedding_certificate(components, lam),
    }
    candidate = modulus_value(cost, scalarization, delta, lam, components, False)
    calibrated = modulus_value(cost, scalarization, delta, lam, components, True)
    if scalarization["value"] is not None:
        old = previous.analyze_target(previous_query(components, Fraction(scalarization["value"]), cost, delta, lam))
        for key, value in core.items():
            require(old[key] == value, "scalarized round114 core " + key)
        require(old["candidate_modulus_value"] == candidate and
                old["calibrated_modulus_value"] == calibrated, "scalarized modulus values")
    weighted = scalarization["weighted_mean_certificate"]
    if weighted is not None:
        envelope_expression = weighted["independent_envelope_exact_expression"]
        envelope_value = weighted["independent_envelope_exact_rational"]
    else:
        envelope_expression = "H(s)" if scalarization["value"] is not None else "F=H(s), s=H^(-1)(F)"
        envelope_value = None
    time_modulus = independent_time_modulus(components, times, cost, costs, scalarization)
    return {"schema": OUTPUT_SCHEMA, "claim_ids": CLAIM_IDS,
            "components": [{"component": name, "amplitude": str(row["amplitude"]),
                            "order": str(row["order"]), "log_powers": vector_text(row["log_powers"]),
                            "independent_time": str(times[name]),
                            "component_cost": None if costs is None else str(costs[name])}
                           for name, row in components.items()],
            "total_cost": str(cost), "time_regime": "common" if scalarization["round114_diagonal_embedding"] else "independent",
            "unified_regime": signature["regime"],
            **core,
            "candidate_modulus_value": candidate, "calibrated_modulus_value": calibrated,
            "canonical_common_time": scalarization,
            "independent_envelope": {"definition": "F=sum_alpha G_alpha(t_alpha)",
                                     "exact_expression": envelope_expression,
                                     "exact_rational_value": envelope_value,
                                     "H_identity": "F=H(s)"},
            "scalarized_transfer": {
                "canonical_variable": "s", "round114_substitution": "substitute t=s throughout the round114 transfer theorem",
                "calibrated_modulus": "R=C^d*prod_j L_j(s)^(ell_*j)/(1+s)",
                "asymptotic_identity": "if s_n->infinity, R_n^(1/d)~K*C_n/F_n",
                "arbitrary_sequence_zero_limit_rule": "C_n/F_n->0 iff R_n->0 after exact scalarization",
                "time_hypothesis_translation": "s_n->infinity iff max_alpha t_alpha,n->infinity",
                "candidate_uniqueness": "delta=d and canonical(lambda)=ell_* remain necessary and sufficient; the common-time diagonal realizes every scalar-time separation sequence",
                "pointwise_numeric_inverse_claimed": False,
                "old_17_regions_projection_tower_or_fibers_reproduced": False},
            "independent_time_modulus": time_modulus,
            "round114_common_time_exact_embedding": scalarization["round114_diagonal_embedding"],
            "round114_scalarized_core_exact_when_rational_s_is_available": scalarization["value"] is not None,
            "exact_weighted_mean_available": scalarization["exact_monotone_subclass"],
            "mathematical_parameter_scope": "every finite all-real-order component family from round114 and every finite vector of arbitrary nonnegative real component times; real costs and candidate parameters as in round114",
            "machine_exact_parameter_scope": "round114 exact rational component syntax; nonnegative exact rational component times and costs; explicit finite lists",
            "finite_query_infers_sequence_limit": False, "finite_stage_or_grid_limit_inference_used": False,
            "arbitrary_real_parameter_text_accepted": False, "floating_point_accepted": False,
            "numeric_root_finding_used": False, "numeric_minimization_used": False, "solver_used": False,
            "independent_component_times_added": True,
            "general_symbolic_inverse_numerically_evaluated": False,
            "raw_independent_time_vector_recoverable_from_envelope_and_value_modulus": False,
            "fixed_cost_transfer_and_universal_all_cost_transfer_conflated": False,
            "old_17_regions_projection_tower_or_fibers_reproduced": False}


def analyze_input_bytes(raw):
    require(type(raw) is bytes, "input bytes")
    return analyze_target(parse_json(raw))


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


def independent_time_scalarization_audit():
    cases = [
        ("common_general", (("negative", 5, -1, (-1, 2, -3)), ("positive", 2, 1, (1,))),
         (3, 3), "common_time_direct", "3", None),
        ("two_constants", (("left", 1, 0, ()), ("right", 1, 0, ())),
         (6, 0), "exact_weighted_mean", "3", "8"),
        ("three_constants", (("one", 1, 0, ()), ("two", 2, 0, ()), ("three", 3, 0, ())),
         (0, 2, 8), "exact_weighted_mean", "14/3", "34"),
        ("deep_weighted", (("negative_deep", 3, -1, (-1, -2)), ("zero", 2, 0, ())),
         (2, 5), "exact_weighted_mean", None, None),
        ("general_negative", (("negative", 5, -1, (-1, 2, -3)), ("positive", 2, 1, (1,))),
         (1, 4), "symbolic_inverse", None, None),
        ("zero_decay_positive", (("zero", 2, 0, (1, -2)), ("positive", 3, 2, (1,))),
         (1, 4), "symbolic_inverse", None, None),
        ("all_zero_general", (("negative", 5, -1, (-1, 2, -3)), ("zero", 2, 0, (1,))),
         (0, 0), "common_time_direct", "0", None),
        ("fractional_weighted", (("negative", 2, "-1/2", ()), ("zero", 3, 0, ())),
         ("1/2", "5/2"), "exact_weighted_mean", "17/10", "27/2"),
    ]
    rows = []
    for name, specification, time_values, status, expected_s, expected_f in cases:
        names = [row[0] for row in specification]
        query = make_query(components=specification, times=dict(zip(names, time_values)))
        result = analyze_target(query)
        certificate = result["canonical_common_time"]
        require(certificate["status"] == status, name)
        require(certificate["value"] == expected_s, (name, certificate["value"], expected_s))
        require(certificate["minimum_time_bound"] == str(min(Fraction(value) for value in time_values)), name)
        require(certificate["maximum_time_bound"] == str(max(Fraction(value) for value in time_values)), name)
        if expected_s is not None:
            require(Fraction(certificate["minimum_time_bound"]) <= Fraction(expected_s) <=
                    Fraction(certificate["maximum_time_bound"]), name + " bounds")
        require(result["independent_envelope"]["exact_rational_value"] == expected_f, name)
        require(certificate["numeric_inverse_or_root_finding_used"] is False, name)
        require(result["finite_query_infers_sequence_limit"] is False, name)
        if status == "common_time_direct":
            require(result["round114_common_time_exact_embedding"] is True, name)
        if name == "deep_weighted":
            weighted = certificate["weighted_mean_certificate"]
            require(weighted["components"][0]["q_0"] == "3*log(e+1)^2", name)
            require(weighted["canonical_time_exact_rational"] is None, name)
            require("3*log(e+1)^2" in weighted["canonical_time_expression"], name)
        rows.append({"name": name, "status": status, "canonical_time": certificate["value"],
                     "canonical_time_expression": certificate["expression"],
                     "envelope_exact_rational": expected_f,
                     "component_orders": [str(value[2]) for value in specification],
                     "result_sha256": sha256(canonical_bytes(result))})
    return {"rows": rows, "rows_sha256": _rows_digest(rows),
            "counts": {"scalarization_sample_count": 8},
            "violation_count": 0}


def fixed_cost_and_universal_sync_audit():
    constants = (("left", 1, 0, ()), ("right", 1, 0, ()))
    cases = [
        ("common_positive", (3, 3), (1, 1), 2, "2/3", "2/3", "0", True, True),
        ("infinite_residual", (6, 0), (1, 1), 2, "infinity", "2/3", "infinity", False, False),
        ("zero_residual_noncommon", (1, 3), ("1/2", "3/2"), 2, "1", "1", "0", True, False),
        ("negative_residual", (1, 3), (0, 2), 2, "2/3", "1", "-1/3", False, False),
        ("positive_residual", (1, 3), (1, 1), 2, "4/3", "1", "1/3", False, False),
        ("zero_cost_noncommon", (1, 3), (0, 0), 0, "0", "0", "0", True, False),
        ("unspecified_costs", (1, 3), None, 2, None, None, None, None, False),
        ("common_zero_positive_cost", (0, 0), (1, 1), 2, "infinity", "infinity", "0", True, True),
    ]
    rows = []
    for name, time_values, cost_values, total_cost, independent, common, residual, exact, universal in cases:
        times = dict(zip(("left", "right"), time_values))
        costs = None if cost_values is None else dict(zip(("left", "right"), cost_values))
        query = make_query(components=constants, times=times, cost=total_cost, component_costs=costs)
        result = analyze_target(query)
        row = result["independent_time_modulus"]
        require(row["independent_T"] == independent, name)
        require(row["common_Theta"] == common, name)
        require(row["residual"] == residual, name)
        require(row["fixed_actual_cost_exact_transfer"] is exact, name)
        require(row["universal_all_cost_exact_transfer"] is universal, name)
        require(result["canonical_common_time"]["numeric_inverse_or_root_finding_used"] is False, name)
        rows.append({"name": name, "times": list(map(str, time_values)),
                     "costs": None if cost_values is None else list(map(str, cost_values)),
                     "canonical_s": result["canonical_common_time"]["value"],
                     "independent_T": independent, "common_Theta": common,
                     "residual": residual, "fixed_exact": exact, "universal_exact": universal})
    first, second = rows[0], rows[1]
    require(first["canonical_s"] == second["canonical_s"] == "3", "nonidentifiability canonical time")
    nonident = nonidentifiability_certificate()
    return {"rows": rows, "rows_sha256": _rows_digest(rows),
            "counts": {"synchronization_case_count": 8, "fixed_exact_yes_count": 4,
                       "fixed_exact_no_count": 3, "cost_unspecified_count": 1,
                       "universal_exact_yes_count": 2},
            "nonidentifiability": nonident,
            "violation_count": 0, "fixed_cost_yes_implies_universal_all_cost": False,
            "zero_cost_transfer_implies_universal_all_cost": False}


def nonidentifiability_certificate():
    components = (("left", 1, 0, ()), ("right", 1, 0, ()))
    costs = {"left": 1, "right": 1}
    left = make_query(components=components, times={"left": 6, "right": 0},
                      cost=2, component_costs=costs)
    right = make_query(components=components, times={"left": 3, "right": 3},
                       cost=2, component_costs=costs)
    a, b = analyze_target(left), analyze_target(right)
    for key in ("dominance_signature", "component_envelope_asymptotics", "asymptotic_transfer",
                "candidate_modulus_value", "calibrated_modulus_value", "calibration_certificate"):
        require(a[key] == b[key], "nonidentifiability core " + key)
    require(a["independent_envelope"]["exact_rational_value"] ==
            b["independent_envelope"]["exact_rational_value"] == "8", "shared envelope")
    require(a["canonical_common_time"]["value"] == b["canonical_common_time"]["value"] == "3",
            "shared scalar time")
    require(a["calibrated_modulus_value"] == b["calibrated_modulus_value"] ==
            {"kind": "rational", "value": "1/2"}, "shared recovery value")
    require(a["independent_time_modulus"]["independent_T"] == "infinity" and
            b["independent_time_modulus"]["independent_T"] == "2/3", "different raw time moduli")
    require(a["independent_time_modulus"]["universal_all_cost_exact_transfer"] is False and
            b["independent_time_modulus"]["universal_all_cost_exact_transfer"] is True,
            "different universal synchronization semantics")
    return {"time_vectors": [{"left": "6", "right": "0"}, {"left": "3", "right": "3"}],
            "component_costs": {"left": "1", "right": "1"}, "shared_total_cost": "2",
            "shared_exact_envelope": "8", "shared_canonical_common_time": "3",
            "shared_calibrated_recovery_modulus": "1/2",
            "independent_time_moduli": ["infinity", "2/3"],
            "raw_time_vector_recoverable": False, "raw_time_modulus_recoverable": False,
            "universal_synchronization_flag_recoverable_from_shared_value_observables": False,
            "scope": "only the declared total cost, exact envelope, canonical scalar time and scalarized value recovery fields",
            "complete_input_vectors_claimed_identical": False,
            "other_observables_claimed_nonidentifying": False}



def scalarized_recovery_and_transfer_audit():
    families = [
        ("terminal_linear", (("negative", 2, -1, (-1, -2)), ("zero", 3, 0, ())), (2, 5)),
        ("all_real_mixed", (("negative", 5, "-1/2", (-1, 2, -3)),
                            ("zero", 2, 0, ()), ("positive", 7, 2, (1,))), (1, 4, 4)),
        ("zero_decaying", (("a", 2, 0, (1, -2)), ("b", 4, 0, (1, -2))), (3, 3)),
        ("positive_signed", (("a", 1, 1, (-1, 2, -3)),), (4,)),
    ]
    rows, wrong_rows, phase_rows = [], [], []
    for name, specification, time_values in families:
        components = _components(specification)
        signature = previous.unified_signature(components)
        d, ell = signature["d"], signature["ell"]
        names = [row[0] for row in specification]
        good_query = make_query(components=specification, times=dict(zip(names, time_values)),
                                cost=2, cost_exponent=str(d), candidate_log_powers=vector_text(ell))
        good = analyze_target(good_query)
        require(good["calibration_certificate"]["is_universal_zero_limit_certificate"] is True, name)
        require(good["scalarized_transfer"]["canonical_variable"] == "s", name)
        require(good["scalarized_transfer"]["pointwise_numeric_inverse_claimed"] is False, name)
        require(good["finite_query_infers_sequence_limit"] is False, name)
        scalar = good["canonical_common_time"]
        if scalar["value"] is not None:
            old = previous.analyze_target(previous_query(components, Fraction(scalar["value"]), 2, d, ell))
            require(old["candidate_modulus_value"] == good["candidate_modulus_value"], name)
            require(old["calibrated_modulus_value"] == good["calibrated_modulus_value"], name)
        else:
            require(good["candidate_modulus_value"]["kind"] == "symbolic_exact", name)
            require(good["calibrated_modulus_value"]["kind"] == "symbolic_exact", name)
            require(good["calibrated_modulus_value"]["log_powers"] == vector_text(ell), name)
        wrong = [(d / 2, ell), (d * 2, ell)]
        if ell:
            smaller, larger = list(ell), list(ell)
            smaller[0] -= 1
            larger[0] += 1
            wrong.extend([(d, tuple(smaller)), (d, tuple(larger))])
        else:
            wrong.extend([(d, (-1,)), (d, (1,)), (d, (0, 0, -1))])
        for delta, lam in wrong:
            query = make_query(components=specification, times=dict(zip(names, time_values)),
                               cost=2, cost_exponent=str(delta), candidate_log_powers=vector_text(lam))
            result = analyze_target(query)
            certificate = result["calibration_certificate"]
            require(certificate["is_universal_zero_limit_certificate"] is False, (name, delta, lam))
            family = certificate["explicit_separation_family"]
            require(family is not None, (name, delta, lam))
            wrong_rows.append({
                "family": name, "delta": str(delta), "lambda": vector_text(lam),
                "classification": certificate["classification"],
                "scalar_separation_family": family,
                "independent_time_diagonal_lift": {
                    "times": "t_alpha,n=s_n for every component alpha",
                    "identity": "F_n=H(s_n), so the round114 scalar separation sequence is realized exactly",
                    "new_separation_family_needed": False,
                    "numeric_inverse_used": False,
                },
            })
        for rho in (0, 1, "infinity"):
            transfer = previous.transfer_limit(components, rho)
            expected_phase = "zero" if rho == 0 else ("infinity" if rho == "infinity" else "finite_positive")
            require(transfer["actual_limit_phase"] == expected_phase, (name, rho))
            phase_rows.append({"family": name, "scalar_recovery_limit": str(rho),
                               "actual_cost_over_envelope_phase": transfer["actual_limit_phase"],
                               "independent_time_hypothesis": "max_alpha t_alpha,n->infinity",
                               "scalar_time_hypothesis": "s_n->infinity"})
        rows.append({"family": name, "scalarization_status": scalar["status"],
                     "canonical_time": scalar["value"], "effective_delta": str(d),
                     "effective_log_powers": vector_text(ell), "wrong_parameter_count": len(wrong),
                     "result_sha256": sha256(canonical_bytes(good))})
    ratio_rows = []
    constants = (("left", 1, 0, ()), ("right", 1, 0, ()))
    query = make_query(components=constants, times={"left": 6, "right": 0}, cost=2)
    result = analyze_target(query)
    require(result["calibrated_modulus_value"] == {"kind": "rational", "value": "1/2"}, "all-time ratio")
    ratio_rows.append({"family": "two_constants", "F": "8", "Q_0": "2", "C": "2",
                       "R": "1/2", "Q_0*C/F": "1/2", "exact_for_this_and_every_time": True})
    deep = (("negative_deep", 3, -1, (-1, -2)), ("zero", 2, 0, ()))
    query = make_query(components=deep, times={"negative_deep": 2, "zero": 5}, cost=2)
    result = analyze_target(query)
    weighted = result["canonical_common_time"]["weighted_mean_certificate"]
    require(weighted["all_time_ratio_identity"] == "R=C/(1+s)=Q_0*C/F exactly for every s>=0",
            "symbolic all-time ratio")
    require(result["calibrated_modulus_value"]["kind"] == "symbolic_exact", "deep symbolic recovery")
    ratio_rows.append({"family": "deep_weighted", "F": weighted["independent_envelope_exact_expression"],
                       "Q_0": weighted["Q_0"], "C": "2", "R": result["calibrated_modulus_value"]["value"],
                       "identity": weighted["all_time_ratio_identity"], "numeric_inverse_used": False})
    return {"rows": rows, "rows_sha256": _rows_digest(rows),
            "wrong_parameter_rows": wrong_rows, "wrong_parameter_rows_sha256": _rows_digest(wrong_rows),
            "three_phase_rows": phase_rows, "three_phase_rows_sha256": _rows_digest(phase_rows),
            "all_time_ratio_rows": ratio_rows,
            "counts": {"recovery_family_count": len(rows), "calibrated_count": len(rows),
                       "wrong_parameter_count": len(wrong_rows), "three_phase_check_count": len(phase_rows),
                       "all_time_ratio_check_count": len(ratio_rows)},
            "arbitrary_sequence_zero_limit_iff_transferred": True,
            "three_phase_equivalence_transferred": True,
            "candidate_uniqueness_necessity_uses_common_time_diagonal": True,
            "finite_grid_used_as_general_proof": False, "violation_count": 0}


def round114_common_time_embedding_audit():
    specifications = [
        (("negative", 1, -1, ()),),
        (("negative", 2, "-1/2", (-1,)), ("zero", 3, 0, ())),
        (("negative_mixed", 5, -1, (-1, 2, -3)), ("positive", 2, 1, (1,))),
        (("zero", 1, 0, ()), ("grow", 2, 0, (-1, -2))),
        (("decay", 2, 0, (1, -2)), ("positive", 3, 2, (1,))),
        (("a", 2, 1, (-1, 2, -1)), ("b", 4, 1, (-1, 2, -1))),
        (("negative_deep", 3, -2, (0, -2, -1)),),
        (("zero_decay", 2, 0, (0, 1, -3)), ("positive", 1, 2, (5,))),
    ]
    exact_keys = ("dominance_signature", "component_envelope_asymptotics", "asymptotic_transfer",
                  "candidate_modulus_value", "calibrated_modulus_value", "calibration_certificate")
    rows = []
    for index, specification in enumerate(specifications):
        components = _components(specification)
        signature = previous.unified_signature(components)
        for tag, delta, lam in (("calibrated", signature["d"], signature["ell"]),
                                ("uncalibrated", signature["d"] * 2, signature["ell"])):
            old_query = previous.make_query(components=specification, time=index, cost=index + 1,
                                            cost_exponent=str(delta), candidate_log_powers=vector_text(lam))
            query = from_round114_query(old_query)
            result = analyze_target(query)
            old = previous.analyze_target(old_query)
            for key in exact_keys:
                require(result[key] == old[key], (index, tag, key))
            require(result["canonical_common_time"]["status"] == "common_time_direct", (index, tag))
            require(result["canonical_common_time"]["value"] == str(Fraction(index)), (index, tag))
            require(result["round114_common_time_exact_embedding"] is True, (index, tag))
            require(canonical_bytes(analyze_target(permuted_query(query))) == canonical_bytes(result),
                    (index, tag, "permutation"))
            rows.append({"sample": index, "candidate": tag, "time": str(Fraction(index)),
                         "cost": str(Fraction(index + 1)), "exact_field_count": len(exact_keys),
                         "regime": result["unified_regime"], "permutation_exact": True,
                         "old_output_sha256": sha256(canonical_bytes(old)),
                         "new_output_sha256": sha256(canonical_bytes(result))})
    return {"rows": rows, "rows_sha256": _rows_digest(rows),
            "exact_fields": list(exact_keys),
            "counts": {"round114_common_time_query_count": len(rows),
                       "exact_field_check_count": len(rows) * len(exact_keys),
                       "permutation_check_count": len(rows)},
            "round102_special_case_not_claimed_as_new": True,
            "extension": "round102 positive integer algebraic tails are extended to every round114 real order and finite signed real log-power vector",
            "violation_count": 0}



def finite_target_semantics_audit():
    specifications = [
        (("negative", 1, -1, (-1,)), ("zero", 2, 0, ()), ("grow", 3, 0, (-1, -2))),
        (("negative", 1, "-1/2", ()),),
        (("negative", 2, -1, (-1, 2, -3)),),
        (("negative_deep", "5/2", "-3/2", (0, -2, -1)), ("positive", 1, 2, (3,))),
        (("zero", 2, 0, ()), ("grow", 3, 0, (-1,))),
        (("a", 2, 0, (1, -2)), ("b", 4, 0, (1, -2, 0))),
        (("a", 2, 1, (-1, 2, -1)),),
        (("zero_decay", 2, 0, (0, 1, -3)), ("positive", 1, 2, (5,))),
    ]
    rows, checks = [], 0
    for index, specification in enumerate(specifications):
        components = _components(specification)
        signature = previous.unified_signature(components)
        names = [row[0] for row in specification]
        if index % 3 == 0:
            time_values = [index] * len(names)
        elif index % 3 == 1:
            time_values = [index + position for position in range(len(names))]
        else:
            time_values = [index + 2 * position for position in range(len(names))]
        costs = None if index % 2 else {name: 1 for name in names}
        query = make_query(components=specification, times=dict(zip(names, time_values)),
                           cost=len(names) if costs is not None else index,
                           component_costs=costs, cost_exponent=str(signature["d"]),
                           candidate_log_powers=vector_text(signature["ell"]))
        result = analyze_target(query)
        require(result["unified_regime"] == signature["regime"], index)
        require(result["calibration_certificate"]["is_universal_zero_limit_certificate"] is True, index)
        require(result["finite_query_infers_sequence_limit"] is False and
                result["numeric_root_finding_used"] is False, index)
        require(result["independent_component_times_added"] is True and
                result["general_symbolic_inverse_numerically_evaluated"] is False, index)
        require(len(result["components"]) == len(components), index)
        require(result["fixed_cost_transfer_and_universal_all_cost_transfer_conflated"] is False, index)
        checks += 6
        require(canonical_bytes(analyze_target(permuted_query(query))) == canonical_bytes(result), index)
        checks += 1
        rows.append({"index": index, "regime": signature["regime"],
                     "scalarization_status": result["canonical_common_time"]["status"],
                     "canonical_time": result["canonical_common_time"]["value"],
                     "effective_delta": str(signature["d"]),
                     "effective_log_powers": vector_text(signature["ell"]),
                     "result": result})
    return {"rows": rows, "rows_sha256": _rows_digest(rows),
            "counts": {"finite_query_count": len(rows), "permutation_check_count": len(rows),
                       "semantic_field_check_count": checks},
            "violation_count": 0, "finite_query_infers_sequence_limit": False,
            "finite_stage_or_grid_limit_inference_used": False,
            "audit_name": "finite_target_semantics_audit; finite examples do not prove the independent-time theorem"}


def failure_classification_audit():
    preserved = ["duplicate JSON keys", "nonfinite JSON constants", "floats and decimal text",
                 "nonpositive amplitudes", "negative independent time or cost", "incomplete time or cost coverage",
                 "component costs not summing to total cost", "nonfinite component lists"]
    refined = ["continuity strict increase and unboundedness of every round114 component envelope",
               "unique common-time representative for every finite independent nonnegative time vector",
               "minimum-maximum scalar-time bounds and zero infinity boundedness equivalences",
               "exact initial-tail weighted mean on the all-nonpositive monotone subclass",
               "round114 recovery zero-limit and three-phase transfer after exact scalarization",
               "candidate uniqueness by lifting every scalar separation family to the common-time diagonal",
               "fixed-cost residual criterion separated from universal all-cost common-time forcing",
               "raw independent time vector and raw time modulus nonidentifiability"]
    forbidden = ["numerical root finding for H^(-1)(F)", "solver-derived candidates",
                 "reading the saved target to infer formulas", "using a finite grid as a general proof",
                 "dropping H_j(1) factors from deep negative powers",
                 "treating a symbolic inverse as a numerically evaluated scalar time",
                 "claiming that envelope scalarization automatically preserves the raw independent time modulus",
                 "inferring universal all-cost transfer from one fixed-cost zero residual",
                 "claiming that zero-cost transfer forces equal component times",
                 "identifying the raw independent time vector from the declared scalarized observables",
                 "presenting the round102 positive-integer special case as a new discovery",
                 "treating dual-route closure PASS as a substitute for mathematical proof",
                 "overwriting round112 round113 or round114 witnesses reports or claims",
                 "infinite component families or infinite log towers"]
    return {"preserved": preserved, "requires_independent_time_scalarization_proof": refined,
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
        components = _components(specification)
        signature = previous.unified_signature(components)
        names = [row[0] for row in specification]
        times = {name: index + 2 * position for position, name in enumerate(names)}
        query = make_query(components=specification, times=times, cost=index,
                           cost_exponent=str(signature["d"]),
                           candidate_log_powers=vector_text(signature["ell"]))
        result = analyze_target(query)
        require(result["calibration_certificate"]["classification"] == "calibrated", index)
        require(result["canonical_common_time"]["numeric_inverse_or_root_finding_used"] is False, index)
        require(result["asymptotic_transfer"]["numeric_root_finding_used"] is False, index)
        require(result["finite_stage_or_grid_limit_inference_used"] is False, index)
        require(result["raw_independent_time_vector_recoverable_from_envelope_and_value_modulus"] is False, index)
        require(result["independent_component_times_added"] is True, index)
        checks += 6
        require(canonical_bytes(analyze_target(permuted_query(query))) == canonical_bytes(result), index)
        checks += 1
        rows.append({"index": index, "regime": result["unified_regime"],
                     "scalarization_status": result["canonical_common_time"]["status"],
                     "canonical_time": result["canonical_common_time"]["value"],
                     "effective_log_powers": vector_text(signature["ell"]),
                     "constant_expression": result["asymptotic_transfer"]["constant_expression"],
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
        add("component_power_" + tag, alter(sample, ("components", 0, "log_powers", 0), value))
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
        query = make_query(components=(("component", 1, value, ()),))
        result = analyze_target(query)
        accepted_orders.append({"input": str(value), "normalized": result["components"][0]["order"]})
    accepted_times = []
    for value in (0, "-0", "+0", "1/2", 2, "+3/2"):
        query = make_query(components=(("component", 1, 0, ()),), times={"component": value})
        result = analyze_target(query)
        accepted_times.append({"input": str(value), "normalized": result["components"][0]["independent_time"]})
    unspecified = alter(sample, ("component_costs",), None)
    require(analyze_target(unspecified)["independent_time_modulus"]["status"] ==
            "cost_allocation_not_specified", "optional component costs")
    return {"rows": rows, "rows_sha256": _rows_digest(rows), "invalid_case_count": len(rows),
            "all_invalid_cases_rejected": True, "violation_count": 0,
            "accepted_order_syntax": accepted_orders, "accepted_time_syntax": accepted_times,
            "zero_order_itself_rejected": False, "negative_order_rejected": False,
            "zero_time_itself_rejected": False, "component_costs_may_be_unspecified": True,
            "signed_powers_rejected": False, "float_and_decimal_text_rejected": True,
            "legacy_round114_schema_accepted_by_round115": False}



def build_audit():
    scalarization = independent_time_scalarization_audit()
    synchronization = fixed_cost_and_universal_sync_audit()
    recovery = scalarized_recovery_and_transfer_audit()
    embedding = round114_common_time_embedding_audit()
    finite = finite_target_semantics_audit()
    failures = failure_classification_audit()
    external = external_examples()
    invalid = invalid_input_audit()
    sections = [scalarization, synchronization, recovery, embedding, finite, failures, external, invalid]
    violation_count = sum(section["violation_count"] for section in sections)
    sample = analyze_target(sample_query())
    require(sample["unified_regime"] == "all_real_negative_order_terminal_linear", "sample regime")
    require(sample["canonical_common_time"]["status"] == "exact_weighted_mean", "sample scalarization")
    require(sample["canonical_common_time"]["value"] is None and
            "3*log(e+1)^2" in sample["canonical_common_time"]["expression"], "sample symbolic weighted mean")
    require(sample["canonical_common_time"]["weighted_mean_certificate"]["Q_0"] ==
            "3*log(e+1)^2+1+2", "sample initial factors")
    require(sample["candidate_modulus_value"]["kind"] == "symbolic_exact" and
            sample["calibrated_modulus_value"]["kind"] == "symbolic_exact", "sample symbolic moduli")
    require(sample["independent_time_modulus"]["independent_T"] == "47/70" and
            sample["independent_time_modulus"]["fixed_actual_cost_exact_transfer"] ==
            "iff_Delta_equals_zero", "sample fixed-cost boundary")
    require(sample["independent_time_modulus"]["universal_all_cost_exact_transfer"] is False,
            "sample universal boundary")
    require(read_witness.__module__ == __name__, "local witness reader")
    return {"schema": AUDIT_SCHEMA, "round": 115, "branch": "01", "claim_ids": CLAIM_IDS,
            "previous_witness_sha256": PREVIOUS_WITNESS_SHA256,
            "construction": {"reads_saved_round115_target": False, "reads_saved_round114_target_for_formula": False,
                             "solver_used": False, "numeric_root_finding_used": False,
                             "numeric_minimization_used": False, "floating_point_used": False,
                             "independent_time_assumption_added": True,
                             "main_uses_round114_for_scalarized_common_time_core": True,
                             "general_symbolic_inverse_numerically_evaluated": False,
                             "candidate_uniqueness_audit_separately_named": True,
                             "finite_target_audit_separately_named": True,
                             "round112_round113_or_round114_write_witness_entry_called": False},
            "sample_analysis": sample,
            "theorem_certificate": {
                "model": "q_(c,a,ell,k)=c*(k+1)^(-a)*prod_j H_j(k+1)^(-ell_j); F(t_vector)=sum_alpha G_alpha(t_alpha), H(s)=sum_alpha G_alpha(s)",
                "envelope_properties": "every G_alpha is continuous, strictly increasing and unbounded on [0,infinity), with positive G_alpha(0)",
                "unique_scalarization": "F>=H(0), continuity gives existence and strict increase gives uniqueness of H(s)=F; equivalently s=H^(-1)(F)",
                "bounds_and_limits": "min t_alpha<=s<=max t_alpha; s=0 iff all t_alpha=0; s_n->infinity iff max t_alpha,n->infinity iff F_n->infinity; boundedness is also equivalent",
                "exact_monotone_subclass": "if every a_alpha<=0 and every ell_alpha,j<=0, then G_alpha=q_0,alpha*(1+t_alpha), q_0,alpha=c_alpha prod_jH_j(1)^(-ell_alpha,j), and s=sum q_0,alpha*t_alpha/sum q_0,alpha",
                "all_time_ratio": "on the same subclass F=Q_0(1+s), hence R=C/(1+s)=Q_0*C/F exactly for every time, with effective d=1 and empty ell_*",
                "recovery_transfer": "substitute t=s throughout round114: R=C^d prod_jL_j(s)^(ell_*j)/(1+s), and if s_n->infinity then R_n^(1/d)~K C_n/F_n",
                "candidate_uniqueness": "S_(delta,lambda) is a universal zero-limit certificate iff delta=d and canonical(lambda)=ell_*; the common-time diagonal realizes every round114 separation sequence",
                "fixed_cost_sync": "Delta=sum_alpha theta(c_alpha,t_alpha)-Theta(C,s); C=0 transfers directly, while for fixed C>0 lossless transfer iff Delta=0 under the extended-value convention",
                "universal_cost_sync": "lossless transfer for every component-cost allocation iff all component times are equal",
                "nonidentifiability": "times (6,0) and (3,3) with two q_k=1 components share C=2, F=8, s=3 and R=1/2 but have raw time moduli infinity and 2/3 and different universal-sync flags",
                "scope": "all finite round114 all-real-order component families and all finite vectors of arbitrary nonnegative real component times; machine syntax remains exact rational"},
            "independent_time_scalarization_audit": scalarization,
            "fixed_cost_and_universal_sync_audit": synchronization,
            "scalarized_recovery_and_transfer_audit": recovery,
            "round114_common_time_embedding_audit": embedding,
            "finite_target_semantics_audit": finite,
            "failure_classification_audit": failures, "external_examples": external,
            "invalid_input_audit": invalid,
            "migration_tiers": {"preserved": failures["preserved"],
                                "requires_independent_time_scalarization_proof": failures[
                                    "requires_independent_time_scalarization_proof"],
                                "forbidden_or_failed_steps": failures["forbidden_or_failed_steps"]},
            "boundaries": {
                "all_real_algebraic_orders_and_signed_real_log_powers_covered": True,
                "arbitrary_independent_nonnegative_component_times_covered": True,
                "machine_parameters_restricted_to_exact_rational_syntax": True,
                "every_component_envelope_continuous_strictly_increasing_unbounded_proved": True,
                "unique_common_time_scalarization_proved": True,
                "general_symbolic_inverse_numerically_evaluated": False,
                "minimum_maximum_time_bounds_proved": True,
                "zero_infinity_and_boundedness_equivalences_proved": True,
                "all_nonpositive_exact_weighted_mean_proved": True,
                "deep_initial_factor_preserved_for_weighted_mean": True,
                "all_nonpositive_q_0_equals_c_claimed": False,
                "all_time_exact_ratio_identity_on_monotone_subclass_proved": True,
                "round114_recovery_transfer_after_scalarization_proved": True,
                "arbitrary_sequence_zero_limit_iff_transferred": True,
                "arbitrary_sequence_three_phase_equivalence_transferred": True,
                "candidate_unique_calibration_after_scalarization_proved": True,
                "candidate_necessity_uses_common_time_diagonal": True,
                "round114_common_time_domain_exactly_embedded": True,
                "round102_positive_integer_special_case_claimed_as_first_discovery": False,
                "fixed_actual_cost_zero_residual_criterion_proved": True,
                "universal_all_cost_exact_transfer_iff_common_time_proved": True,
                "fixed_cost_transfer_implies_universal_all_cost_transfer_claimed": False,
                "zero_cost_transfer_implies_universal_all_cost_transfer_claimed": False,
                "raw_independent_time_vector_identifiable_from_declared_observables_claimed": False,
                "raw_independent_time_modulus_identifiable_from_declared_observables_claimed": False,
                "nonidentifiability_claimed_for_every_observable": False,
                "pointwise_actual_ratio_and_modulus_equality_outside_exact_subclass_claimed": False,
                "infinite_depth_components_covered": False, "infinite_component_families_covered": False,
                "finite_grid_used_as_general_proof": False,
                "numeric_root_finding_minimization_or_solver_used": False,
                "dual_route_closure_interpreted_as_complete_mathematical_correctness": False,
                "round112_round113_or_round114_witness_or_reports_overwritten": False,
                "round066_formal_objects_created": False,
                "round112_formal_objects_created": True, "round113_formal_objects_created": True,
                "round114_formal_objects_created": True, "round115_formal_objects_created": True,
                "round116_formal_objects_created": False,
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
