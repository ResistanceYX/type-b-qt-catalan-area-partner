"""Branch 01, round 096: closed interval certificates and joint-region filtering."""
from __future__ import annotations

import argparse
from collections import Counter
from fractions import Fraction
import hashlib
import itertools
import json
from pathlib import Path
import sys

from typeb.transport import branch01_recovery_limsup_joint_regions as previous

triples = previous.triples
base = previous.base
ROOT = Path(__file__).resolve().parents[3]
WITNESS = ROOT / "见证/运输/branch01-recovery-limsup-interval-regions.json"
INPUT_SCHEMA = "typeb.branch01.recovery-limsup-interval-regions-query.v1"
OUTPUT_SCHEMA = "typeb.branch01.recovery-limsup-interval-regions.result.v1"
AUDIT_SCHEMA = "typeb.branch01.recovery-limsup-interval-regions.audit.v1"
WITNESS_SCHEMA = AUDIT_SCHEMA
CLAIM_IDS = ["B01-T232", "B01-T233"]
PREVIOUS_WITNESS_SHA256 = "2e8e05ef12454d741c7059be66f9d10e6d4ccfd59089b0432455de90a0bec140"
PROPERTIES = previous.PROPERTIES
ORDERS = previous.ORDERS
PATTERN_KEYS = previous.PATTERN_KEYS
PATTERNS = previous.PATTERNS
CERTIFICATE_KINDS = previous.CERTIFICATE_KINDS
JOINT_CANDIDATES = previous.JOINT_CANDIDATES
PHASES = previous.PHASES

canonical_bytes = previous.canonical_bytes
sha256 = previous.sha256
require = previous.require
path_label = previous.path_label
parse_json = previous.parse_json
stage = base.stage


def read_witness():
    return json.loads(WITNESS.read_bytes().decode("utf-8"), object_pairs_hook=triples.no_duplicate_pairs,
                      parse_float=triples.reject_float, parse_constant=triples.reject_constant)


def audit_payload(audit):
    return {key: value for key, value in audit.items() if key != "status"}


def strict_object(value, fields, label):
    base.strict_object(value, fields, label)


def certificate(value=None):
    return None if value is None else str(value)


def closed_interval(lower, upper):
    return {"lower": str(lower), "upper": str(upper)}


def free_certificates():
    return {name: None for name in PROPERTIES}


def exact_certificates(a, r, tau):
    return {"A": certificate(a), "V": certificate(r), "T": certificate(tau)}


def from_previous_certificates(certificates):
    """Explicit adapter used for round-095 compatibility, not a relaxed input parser."""
    certificates = triples.normalize_certificates(certificates)
    return {name: certificate(certificates[name]["value"]) for name in PROPERTIES}


def extended_compare(left, right):
    if left == right:
        return 0
    if left == "infinity":
        return 1
    if right == "infinity":
        return -1
    left_value, right_value = Fraction(left), Fraction(right)
    return (left_value > right_value) - (left_value < right_value)


def normalize_interval(value, label="interval certificate"):
    if value is None:
        return {"lower": "0", "upper": "infinity"}
    if type(value) is not dict:
        normalized = triples.normalize_exact_value(value, label)
        require(normalized is not None, label)
        return {"lower": normalized, "upper": normalized}
    strict_object(value, {"lower", "upper"}, label)
    lower = triples.normalize_exact_value(value["lower"], label + " lower")
    upper = triples.normalize_exact_value(value["upper"], label + " upper")
    require(lower is not None and upper is not None, label + " endpoints must be exact")
    require(extended_compare(lower, upper) <= 0, label + " must be ordered")
    return {"lower": lower, "upper": upper}


def normalize_certificates(value):
    strict_object(value, set(PROPERTIES), "interval_certificates")
    return {name: normalize_interval(value[name], "interval certificate " + name) for name in PROPERTIES}


def normalize_candidate(value):
    return previous.normalize_candidate(value)


def make_query(stages=None, certificates=None, components=(("a", 1), ("b", 2)), level="1", candidate=None):
    return {
        "schema": INPUT_SCHEMA,
        "components": [{"component": name, "order": order} for name, order in components],
        "level": str(level),
        "stages": [] if stages is None else stages,
        "interval_certificates": free_certificates() if certificates is None else certificates,
        "candidate_limsup": candidate,
    }


def sample_query():
    old = base.sample_query()
    certificates = {
        "A": closed_interval("1", "infinity"),
        "V": closed_interval("1/2", "1"),
        "T": closed_interval("2/3", "2"),
    }
    return make_query(old["stages"], certificates, (("a", 1), ("b", 2)), old["level"],
                      {"A": "2", "V": "1", "T": "2/3"})


def normalize_query(query):
    strict_object(query, {"schema", "components", "level", "stages", "interval_certificates", "candidate_limsup"}, "query")
    require(query["schema"] == INPUT_SCHEMA, "query schema")
    previous_query = {key: query[key] for key in ("components", "level", "stages")}
    previous_query["schema"] = base.INPUT_SCHEMA
    orders, level, _ = base.normalize_query(previous_query)
    return (orders, level, normalize_certificates(query["interval_certificates"]),
            normalize_candidate(query["candidate_limsup"]))


def _interval_contains(interval, value):
    return extended_compare(interval["lower"], value) <= 0 and extended_compare(value, interval["upper"]) <= 0


def interval_contains(interval, value):
    normalized = triples.normalize_exact_value(value, "interval candidate")
    require(normalized is not None, "interval candidate")
    return _interval_contains(normalize_interval(interval), normalized)


def phase_available(interval, phase):
    require(phase in PHASES, "phase")
    if phase == "0":
        return interval["lower"] == "0"
    if phase == "I":
        return interval["upper"] == "infinity"
    return interval["upper"] != "0" and interval["lower"] != "infinity"


def phase_obstruction(name, phase):
    return name + "_" + {"0": "zero", "F": "finite_positive", "I": "infinity"}[phase] + "_unavailable"


def phase_value(interval, phase):
    require(phase_available(interval, phase), "requested phase is unavailable")
    if phase == "0":
        return "0"
    if phase == "I":
        return "infinity"
    if interval["lower"] != "0":
        return interval["lower"]
    if interval["upper"] == "infinity":
        return "1"
    value = min(Fraction(1), Fraction(interval["upper"]))
    require(value > 0, "finite positive phase value")
    return str(value)


def positive_with_zero_lower(interval, cap):
    """Choose a positive rational in [0,u] no greater than the positive rational cap."""
    require(interval["lower"] == "0" and phase_available(interval, "F"), "zero-lower positive interval")
    cap = Fraction(cap)
    require(cap > 0, "positive cap")
    choices = [Fraction(1), cap]
    if interval["upper"] != "infinity":
        choices.append(Fraction(interval["upper"]))
    answer = min(choices)
    require(answer > 0, "positive interval selection")
    return str(answer)


def _check_phases(pattern_key, certificates):
    phases = previous.key_to_phases(pattern_key)
    for name in PROPERTIES:
        if not phase_available(certificates[name], phases[name]):
            return phases, phase_obstruction(name, phases[name])
    return phases, None


def _decide_cell_normalized(pattern_key, minimum_order, certificates):
    require(pattern_key in PATTERN_KEYS, "pattern key")
    require(type(minimum_order) is int and minimum_order >= 1, "minimum order")
    phases, obstruction = _check_phases(pattern_key, certificates)
    if obstruction is not None:
        return {"selected_limsup": None, "construction_rule": None, "obstruction": obstruction}
    if pattern_key not in ("AFVFTF", "AFVFTI"):
        selected = {name: phase_value(certificates[name], phases[name]) for name in PROPERTIES}
        return {"selected_limsup": selected, "construction_rule": "independent_phase_selection", "obstruction": None}

    a_interval, r_interval, t_interval = (certificates[name] for name in PROPERTIES)
    if pattern_key == "AFVFTI":
        if a_interval["upper"] != "infinity":
            a = a_interval["upper"]
            power = Fraction(a) ** (minimum_order + 1)
            if r_interval["lower"] != "0":
                r = r_interval["lower"]
                if Fraction(r) > power:
                    return {"selected_limsup": None, "construction_rule": None,
                            "obstruction": "power_gap_empty_at_maximal_finite_absolute"}
                rule = "finite_absolute_upper_with_positive_modulus_lower"
            else:
                r = positive_with_zero_lower(r_interval, power)
                rule = "finite_absolute_upper_with_zero_modulus_lower"
        else:
            r = phase_value(r_interval, "F")
            a = str(max(Fraction(1), Fraction(r), Fraction(a_interval["lower"])))
            rule = "unbounded_absolute_nonnegative_power_gap"
        selected = {"A": a, "V": r, "T": "infinity"}
    else:
        if a_interval["upper"] != "infinity" and r_interval["lower"] != "0":
            a, r = a_interval["upper"], r_interval["lower"]
            power = Fraction(a) ** (minimum_order + 1)
            rv = Fraction(r)
            if rv >= power:
                return {"selected_limsup": None, "construction_rule": None,
                        "obstruction": "strict_power_gap_empty_at_maximal_finite_absolute"}
            boundary = Fraction(a) * rv / (power - rv)
            if t_interval["upper"] != "infinity":
                if boundary > Fraction(t_interval["upper"]):
                    return {"selected_limsup": None, "construction_rule": None,
                            "obstruction": "sharp_time_above_every_finite_time"}
                t = t_interval["upper"]
            else:
                t = str(max(boundary, Fraction(t_interval["lower"])))
            rule = "finite_absolute_upper_and_modulus_lower_sharp_boundary"
        elif a_interval["upper"] != "infinity":
            a = a_interval["upper"]
            t = phase_value(t_interval, "F")
            power = Fraction(a) ** (minimum_order + 1)
            cap = Fraction(t) * power / (Fraction(a) + Fraction(t))
            r = positive_with_zero_lower(r_interval, cap)
            rule = "finite_absolute_upper_with_small_modulus"
        else:
            r = phase_value(r_interval, "F")
            t = phase_value(t_interval, "F")
            rv, tv = Fraction(r), Fraction(t)
            choices = [Fraction(1), 2 * rv]
            if tv < 1:
                choices.append(2 * rv / tv)
            choices.append(Fraction(a_interval["lower"]))
            a = str(max(choices))
            rule = "unbounded_absolute_conservative_time_bound"
        selected = {"A": a, "V": r, "T": t}

    for name in PROPERTIES:
        require(_interval_contains(certificates[name], selected[name]), "constructed point outside interval")
    require(not previous.global_constraint_violations(selected, minimum_order), "constructed point globally infeasible")
    require(previous.cell_contains(pattern_key, selected, minimum_order), "constructed point outside named cell")
    return {"selected_limsup": selected, "construction_rule": rule, "obstruction": None}


def decide_cell(pattern_key, minimum_order, certificates):
    return _decide_cell_normalized(pattern_key, minimum_order, normalize_certificates(certificates))


def exact_realization(candidate, minimum_order):
    candidate = normalize_candidate(candidate)
    exact = previous.exact_certificates(candidate["A"], candidate["V"], candidate["T"])
    key = previous.pattern_key_for(candidate)
    rows = [row for row in triples.filter_patterns(minimum_order, exact) if row["pattern_key"] == key]
    require(len(rows) == 1, "exact candidate must have one realization")
    realization = rows[0]
    analytic = triples.analytic_law_limsup(realization["law"], minimum_order)
    require(analytic == candidate, "realization does not reproduce candidate")
    return realization


def interval_witness(candidate, minimum_order, certificates, construction_rule):
    candidate = normalize_candidate(candidate)
    realization = exact_realization(candidate, minimum_order)
    answer = previous._witness(realization)
    answer["construction_rule"] = construction_rule
    answer["interval_satisfaction"] = {
        name: {"interval": dict(certificates[name]), "selected_value": candidate[name], "member": True}
        for name in PROPERTIES
    }
    return answer


def joint_feasible_region(minimum_order, certificates):
    certificates = normalize_certificates(certificates)
    cells, decisions = [], []
    for key in PATTERN_KEYS:
        decision = _decide_cell_normalized(key, minimum_order, certificates)
        selected = decision["selected_limsup"]
        decisions.append({
            "pattern_key": key,
            "nonempty": selected is not None,
            "construction_rule": decision["construction_rule"],
            "obstruction": decision["obstruction"],
            "selected_limsup": selected,
        })
        if selected is None:
            continue
        phases = previous.key_to_phases(key)
        cells.append({
            "pattern_key": key,
            "phases": phases,
            "phase_constraints": {name: {"phase": phases[name], "meaning": {
                "0": "equal to zero", "F": "finite and strictly positive", "I": "equal to infinity"}[phases[name]]}
                                  for name in PROPERTIES},
            "cross_constraints": previous.cross_constraints(key, minimum_order),
            "nonempty_witness": interval_witness(selected, minimum_order, certificates, decision["construction_rule"]),
            "real_parameter_coverage": previous.real_parameter_family(key),
        })
    return {
        "kind": "closed_interval_box_filtered_disjoint_union_of_phase_cells",
        "universe": "extended nonnegative real triples [0,infinity]^3",
        "minimum_order": minimum_order,
        "certificate_box": certificates,
        "cell_count": len(cells),
        "cells": cells,
        "cell_keys": [cell["pattern_key"] for cell in cells],
        "cell_decisions": decisions,
        "all_seventeen_cells_decided": len(decisions) == 17,
        "cells_are_pairwise_disjoint_by_phase_signature": True,
        "covers_every_real_point_in_every_listed_cell": True,
        "selected_witnesses_do_not_define_the_regions": True,
        "finite_grid_search_used_for_nonempty_decisions": False,
        "joint_region_is_not_recovered_by_cartesian_product_of_coordinate_projections": True,
    }


def joint_membership(candidate, minimum_order, certificates, include_realization=True):
    """Separate unrestricted feasibility, closed-box matching and relative membership."""
    candidate = normalize_candidate(candidate)
    certificates = normalize_certificates(certificates)
    violations = previous.global_constraint_violations(candidate, minimum_order)
    globally_feasible = not violations
    key = previous.pattern_key_for(candidate)
    if globally_feasible:
        require(key in PATTERN_KEYS and previous.cell_contains(key, candidate, minimum_order),
                "global region/cell disagreement")
    mismatches = []
    for name in PROPERTIES:
        if not _interval_contains(certificates[name], candidate[name]):
            mismatches.append({"property": name, "required_interval": dict(certificates[name]),
                               "candidate": candidate[name]})
    certificate_satisfied = not mismatches
    member = globally_feasible and certificate_satisfied
    result = {
        "status": "decided",
        "candidate": candidate,
        "minimum_order": minimum_order,
        "globally_feasible": globally_feasible,
        "global_pattern_key": key if globally_feasible else None,
        "global_cell_membership": globally_feasible,
        "violated_constraints": violations,
        "certificate_satisfied": certificate_satisfied,
        "certificate_mismatches": mismatches,
        "member": member,
        "compatible_cell_keys": [key] if member else [],
        "exact_arithmetic_only": True,
        "numeric_root_finding_used": False,
        "realization": None,
    }
    if member and include_realization:
        result["realization"] = interval_witness(candidate, minimum_order, certificates, "exact_candidate_round093")
    return result


def direct_box_answer(interval):
    if interval["lower"] == "0" and interval["upper"] == "0":
        return "yes"
    if interval["lower"] != "0":
        return "no"
    return "undetermined"


def strongest_answers(region):
    cells = region["cells"]
    consistent = bool(cells)
    answers = {}
    for name in PROPERTIES:
        yes_cells = [cell for cell in cells if cell["phases"][name] == "0"]
        no_cells = [cell for cell in cells if cell["phases"][name] != "0"]
        if not consistent:
            answer = "not_applicable"
        elif not no_cells:
            answer = "yes"
        elif not yes_cells:
            answer = "no"
        else:
            answer = "undetermined"
        direct = direct_box_answer(region["certificate_box"][name])
        answers[name] = {
            "answer": answer,
            "direct_certificate_answer": direct,
            "required_interval": dict(region["certificate_box"][name]),
            "possible_phases": [phase for phase in PHASES if any(cell["phases"][name] == phase for cell in cells)],
            "yes_pattern_keys": [cell["pattern_key"] for cell in yes_cells],
            "no_pattern_keys": [cell["pattern_key"] for cell in no_cells],
            "yes_witness_pattern": yes_cells[0]["pattern_key"] if yes_cells and consistent else None,
            "no_witness_pattern": no_cells[0]["pattern_key"] if no_cells and consistent else None,
            "yes_witness": yes_cells[0]["nonempty_witness"] if yes_cells and consistent else None,
            "no_witness": no_cells[0]["nonempty_witness"] if no_cells and consistent else None,
            "cross_property_sharpened": direct == "undetermined" and answer in ("yes", "no"),
        }
    return answers


def contradiction_cores(minimum_order, certificates):
    certificates = normalize_certificates(certificates)
    require(not joint_feasible_region(minimum_order, certificates)["cells"], "cores require a contradiction")
    cores = []
    for size in range(1, 4):
        for subset in itertools.combinations(PROPERTIES, size):
            if any(set(core["properties"]) <= set(subset) for core in cores):
                continue
            reduced = free_certificates()
            for name in subset:
                reduced[name] = dict(certificates[name])
            if not joint_feasible_region(minimum_order, reduced)["cells"]:
                cores.append({"properties": list(subset),
                              "required_intervals": {name: dict(certificates[name]) for name in subset}})
    return cores


def analyze_input_bytes(raw):
    return analyze_target(parse_json(raw))


def analyze_target(query):
    orders, level, certificates, candidate = normalize_query(query)
    base_query = {key: query[key] for key in ("components", "level", "stages")}
    base_query["schema"] = base.INPUT_SCHEMA
    prefix = base.analyze_target(base_query)
    minimum_order = min(orders.values())
    region = joint_feasible_region(minimum_order, certificates)
    consistent = bool(region["cells"])
    membership = ({"status": "not_requested", "candidate": None, "member": None} if candidate is None else
                  joint_membership(candidate, minimum_order, certificates))
    return {
        "schema": OUTPUT_SCHEMA,
        "previous_result_schema": previous.OUTPUT_SCHEMA,
        "claim_ids": list(CLAIM_IDS),
        "previous_claim_ids": list(previous.CLAIM_IDS),
        "components": [{"component": name, "order": orders[name]} for name in sorted(orders)],
        "level": str(level),
        "lowest_order": minimum_order,
        "observation_status": "consistent" if consistent else "contradiction",
        "interval_certificates": certificates,
        "possible_pattern_keys": list(region["cell_keys"]),
        "possible_phases": {name: [phase for phase in PHASES if any(
            cell["phases"][name] == phase for cell in region["cells"])] for name in PROPERTIES},
        "pattern_realizations": [cell["nonempty_witness"] for cell in region["cells"]],
        "joint_feasible_region": region,
        "candidate_limsup": candidate,
        "joint_membership": membership,
        "answers": strongest_answers(region),
        "contradiction_cores": [] if consistent else contradiction_cores(minimum_order, certificates),
        "finite_prefix": {
            "stage_count": len(prefix["stages"]),
            "stages": prefix["stages"],
            "counts": prefix["counts"],
            "stage_order_is_preserved": True,
            "finite_prefix_proves_exact_limsups": False,
            "prefix_may_be_prepended_to_every_realization": True,
        },
        "semantics": {
            "A_limsup": "a=limsup C_n",
            "V_limsup": "r=limsup C_n^(m+1)/(1+t_n)",
            "T_limsup": "tau=limsup extended C_n/t_n",
            "certificates": "three closed extended intervals with exact rational or infinite endpoints",
            "candidate_exact_values": "three nonnegative rational numbers or infinity",
            "joint_region_quantifies_over": "all real triples in the seventeen listed cells",
            "joint_region_is_exhaustive": True,
            "joint_region_cells_are_pairwise_disjoint": True,
            "all_seventeen_region_nonempty_decisions_are_complete": True,
            "member": "globally_feasible && certificate_satisfied",
            "globally_feasible_and_certificate_satisfied_are_distinct": True,
            "answers_quantify_over": "all complete sequences compatible with every supplied interval certificate",
            "answers_are_strongest_reliable_answers": consistent,
            "undetermined_has_yes_and_no_realizations": consistent,
            "contradiction_is_not_an_ordinary_no": True,
            "finite_prefix_is_not_a_tail_certificate": True,
            "finite_grid_search_used_for_nonempty_decisions": False,
            "complete_numeric_coordinate_projections_under_arbitrary_interval_boxes_computed": False,
            "arbitrary_real_exact_candidate_accepted": False,
            "arbitrary_real_exact_interval_endpoint_accepted": False,
            "open_interval_certificates_accepted": False,
        },
    }


def named_interval_cases():
    free = free_certificates()
    return [
        {"name": "all_free", "minimum_order": 1, "certificates": free,
         "cell_keys": list(PATTERN_KEYS), "answers": {"A": "undetermined", "V": "undetermined", "T": "undetermined"}},
        {"name": "standard_closed_box", "minimum_order": 1,
         "certificates": sample_query()["interval_certificates"],
         "candidate": {"A": "2", "V": "1", "T": "2/3"}, "global": True, "satisfied": True, "member": True,
         "cell_keys": ["AFVFTF", "AIVFTF"]},
        {"name": "zero_absolute_positive_modulus_contradiction", "minimum_order": 1,
         "certificates": {"A": "0", "V": closed_interval("1", "2"), "T": None},
         "candidate": {"A": "0", "V": "1", "T": "0"}, "global": False, "satisfied": True, "member": False,
         "cell_keys": [], "answers": {"A": "not_applicable", "V": "not_applicable", "T": "not_applicable"}},
        {"name": "zero_time_forces_infinite_absolute", "minimum_order": 1,
         "certificates": {"A": closed_interval("0", "infinity"), "V": "1", "T": "0"},
         "cell_keys": ["AIVFT0"], "answers": {"A": "no", "V": "no", "T": "yes"}},
        {"name": "power_equality_only_infinite", "minimum_order": 1,
         "certificates": {"A": "2", "V": "4", "T": closed_interval("1", "infinity")},
         "cell_keys": ["AFVFTI"]},
        {"name": "power_equality_with_strict_and_zero_modulus", "minimum_order": 1,
         "certificates": {"A": "2", "V": closed_interval("0", "4"), "T": closed_interval("1", "infinity")},
         "cell_keys": ["AFV0TF", "AFV0TI", "AFVFTF", "AFVFTI"]},
        {"name": "equality_allows_infinite_but_excludes_finite", "minimum_order": 1,
         "certificates": {"A": closed_interval("1", "2"), "V": closed_interval("4", "5"),
                          "T": closed_interval("1", "infinity")},
         "cell_keys": ["AFVFTI"]},
        {"name": "same_power_obstruction_with_finite_times", "minimum_order": 1,
         "certificates": {"A": closed_interval("1", "2"), "V": closed_interval("4", "5"),
                          "T": closed_interval("1", "10")}, "cell_keys": []},
        {"name": "sharp_endpoint_attained", "minimum_order": 1,
         "certificates": {"A": closed_interval("1", "2"), "V": closed_interval("1", "2"),
                          "T": closed_interval("0", "2/3")}, "cell_keys": ["AFVFTF"]},
        {"name": "sharp_endpoint_below", "minimum_order": 1,
         "certificates": {"A": closed_interval("1", "2"), "V": closed_interval("1", "2"),
                          "T": closed_interval("0", "1/2")}, "cell_keys": []},
        {"name": "zero_modulus_lower_small_time", "minimum_order": 1,
         "certificates": {"A": closed_interval("1", "2"), "V": closed_interval("0", "5"), "T": "1/100"},
         "cell_keys": ["AFV0TF", "AFVFTF"]},
        {"name": "unbounded_absolute_tiny_time", "minimum_order": 1,
         "certificates": {"A": closed_interval("3", "infinity"), "V": "7", "T": "1/1000"},
         "cell_keys": ["AFVFTF", "AIVFTF"]},
        {"name": "infinite_absolute_singleton", "minimum_order": 1,
         "certificates": {"A": "infinity", "V": "7", "T": "1/1000"}, "cell_keys": ["AIVFTF"]},
        {"name": "unbounded_absolute_infinite_time", "minimum_order": 1,
         "certificates": {"A": closed_interval("1", "infinity"), "V": closed_interval("1", "2"), "T": "infinity"},
         "cell_keys": ["AFVFTI", "AIVFTI"]},
        {"name": "zero_absolute_box_mixed_time", "minimum_order": 1,
         "certificates": {"A": "0", "V": "0", "T": closed_interval("0", "infinity")},
         "cell_keys": ["A0V0T0", "A0V0TF", "A0V0TI"],
         "answers": {"A": "yes", "V": "yes", "T": "undetermined"}},
        {"name": "nonzero_modulus_and_time", "minimum_order": 1,
         "certificates": {"A": closed_interval("1", "infinity"), "V": closed_interval("1", "2"),
                          "T": closed_interval("1", "infinity")},
         "candidate": {"A": "2", "V": "1", "T": "2/3"}, "global": True, "satisfied": False, "member": False,
         "cell_keys": ["AFVFTF", "AFVFTI", "AIVFTF", "AIVFTI"],
         "answers": {"A": "no", "V": "no", "T": "no"}},
        {"name": "global_feasible_outside_box", "minimum_order": 1,
         "certificates": {"A": closed_interval("3", "4"), "V": closed_interval("1", "2"),
                          "T": closed_interval("1", "2")},
         "candidate": {"A": "2", "V": "1", "T": "2/3"}, "global": True, "satisfied": False, "member": False,
         "cell_keys": ["AFVFTF"]},
        {"name": "all_infinite_free_time", "minimum_order": 1,
         "certificates": {"A": "infinity", "V": "infinity", "T": None},
         "cell_keys": ["AIVIT0", "AIVITF", "AIVITI"]},
    ]


def _check_region(region, certificates, violations, counts, context):
    cell_keys = region["cell_keys"]
    for decision in region["cell_decisions"]:
        if decision["nonempty"] != (decision["pattern_key"] in cell_keys):
            violations.append(["decision_region_disagreement", context, decision["pattern_key"]])
        counts["cell_decision_count"] += 1
        counts["empty_cell_decision_count"] += int(not decision["nonempty"])
    for cell in region["cells"]:
        key = cell["pattern_key"]
        witness = cell["nonempty_witness"]
        selected = witness["selected_limsup"]
        if not previous.cell_contains(key, selected, region["minimum_order"]):
            violations.append(["witness_outside_cell", context, key])
        if sum(previous.cell_contains(other, selected, region["minimum_order"]) for other in PATTERN_KEYS) != 1:
            violations.append(["witness_cell_not_unique", context, key])
        if witness["analytic_limsup"] != selected:
            violations.append(["witness_limsup", context, key])
        for name in PROPERTIES:
            if not _interval_contains(certificates[name], selected[name]):
                violations.append(["witness_outside_box", context, key, name])
            if not witness["interval_satisfaction"][name]["member"]:
                violations.append(["witness_interval_flag", context, key, name])
            counts["witness_coordinate_interval_check_count"] += 1
        membership = joint_membership(selected, region["minimum_order"], certificates, include_realization=False)
        if not membership["member"] or membership["global_pattern_key"] != key:
            violations.append(["witness_membership", context, key])
        counts["surviving_cell_witness_count"] += 1


def named_interval_region_audit():
    rows, violations = [], []
    rows_sha = hashlib.sha256()
    counts = Counter()
    for case in named_interval_cases():
        order = case["minimum_order"]
        certificates = normalize_certificates(case["certificates"])
        query = make_query(certificates=certificates, components=(("a", order), ("b", order + 1)),
                           candidate=case.get("candidate"))
        result = analyze_target(query)
        region = result["joint_feasible_region"]
        if region["cell_keys"] != case["cell_keys"]:
            violations.append(["named_cell_keys", case["name"], region["cell_keys"], case["cell_keys"]])
        for name, expected in case.get("answers", {}).items():
            if result["answers"][name]["answer"] != expected:
                violations.append(["named_answer", case["name"], name, result["answers"][name]["answer"], expected])
        for answer in result["answers"].values():
            if answer["answer"] == "undetermined":
                if answer["yes_witness"] is None or answer["no_witness"] is None:
                    violations.append(["undetermined_missing_dual", case["name"]])
                counts["undetermined_dual_check_count"] += 1
        membership_row = None
        if "candidate" in case:
            membership = result["joint_membership"]
            actual = (membership["globally_feasible"], membership["certificate_satisfied"], membership["member"])
            expected = (case["global"], case["satisfied"], case["member"])
            if actual != expected:
                violations.append(["named_membership", case["name"], actual, expected])
            if membership["member"] and (membership["realization"] is None or
                                         membership["realization"]["analytic_limsup"] != membership["candidate"]):
                violations.append(["named_candidate_realization", case["name"]])
            membership_row = {"globally_feasible": actual[0], "certificate_satisfied": actual[1], "member": actual[2],
                              "violated_constraints": membership["violated_constraints"],
                              "mismatch_properties": [row["property"] for row in membership["certificate_mismatches"]]}
            counts["named_candidate_count"] += 1
        _check_region(region, certificates, violations, counts, case["name"])
        row = {"name": case["name"], "minimum_order": order, "cell_keys": region["cell_keys"],
               "answers": {name: result["answers"][name]["answer"] for name in PROPERTIES},
               "construction_rules": {cell["pattern_key"]: cell["nonempty_witness"]["construction_rule"]
                                      for cell in region["cells"]},
               "empty_obstructions": {row["pattern_key"]: row["obstruction"] for row in region["cell_decisions"]
                                      if not row["nonempty"]},
               "membership": membership_row}
        rows.append(row)
        rows_sha.update(canonical_bytes(row) + b"\n")
        counts["named_case_count"] += 1
    counts["violation_count"] = len(violations)
    return {"rows": rows, "rows_sha256": rows_sha.hexdigest(), "counts": dict(sorted(counts.items())),
            "violations": violations, "violation_count": len(violations),
            "finite_named_cases_replace_general_proof": False,
            "noncartesian_product_filtering_used": True}


def constructive_boundary_audit():
    rows, violations = [], []
    rows_sha = hashlib.sha256()
    counts = Counter()
    for order in ORDERS:
        a = Fraction(2)
        power = a ** (order + 1)
        boundary = a / (power - 1)
        for t in (Fraction(1, 3), Fraction(1), Fraction(2)):
            cap = t * power / (a + t)
            certificates = normalize_certificates({"A": "2", "V": closed_interval("0", str(power)), "T": str(t)})
            decision = decide_cell("AFVFTF", order, certificates)
            selected = decision["selected_limsup"]
            if selected is None or decision["construction_rule"] != "finite_absolute_upper_with_small_modulus":
                violations.append(["small_modulus_threshold", order, str(t), decision])
                continue
            rv = Fraction(selected["V"])
            if rv > cap or rv >= power:
                violations.append(["small_modulus_cap", order, str(t), selected])
            equality_candidate = {"A": "2", "V": str(cap), "T": str(t)}
            if not previous.cell_contains("AFVFTF", equality_candidate, order):
                violations.append(["threshold_equality", order, str(t)])
            counts["threshold_identity_check_count"] += 1
        for t in (Fraction(1, 10), Fraction(1), Fraction(3)):
            certificates = normalize_certificates({"A": closed_interval("1/3", "infinity"), "V": "3/2", "T": str(t)})
            decision = decide_cell("AFVFTF", order, certificates)
            selected = decision["selected_limsup"]
            if selected is None or decision["construction_rule"] != "unbounded_absolute_conservative_time_bound":
                violations.append(["unbounded_finite_time", order, str(t), decision])
                continue
            av, rv = Fraction(selected["A"]), Fraction(selected["V"])
            gap = av ** (order + 1) - rv
            sharp = av * rv / gap
            if gap <= 0 or sharp > t or 2 * rv / av > max(Fraction(1), t):
                violations.append(["unbounded_conservative_bound", order, str(t), selected])
            counts["unbounded_finite_time_construction_count"] += 1
        infinite = decide_cell("AFVFTI", order,
            {"A": closed_interval("1/3", "infinity"), "V": "3/2", "T": "infinity"})
        if infinite["selected_limsup"] is None:
            violations.append(["unbounded_infinite_time", order])
        else:
            av, rv = Fraction(infinite["selected_limsup"]["A"]), Fraction(infinite["selected_limsup"]["V"])
            if rv > av ** (order + 1):
                violations.append(["unbounded_infinite_power_gap", order])
        for fixed_a in (Fraction(2), Fraction(3)):
            p = fixed_a ** (order + 1)
            b1 = fixed_a * 1 / (p - 1)
            b2 = fixed_a * 2 / (p - 2)
            if not b1 < b2:
                violations.append(["modulus_monotonicity", order, str(fixed_a)])
        fixed_r = Fraction(1)
        b2 = 2 * fixed_r / (2 ** (order + 1) - fixed_r)
        b3 = 3 * fixed_r / (3 ** (order + 1) - fixed_r)
        if not b3 < b2:
            violations.append(["absolute_monotonicity", order])
        sharp = decide_cell("AFVFTF", order, {"A": "2", "V": "1", "T": str(boundary)})
        below = decide_cell("AFVFTF", order, {"A": "2", "V": "1", "T": str(boundary / 2)})
        equality = decide_cell("AFVFTI", order, {"A": "2", "V": str(power), "T": "infinity"})
        equality_finite = decide_cell("AFVFTF", order, {"A": "2", "V": str(power), "T": "1"})
        if sharp["selected_limsup"] is None or below["selected_limsup"] is not None:
            violations.append(["sharp_inclusive_boundary", order])
        if equality["selected_limsup"] is None or equality_finite["selected_limsup"] is not None:
            violations.append(["power_equality_infinite_only", order])
        row = {"minimum_order": order, "sharp_boundary": str(boundary),
               "small_modulus_rule": "finite_absolute_upper_with_small_modulus",
               "unbounded_rule": "unbounded_absolute_conservative_time_bound",
               "monotonicity": "increasing_in_modulus_and_decreasing_in_absolute"}
        rows.append(row)
        rows_sha.update(canonical_bytes(row) + b"\n")
        counts["minimum_order_count"] += 1
        counts["monotonicity_pair_check_count"] += 3
    counts["violation_count"] = len(violations)
    return {"rows": rows, "rows_sha256": rows_sha.hexdigest(), "counts": dict(sorted(counts.items())),
            "violations": violations, "violation_count": len(violations),
            "threshold_equivalence": "r<=t*a^(m+1)/(a+t) iff r<a^(m+1) and B_m(a,r)<=t",
            "numeric_root_finding_used": False, "solver_used": False}


def finite_box_inputs():
    return (
        ("free", None),
        ("zero", "0"),
        ("one", "1"),
        ("infinity", "infinity"),
        ("closed_zero_two", closed_interval("0", "2")),
        ("positive_unbounded", closed_interval("1", "infinity")),
    )


def finite_candidate_interval_audit():
    rows, violations = [], []
    rows_sha = hashlib.sha256()
    counts = Counter()
    for order in ORDERS:
        for box_rows in itertools.product(finite_box_inputs(), repeat=3):
            kinds = tuple(row[0] for row in box_rows)
            certificates = normalize_certificates({name: row[1] for name, row in zip(PROPERTIES, box_rows)})
            membership_bits = []
            grid_member_keys = set()
            member_count = 0
            for values in itertools.product(JOINT_CANDIDATES, repeat=3):
                candidate = dict(zip(PROPERTIES, values))
                result = joint_membership(candidate, order, certificates, include_realization=False)
                expected_global = triples.theoretical_exact_feasible(candidate["A"], candidate["V"], candidate["T"], order)
                expected_satisfied = all(_interval_contains(certificates[name], candidate[name]) for name in PROPERTIES)
                expected_member = expected_global and expected_satisfied
                actual = (result["globally_feasible"], result["certificate_satisfied"], result["member"])
                if actual != (expected_global, expected_satisfied, expected_member):
                    violations.append(["finite_membership", order, kinds, values, actual,
                                       expected_global, expected_satisfied])
                if result["member"]:
                    grid_member_keys.add(result["global_pattern_key"])
                    member_count += 1
                membership_bits.append("".join(str(int(bit)) for bit in actual))
                counts["candidate_count"] += 1
                counts["globally_feasible_count"] += int(result["globally_feasible"])
                counts["certificate_satisfied_count"] += int(result["certificate_satisfied"])
                counts["member_count"] += int(result["member"])
            region = joint_feasible_region(order, certificates)
            if not grid_member_keys <= set(region["cell_keys"]):
                violations.append(["grid_member_not_surviving", order, kinds,
                                   sorted(grid_member_keys - set(region["cell_keys"]))])
            _check_region(region, certificates, violations, counts, [order, kinds])
            row = {"minimum_order": order, "box_kinds": dict(zip(PROPERTIES, kinds)),
                   "membership_rows_sha256": sha256("".join(membership_bits).encode("ascii")),
                   "member_count": member_count,
                   "grid_member_cell_keys": [key for key in PATTERN_KEYS if key in grid_member_keys],
                   "surviving_cell_keys": region["cell_keys"]}
            rows.append(row)
            rows_sha.update(canonical_bytes(row) + b"\n")
            counts["observation_count"] += 1
    counts["violation_count"] = len(violations)
    return {"rows": rows, "rows_sha256": rows_sha.hexdigest(), "counts": dict(sorted(counts.items())),
            "violations": violations, "violation_count": len(violations),
            "finite_candidate_grid_is_not_general_proof": True,
            "finite_grid_empty_converse_asserted": False,
            "grid_membership_implication_checked": "a feasible grid member forces its cell to survive",
            "candidate_values_are_exact_rational_or_infinity": True,
            "globally_feasible_and_certificate_satisfied_separately_checked": True}


def previous_exact_compatibility_audit():
    rows, violations = [], []
    rows_sha = hashlib.sha256()
    counts = Counter()
    for order in ORDERS:
        for kinds in itertools.product(CERTIFICATE_KINDS, repeat=3):
            old_certificates = triples.normalize_certificates(previous.previous._kinded_certificates(kinds))
            certificates = from_previous_certificates(old_certificates)
            old_region = previous.joint_feasible_region(order, old_certificates)
            region = joint_feasible_region(order, certificates)
            if region["cell_keys"] != old_region["cell_keys"]:
                violations.append(["compatible_cell_keys", order, kinds, region["cell_keys"], old_region["cell_keys"]])
            old_result = previous.analyze_target(previous.make_query(
                certificates=old_certificates, components=(("a", order), ("b", order + 1))))
            new_result = analyze_target(make_query(certificates=certificates,
                components=(("a", order), ("b", order + 1))))
            for name in PROPERTIES:
                old_answer, new_answer = old_result["answers"][name], new_result["answers"][name]
                if (old_answer["answer"], old_answer["yes_pattern_keys"], old_answer["no_pattern_keys"]) != (
                        new_answer["answer"], new_answer["yes_pattern_keys"], new_answer["no_pattern_keys"]):
                    violations.append(["compatible_answer", order, kinds, name])
            bits = []
            for values in itertools.product(JOINT_CANDIDATES, repeat=3):
                candidate = dict(zip(PROPERTIES, values))
                old = previous.joint_membership(candidate, order, old_certificates, include_realization=False)
                new = joint_membership(candidate, order, certificates, include_realization=False)
                old_flags = (old["globally_feasible"], old["certificate_satisfied"], old["member"])
                new_flags = (new["globally_feasible"], new["certificate_satisfied"], new["member"])
                if old_flags != new_flags:
                    violations.append(["compatible_membership", order, kinds, values, old_flags, new_flags])
                if new["member"]:
                    realization = exact_realization(candidate, order)
                    if realization["selected_limsup"] != candidate:
                        violations.append(["compatible_member_realization", order, kinds, values])
                    counts["member_realization_check_count"] += 1
                bits.append("".join(str(int(bit)) for bit in new_flags))
                counts["candidate_count"] += 1
            row = {"minimum_order": order, "certificate_kinds": dict(zip(PROPERTIES, kinds)),
                   "cell_keys": region["cell_keys"],
                   "answers": {name: new_result["answers"][name]["answer"] for name in PROPERTIES},
                   "membership_rows_sha256": sha256("".join(bits).encode("ascii"))}
            rows.append(row)
            rows_sha.update(canonical_bytes(row) + b"\n")
            counts["observation_count"] += 1
    counts["violation_count"] = len(violations)
    return {"rows": rows, "rows_sha256": rows_sha.hexdigest(), "counts": dict(sorted(counts.items())),
            "violations": violations, "violation_count": len(violations),
            "round095_free_and_exact_cell_keys_preserved": True,
            "round095_member_semantics_preserved": True,
            "old_query_schema_directly_accepted": False,
            "adapter_is_explicit_not_relaxed_parser": True}


def finite_prefix_audit():
    prefixes = [
        [],
        [stage([("a", 0), ("b", 0)], 0)],
        [stage([("a", 1), ("b", "1/2")], 0)],
        [stage([("a", 1000), ("b", 2000)], 3), stage([("a", 0), ("b", 0)], 0),
         stage([("a", "7/3"), ("b", "9/4")], 19)],
    ]
    rows, violations = [], []
    rows_sha = hashlib.sha256()
    counts = Counter()
    for case in named_interval_cases():
        order = case["minimum_order"]
        components = (("a", order), ("b", order + 1))
        candidate = case.get("candidate", {"A": "2", "V": "1", "T": "2/3"})
        baseline = analyze_target(make_query(certificates=case["certificates"], components=components, candidate=candidate))
        for prefix_index, stages in enumerate(prefixes):
            result = analyze_target(make_query(stages, case["certificates"], components, candidate=candidate))
            comparisons = {
                "possible_pattern_keys": result["possible_pattern_keys"] == baseline["possible_pattern_keys"],
                "possible_phases": canonical_bytes(result["possible_phases"]) == canonical_bytes(baseline["possible_phases"]),
                "answers": canonical_bytes(result["answers"]) == canonical_bytes(baseline["answers"]),
                "joint_feasible_region": canonical_bytes(result["joint_feasible_region"]) == canonical_bytes(baseline["joint_feasible_region"]),
                "joint_membership": canonical_bytes(result["joint_membership"]) == canonical_bytes(baseline["joint_membership"]),
                "contradiction_cores": canonical_bytes(result["contradiction_cores"]) == canonical_bytes(baseline["contradiction_cores"]),
            }
            if not all(comparisons.values()):
                violations.append(["prefix_invariance", case["name"], prefix_index, comparisons])
            if result["finite_prefix"]["stage_count"] != len(stages):
                violations.append(["prefix_stage_count", case["name"], prefix_index])
            row = {"name": case["name"], "minimum_order": order, "prefix_index": prefix_index,
                   "stage_count": len(stages), "comparisons": comparisons,
                   "joint_cell_keys": result["joint_feasible_region"]["cell_keys"],
                   "member": result["joint_membership"]["member"]}
            rows.append(row)
            rows_sha.update(canonical_bytes(row) + b"\n")
            counts["prefixed_observation_count"] += 1
            counts["semantic_invariance_check_count"] += len(comparisons)
    counts["prefix_variant_count"] = len(prefixes)
    counts["violation_count"] = len(violations)
    return {"rows": rows, "rows_sha256": rows_sha.hexdigest(), "counts": dict(sorted(counts.items())),
            "violations": violations, "violation_count": len(violations),
            "finite_prefix_changes_no_joint_region_or_membership": True,
            "finite_prefix_alone_decides_an_exact_limsup": False,
            "finite_rows_used_as_general_limit_proof": False}


def external_example_queries():
    cases = {case["name"]: case for case in named_interval_cases()}
    def case_query(name):
        case = cases[name]
        return make_query(certificates=case["certificates"],
                          components=(("a", case["minimum_order"]), ("b", case["minimum_order"] + 1)),
                          candidate=case.get("candidate"))
    return [
        ("standard_closed_box", sample_query()),
        ("all_free_noncartesian_candidate", make_query(candidate={"A": "0", "V": "1", "T": "0"})),
        ("power_equality_interval", case_query("power_equality_only_infinite")),
        ("small_modulus_finite_time", case_query("zero_modulus_lower_small_time")),
        ("unbounded_absolute_tiny_time", case_query("unbounded_absolute_tiny_time")),
        ("global_feasible_certificate_mismatch", case_query("global_feasible_outside_box")),
        ("contradiction", case_query("zero_absolute_positive_modulus_contradiction")),
        ("zero_absolute_mixed_time", case_query("zero_absolute_box_mixed_time")),
    ]


def external_examples():
    rows, violations = [], []
    rows_sha = hashlib.sha256()
    counts = Counter()
    for name, query in external_example_queries():
        result = analyze_target(query)
        membership = result["joint_membership"]
        permutation_checks = 0
        for component_order in (query["components"], list(reversed(query["components"]))):
            for certificate_order in (PROPERTIES, tuple(reversed(PROPERTIES))):
                permuted = dict(query)
                permuted["components"] = component_order
                permuted["interval_certificates"] = {key: query["interval_certificates"][key] for key in certificate_order}
                if query["candidate_limsup"] is not None:
                    permuted["candidate_limsup"] = {key: query["candidate_limsup"][key] for key in certificate_order}
                other = analyze_target(permuted)
                comparable = ("possible_pattern_keys", "answers", "joint_feasible_region", "joint_membership")
                if any(canonical_bytes(other[key]) != canonical_bytes(result[key]) for key in comparable):
                    violations.append(["external_permutation", name])
                permutation_checks += 1
        row = {"name": name, "observation_status": result["observation_status"],
               "joint_cell_count": result["joint_feasible_region"]["cell_count"],
               "joint_cell_keys": result["joint_feasible_region"]["cell_keys"],
               "answers": {key: result["answers"][key]["answer"] for key in PROPERTIES},
               "membership": membership, "permutation_check_count": permutation_checks}
        rows.append(row)
        rows_sha.update(canonical_bytes(row) + b"\n")
        counts["external_example_count"] += 1
        counts["component_and_certificate_permutation_check_count"] += permutation_checks
        counts["member_true_count"] += int(membership["member"] is True)
    if rows[0]["membership"]["member"] is not True or rows[0]["joint_cell_keys"] != ["AFVFTF", "AIVFTF"]:
        violations.append(["standard_sample"])
    if rows[1]["membership"]["globally_feasible"] is not False or rows[1]["joint_cell_count"] != 17:
        violations.append(["noncartesian_example"])
    if not (rows[5]["membership"]["globally_feasible"] and not rows[5]["membership"]["certificate_satisfied"]):
        violations.append(["certificate_mismatch_example"])
    counts["violation_count"] = len(violations)
    return {"rows": rows, "rows_sha256": rows_sha.hexdigest(), "counts": dict(sorted(counts.items())),
            "violations": violations, "violation_count": len(violations),
            "all_free_joint_triple_0_1_0_feasible": False,
            "coordinate_projections_form_joint_cartesian_product": False,
            "global_feasibility_does_not_override_certificate_mismatch": True,
            "complete_numeric_coordinate_projections_claimed": False}


def invalid_input_audit():
    valid = sample_query()
    mutations = []

    def fresh():
        return json.loads(canonical_bytes(valid))

    def add(name, value):
        mutations.append((name, value))

    row = fresh(); row["schema"] = previous.INPUT_SCHEMA; add("previous_schema", row)
    row = fresh(); del row["candidate_limsup"]; add("missing_candidate_field", row)
    row = fresh(); row["extra"] = 0; add("extra_query_field", row)
    row = fresh(); del row["interval_certificates"]["A"]; add("missing_certificate", row)
    row = fresh(); row["interval_certificates"]["X"] = None; add("extra_certificate_property", row)
    row = fresh(); row["interval_certificates"]["A"] = {"value": "1"}; add("old_exact_certificate_object", row)
    row = fresh(); row["interval_certificates"]["A"] = 0.5; add("float_scalar_certificate", row)
    row = fresh(); row["interval_certificates"]["A"] = "-1"; add("negative_scalar_certificate", row)
    row = fresh(); row["interval_certificates"]["A"] = "sqrt(2)"; add("algebraic_scalar_certificate", row)
    row = fresh(); row["interval_certificates"]["A"] = True; add("boolean_scalar_certificate", row)
    row = fresh(); row["interval_certificates"]["A"] = ["0", "1"]; add("list_certificate", row)
    row = fresh(); row["interval_certificates"]["A"] = {"lower": "0"}; add("missing_upper", row)
    row = fresh(); row["interval_certificates"]["A"] = {"upper": "1"}; add("missing_lower", row)
    row = fresh(); row["interval_certificates"]["A"] = {"lower": "0", "upper": "1", "extra": 0}; add("extra_interval_key", row)
    row = fresh(); row["interval_certificates"]["A"] = {"lower": None, "upper": "1"}; add("null_endpoint", row)
    row = fresh(); row["interval_certificates"]["A"] = {"lower": "2", "upper": "1"}; add("reverse_interval", row)
    row = fresh(); row["interval_certificates"]["A"] = {"lower": "-1", "upper": "1"}; add("negative_lower", row)
    row = fresh(); row["interval_certificates"]["A"] = {"lower": 0.5, "upper": "1"}; add("float_lower", row)
    row = fresh(); row["interval_certificates"]["A"] = {"lower": "0", "upper": "1", "lower_inclusive": False}; add("open_interval_marker", row)
    row = fresh(); row["interval_certificates"]["A"] = {"lower": "0", "upper": "sqrt(2)"}; add("algebraic_upper", row)
    row = fresh(); row["interval_certificates"]["A"] = {"lower": "0", "upper": "1/0"}; add("zero_denominator", row)
    row = fresh(); row["candidate_limsup"] = {"A": "2", "V": "1"}; add("partial_candidate", row)
    row = fresh(); row["candidate_limsup"] = {"A": "2", "V": "1", "T": "2/3", "X": "0"}; add("extra_candidate", row)
    row = fresh(); row["candidate_limsup"] = {"A": None, "V": "1", "T": "2/3"}; add("free_candidate_coordinate", row)
    row = fresh(); row["candidate_limsup"] = {"A": 0.5, "V": "1", "T": "2/3"}; add("float_candidate", row)
    row = fresh(); row["candidate_limsup"] = {"A": "-1", "V": "1", "T": "2/3"}; add("negative_candidate", row)
    row = fresh(); row["candidate_limsup"] = {"A": "sqrt(2)", "V": "1", "T": "2/3"}; add("algebraic_candidate", row)
    row = fresh(); row["candidate_limsup"] = ["2", "1", "2/3"]; add("list_candidate", row)
    row = fresh(); row["candidate_limsup"] = {"A": {"lower": "1", "upper": "2"}, "V": "1", "T": "2/3"}; add("interval_candidate", row)
    row = fresh(); row["components"] = []; add("empty_components", row)
    row = fresh(); row["components"] = [{"component": "a", "order": 1.5}]; add("real_order", row)
    add("nonobject", [])
    add("trailing", canonical_bytes(valid) + b" garbage")
    add("duplicate_key", b'{"schema":"x","schema":"y"}')
    add("nan_constant", b'{"x":NaN}')
    rows, violations = [], []
    for name, value in mutations:
        raw = value if type(value) is bytes else canonical_bytes(value)
        try:
            analyze_input_bytes(raw)
        except (ValueError, TypeError, KeyError, json.JSONDecodeError):
            rows.append({"name": name, "rejected": True})
        else:
            violations.append(["invalid_accepted", name])
            rows.append({"name": name, "rejected": False})
    try:
        analyzed = analyze_input_bytes(canonical_bytes(valid))
        if analyzed["joint_membership"]["member"] is not True:
            violations.append(["valid_sample_wrong_membership"])
    except Exception as error:
        violations.append(["valid_sample_rejected", type(error).__name__])
    return {"rows": rows, "violations": violations, "violation_count": len(violations),
            "invalid_case_count": len(mutations), "valid_sample_accepted": not any(
                row[0] == "valid_sample_rejected" for row in violations),
            "arbitrary_real_exact_input_accepted": False,
            "open_interval_input_accepted": False,
            "partial_or_interval_candidate_accepted": False}


def build_audit():
    named = named_interval_region_audit()
    constructive = constructive_boundary_audit()
    finite = finite_candidate_interval_audit()
    compatibility = previous_exact_compatibility_audit()
    prefixes = finite_prefix_audit()
    external = external_examples()
    invalid = invalid_input_audit()
    sections = (named, constructive, finite, compatibility, prefixes, external, invalid)
    violation_count = sum(section["violation_count"] for section in sections)
    return {
        "schema": AUDIT_SCHEMA, "branch": "01", "round": 96, "date": "2026-12-15", "claim_ids": CLAIM_IDS,
        "previous_witness": {"path": "见证/运输/branch01-recovery-limsup-joint-regions.json",
                             "sha256": PREVIOUS_WITNESS_SHA256},
        "construction": {
            "round095_claims_used": ["B01-T230", "B01-T231"],
            "round093_exact_realizations_used": ["B01-T226", "B01-T227"],
            "main_reuses_round095_global_constraints_and_round093_realizations": True,
            "independent_reuses_round095_non_typeb_global_constraints_and_realizations": True,
            "main_closed_interval_phase_and_monotone_construction": True,
            "independent_extended_endpoint_and_three_case_construction": True,
            "named_interval_region_audit_separately_named": True,
            "constructive_boundary_audit_separately_named": True,
            "finite_candidate_interval_audit_separately_named": True,
            "previous_exact_compatibility_audit_separately_named": True,
            "finite_prefix_audit_separately_named": True,
            "finite_target_audit_separately_named": True,
            "reads_saved_round096_target": False, "solver_used": False, "numeric_root_finding_used": False,
            "finite_samples_used_as_general_limit_proof": False,
            "joint_regions_inferred_from_finite_rows": False,
            "finite_grid_empty_converse_used": False,
            "selected_witnesses_used_as_complete_region_definition": False,
        },
        "definitions": {
            "a": "limsup C_n", "r": "limsup C_n^(m+1)/(1+t_n)", "tau": "limsup extended C_n/t_n",
            "joint_universe": "extended nonnegative real triples [0,infinity]^3",
            "interval_certificate": "closed [lower,upper] subset of [0,infinity] with exact rational or infinite endpoints",
            "joint_region": "the seventeen round-095 cells intersected with the closed interval box",
            "finite_positive_finite_time_cell": "r<a^(m+1) and tau*(a^(m+1)-r)>=a*r",
            "finite_positive_infinite_time_cell": "0<r<=a^(m+1) and tau=infinity",
            "small_modulus_threshold": "r<=t*a^(m+1)/(a+t)",
            "unbounded_conservative_bound": "B_m(a,r)<=2r/a under the stated explicit large-a choices",
            "candidate_exact_values": "three nonnegative rational numbers or infinity",
            "member": "globally_feasible && certificate_satisfied",
            "global_feasibility": "membership in the unrestricted seventeen-cell region",
            "certificate_satisfaction": "each candidate coordinate belongs to its normalized closed interval",
            "strongest_answers": "phase images of all surviving joint cells, with explicit zero and nonzero dual witnesses",
            "coordinate_value_projections": "not computed in full generality for arbitrary interval boxes in this round",
        },
        "named_interval_region_audit": named,
        "constructive_boundary_audit": constructive,
        "finite_candidate_interval_audit": finite,
        "previous_exact_compatibility_audit": compatibility,
        "finite_prefix_invariance_audit": prefixes,
        "external_examples": external, "invalid_input_audit": invalid,
        "boundaries": {
            "closed_extended_interval_and_one_sided_certificates_covered": True,
            "all_seventeen_cells_complete_nonempty_decision": True,
            "finite_prefix_alone_proves_exact_limsup": False,
            "finite_grid_proves_cell_empty": False,
            "undetermined_means_no_or_contradiction": False,
            "contradiction_means_ordinary_nonrecovery": False,
            "arbitrary_real_exact_interval_endpoints_accepted": False,
            "arbitrary_real_exact_candidate_values_accepted": False,
            "open_interval_certificates_accepted": False,
            "complete_numeric_coordinate_projections_under_interval_boxes_covered": False,
            "joint_region_is_coordinate_cartesian_product": False,
            "arbitrary_real_orders_covered": False,
            "infinite_component_families_covered": False,
            "independent_component_times_synchronized": False,
            "round066_formal_objects_created": False,
        },
        "violation_count": violation_count, "status": "PASS" if violation_count == 0 else "FAIL",
    }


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
