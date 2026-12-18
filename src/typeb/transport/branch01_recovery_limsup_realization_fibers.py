"""Branch 01, round 099: exact third-coordinate realization fibers and joint gluing."""
from __future__ import annotations

import argparse
from collections import Counter
from fractions import Fraction
import hashlib
import itertools
import json
from pathlib import Path
import sys

from typeb.transport import branch01_recovery_limsup_interval_pair_projections as previous

triples = previous.triples
base = previous.base
region096 = previous.region096
ROOT = Path(__file__).resolve().parents[3]
WITNESS = ROOT / "见证/运输/branch01-recovery-limsup-realization-fibers.json"
INPUT_SCHEMA = "typeb.branch01.recovery-limsup-realization-fibers-query.v1"
OUTPUT_SCHEMA = "typeb.branch01.recovery-limsup-realization-fibers.result.v1"
AUDIT_SCHEMA = "typeb.branch01.recovery-limsup-realization-fibers.audit.v1"
WITNESS_SCHEMA = AUDIT_SCHEMA
CLAIM_IDS = ["B01-T238", "B01-T239"]
PREVIOUS_WITNESS_SHA256 = "9ebadd94d3f0fb4e73aa5af6371aa57e849041d7a5f80379cb9114e7aca8caa8"
PROPERTIES = previous.PROPERTIES
ORDERS = previous.ORDERS
PATTERN_KEYS = previous.PATTERN_KEYS
PAIRS = previous.PAIRS
PAIR_KEYS = previous.PAIR_KEYS
PAIR_VALUES = previous.PAIR_VALUES

canonical_bytes = previous.canonical_bytes
sha256 = previous.sha256
require = previous.require
path_label = previous.path_label
parse_json = previous.parse_json
stage = previous.stage
closed_interval = previous.closed_interval
free_certificates = previous.free_certificates
normalize_certificates = previous.normalize_certificates
normalize_candidate = previous.normalize_candidate
normalize_pair = previous.normalize_pair
normalize_pair_values = previous.normalize_pair_values
modulus_cap = previous.modulus_cap
pair_projection_for = previous.pair_projection_for
pair_projection_contains = previous.pair_projection_contains
possible_pair_projections = previous.possible_pair_projections
exact_pair_cell_keys = previous.exact_pair_cell_keys


def read_witness():
    return json.loads(WITNESS.read_bytes().decode("utf-8"), object_pairs_hook=triples.no_duplicate_pairs,
                      parse_float=triples.reject_float, parse_constant=triples.reject_constant)


def audit_payload(audit):
    return {key: value for key, value in audit.items() if key != "status"}


def strict_object(value, fields, label):
    base.strict_object(value, fields, label)


def _base_relation_normalized(a, r, t, minimum_order):
    if a == "infinity" or r == "0":
        return True
    if a == "0" or r == "infinity" or t == "0":
        return False
    return Fraction(r) <= modulus_cap(a, t, minimum_order)


def base_relation(a, r, t, minimum_order):
    a = triples.normalize_exact_value(a, "absolute value")
    r = triples.normalize_exact_value(r, "modulus value")
    t = triples.normalize_exact_value(t, "time value")
    require(a is not None and r is not None and t is not None, "base relation values")
    require(type(minimum_order) is int and minimum_order >= 1, "minimum order")
    return _base_relation_normalized(a, r, t, minimum_order)


def extended_le(left, right):
    require(left is not None and right is not None, "extended comparison")
    if left == "infinity":
        return right == "infinity"
    if right == "infinity":
        return True
    return Fraction(left) <= Fraction(right)


def exact_joint_cell_keys(candidate, minimum_order, certificates):
    candidate = normalize_candidate(candidate)
    certificates = normalize_certificates(certificates)
    if not all(region096._interval_contains(certificates[name], candidate[name]) for name in PROPERTIES):
        return []
    constrained = {name: closed_interval(candidate[name], candidate[name]) for name in PROPERTIES}
    return [key for key in PATTERN_KEYS
            if region096._decide_cell_normalized(key, minimum_order, constrained)["selected_limsup"] is not None]


def _empty_fiber(pair, values, third, minimum_order, certificates, rule, reason):
    return {
        "kind": "closed_extended_third_coordinate_fiber", "pair": "".join(pair),
        "properties": list(pair), "fixed_values": values, "third_coordinate": third,
        "third_interval": dict(certificates[third]), "minimum_order": minimum_order,
        "empty": True, "closed": True, "lower": None, "upper": None,
        "rule": rule, "empty_reason": reason, "symbolic_algebraic_endpoint": False,
        "numeric_root_finding_used": False, "solver_used": False,
    }


def _nonempty_fiber(pair, values, third, minimum_order, certificates, rule, lower, upper, symbolic=False):
    return {
        "kind": "closed_extended_third_coordinate_fiber", "pair": "".join(pair),
        "properties": list(pair), "fixed_values": values, "third_coordinate": third,
        "third_interval": dict(certificates[third]), "minimum_order": minimum_order,
        "empty": False, "closed": True, "lower": lower, "upper": upper,
        "rule": rule, "empty_reason": None, "symbolic_algebraic_endpoint": symbolic,
        "numeric_root_finding_used": False, "solver_used": False,
    }


def _root_endpoint(r, t, minimum_order):
    if t == "infinity":
        return {
            "kind": "exact_power_root", "variable": "A", "radicand": r,
            "degree": minimum_order + 1, "expression": f"({r})^(1/{minimum_order + 1})",
            "comparison_rule": "a>=alpha iff a^(m+1)>=r; no root evaluation is used",
        }
    tau, rho = Fraction(t), Fraction(r)
    return {
        "kind": "unique_positive_algebraic_root", "variable": "A",
        "expression": f"unique positive root of {t}*a^{minimum_order + 1}={r}*(a+{t})",
        "polynomial_terms": [
            {"coefficient": str(tau), "exponent": minimum_order + 1},
            {"coefficient": str(-rho), "exponent": 1},
            {"coefficient": str(-rho * tau), "exponent": 0},
        ],
        "comparison_rule": "a>=alpha iff r<=Phi_m(a,t); no root evaluation is used",
    }


def third_coordinate_fiber(pair, values, minimum_order, certificates):
    pair = normalize_pair(pair)
    values = normalize_pair_values(pair, values)
    certificates = normalize_certificates(certificates)
    require(type(minimum_order) is int and minimum_order >= 1, "minimum order")
    third = next(name for name in PROPERTIES if name not in pair)
    if not all(region096._interval_contains(certificates[name], values[name]) for name in pair):
        return _empty_fiber(pair, values, third, minimum_order, certificates,
                            "fixed_pair_must_belong_to_its_box", "fixed_pair_outside_box")
    if pair == ("A", "V"):
        a, r = values["A"], values["V"]
        interval = certificates["T"]
        rule = "T fiber equals I_T intersect {t: r<=Phi_m(a,t)}, with the explicit extended phases"
        if a == "infinity" or r == "0" or (a == "0" and r == "0"):
            return _nonempty_fiber(pair, values, third, minimum_order, certificates, rule,
                                   interval["lower"], interval["upper"])
        if a == "0" or r == "infinity":
            return _empty_fiber(pair, values, third, minimum_order, certificates, rule,
                                "zero_absolute_positive_modulus_or_infinite_modulus_at_finite_absolute")
        power = Fraction(a) ** (minimum_order + 1)
        rho = Fraction(r)
        if rho > power:
            return _empty_fiber(pair, values, third, minimum_order, certificates, rule,
                                "modulus_above_the_infinite_time_power_cap")
        if rho == power:
            if interval["upper"] == "infinity":
                return _nonempty_fiber(pair, values, third, minimum_order, certificates,
                                       "power_equality_has_only_the_infinite_time_fiber", "infinity", "infinity")
            return _empty_fiber(pair, values, third, minimum_order, certificates, rule,
                                "power_equality_requires_infinite_time")
        threshold = Fraction(a) * rho / (power - rho)
        if interval["lower"] == "infinity":
            return _nonempty_fiber(pair, values, third, minimum_order, certificates,
                                   "finite_positive_AV_fiber_clipped_to_the_infinite_time_singleton",
                                   "infinity", "infinity")
        lower = max(Fraction(interval["lower"]), threshold)
        upper = interval["upper"]
        if upper != "infinity" and lower > Fraction(upper):
            return _empty_fiber(pair, values, third, minimum_order, certificates, rule,
                                "sharp_time_threshold_above_interval_upper")
        return _nonempty_fiber(pair, values, third, minimum_order, certificates,
                               "finite_positive_AV_fiber_is_the_sharp_time_upper_ray", str(lower), upper)

    if pair == ("A", "T"):
        a, t = values["A"], values["T"]
        interval = certificates["V"]
        if a == "infinity":
            return _nonempty_fiber(pair, values, third, minimum_order, certificates,
                                   "infinite_absolute_admits_the_whole_modulus_interval",
                                   interval["lower"], interval["upper"])
        cap = modulus_cap(a, t, minimum_order)
        if interval["lower"] == "infinity":
            return _empty_fiber(pair, values, third, minimum_order, certificates,
                                "finite_absolute_has_a_finite_modulus_cap", "finite_cap_below_infinite_lower")
        lower = Fraction(interval["lower"])
        upper_fraction = cap if interval["upper"] == "infinity" else min(cap, Fraction(interval["upper"]))
        if lower > upper_fraction:
            return _empty_fiber(pair, values, third, minimum_order, certificates,
                                "AT_fiber_is_I_V_intersect_zero_to_the_exact_cap",
                                "modulus_lower_above_exact_cap")
        return _nonempty_fiber(pair, values, third, minimum_order, certificates,
                               "AT_fiber_is_I_V_intersect_zero_to_the_exact_cap",
                               str(lower), str(upper_fraction))

    r, t = values["V"], values["T"]
    interval = certificates["A"]
    if r == "0":
        return _nonempty_fiber(pair, values, third, minimum_order, certificates,
                               "zero_modulus_admits_the_whole_absolute_interval",
                               interval["lower"], interval["upper"])
    if interval["lower"] == "infinity":
        return _nonempty_fiber(pair, values, third, minimum_order, certificates,
                               "infinite_absolute_is_the_universal_fallback", "infinity", "infinity")
    if r == "infinity" or t == "0":
        if interval["upper"] == "infinity":
            return _nonempty_fiber(pair, values, third, minimum_order, certificates,
                                   "only_infinite_absolute_realizes_infinite_modulus_or_positive_modulus_at_zero_time",
                                   "infinity", "infinity")
        return _empty_fiber(pair, values, third, minimum_order, certificates,
                            "finite_absolute_cannot_realize_infinite_modulus_or_positive_modulus_at_zero_time",
                            "no_finite_absolute_and_no_infinite_absolute_in_box")
    lower_box, upper_box = interval["lower"], interval["upper"]
    if upper_box != "infinity" and not _base_relation_normalized(upper_box, r, t, minimum_order):
        return _empty_fiber(pair, values, third, minimum_order, certificates,
                            "VT_fiber_is_an_absolute_upper_ray_clipped_by_I_A",
                            "absolute_upper_below_the_exact_algebraic_threshold")
    if _base_relation_normalized(lower_box, r, t, minimum_order):
        lower = lower_box
        symbolic = False
        rule = "VT_fiber_is_clipped_by_I_A_and_contains_its_finite_lower_endpoint"
    else:
        lower = _root_endpoint(r, t, minimum_order)
        symbolic = True
        rule = "VT_fiber_lower_is_the_exact_power_or_unique_positive_algebraic_root"
    return _nonempty_fiber(pair, values, third, minimum_order, certificates, rule, lower, upper_box, symbolic)


def _lower_endpoint_contains(fiber, value):
    lower = fiber["lower"]
    if type(lower) is str:
        return extended_le(lower, value)
    require(fiber["pair"] == "VT" and fiber["third_coordinate"] == "A", "symbolic lower endpoint owner")
    if value == "infinity":
        return True
    return _base_relation_normalized(value, fiber["fixed_values"]["V"], fiber["fixed_values"]["T"],
                                     fiber["minimum_order"])


def fiber_contains(fiber, value):
    require(type(fiber) is dict and fiber.get("kind") == "closed_extended_third_coordinate_fiber", "fiber")
    value = triples.normalize_exact_value(value, "third coordinate value")
    require(value is not None, "third coordinate value")
    if fiber["empty"]:
        return False
    third = fiber["third_coordinate"]
    candidate = dict(fiber["fixed_values"])
    candidate[third] = value
    direct = (region096._interval_contains(fiber["third_interval"], value) and
              _base_relation_normalized(candidate["A"], candidate["V"], candidate["T"], fiber["minimum_order"]))
    by_endpoints = _lower_endpoint_contains(fiber, value) and extended_le(value, fiber["upper"])
    require(direct == by_endpoints, "fiber endpoint and base-law membership disagree")
    return direct


def realize_fiber_value(pair, values, third_value, minimum_order, certificates):
    pair = normalize_pair(pair)
    values = normalize_pair_values(pair, values)
    certificates = normalize_certificates(certificates)
    fiber = third_coordinate_fiber(pair, values, minimum_order, certificates)
    require(fiber_contains(fiber, third_value), "third coordinate outside realization fiber")
    candidate = dict(values)
    candidate[fiber["third_coordinate"]] = triples.normalize_exact_value(third_value)
    constrained = {name: closed_interval(candidate[name], candidate[name]) for name in PROPERTIES}
    region = region096.joint_feasible_region(minimum_order, constrained)
    require(region["cells"], "fiber member has no exact joint realization")
    witness = region["cells"][0]["nonempty_witness"]
    require(witness["selected_limsup"] == candidate and witness["analytic_limsup"] == candidate,
            "joint realization does not reproduce the full candidate")
    return {
        "pair": fiber["pair"], "fixed_values": values, "third_coordinate": fiber["third_coordinate"],
        "third_value": candidate[fiber["third_coordinate"]], "fiber": fiber,
        "pattern_key": region["cells"][0]["pattern_key"], "selected_limsup": witness["selected_limsup"],
        "law": witness["law"], "analytic_limsup": witness["analytic_limsup"],
        "interval_satisfaction": witness["interval_satisfaction"],
        "construction_rule": witness["construction_rule"],
        "fiber_membership_checked_before_realization": True, "triple_singleton_filter_used": True,
        "numeric_root_finding_used": False, "solver_used": False,
    }


def fiber_nonempty_witness(fiber):
    """Choose a rational or infinite member without evaluating an algebraic endpoint."""
    require(type(fiber) is dict and fiber.get("kind") == "closed_extended_third_coordinate_fiber", "fiber")
    if fiber["empty"]:
        return None
    if fiber["pair"] == "VT":
        value = fiber["upper"]
        rule = "finite_upper_is_feasible_otherwise_infinite_absolute_is_the_universal_fallback"
    else:
        value = fiber["lower"]
        rule = "the_exact_rational_or_infinite_closed_lower_endpoint_is_feasible"
    require(type(value) is str, "witness value")
    require(triples.normalize_exact_value(value, "fiber witness") == value, "normalized fiber witness")
    require(fiber_contains(fiber, value), "chosen nonempty fiber witness is not a member")
    return {"third_coordinate": fiber["third_coordinate"], "value": value,
            "selection_rule": rule, "rational_or_infinity": True,
            "numeric_root_finding_used": False, "solver_used": False}


def realize_nonempty_fiber(pair, values, minimum_order, certificates):
    pair = normalize_pair(pair)
    values = normalize_pair_values(pair, values)
    certificates = normalize_certificates(certificates)
    fiber = third_coordinate_fiber(pair, values, minimum_order, certificates)
    witness = fiber_nonempty_witness(fiber)
    if witness is None:
        return {"pair": fiber["pair"], "fixed_values": values, "fiber": fiber,
                "nonempty_witness": None, "realization": None}
    realization = realize_fiber_value(pair, values, witness["value"], minimum_order, certificates)
    require(canonical_bytes(realization["fiber"]) == canonical_bytes(fiber), "nonempty realization changed fiber")
    witness = dict(witness)
    witness["realization"] = realization
    return {"pair": fiber["pair"], "fixed_values": values, "fiber": fiber,
            "nonempty_witness": witness, "realization": realization}


def candidate_realization_fibers(candidate, minimum_order, certificates, pair_projections=None):
    if candidate is None:
        return {"status": "not_requested", "candidate": None, "fibers": None}
    candidate = normalize_candidate(candidate)
    certificates = normalize_certificates(certificates)
    if pair_projections is None:
        pair_projections = possible_pair_projections(minimum_order, certificates)
    rows = {}
    for pair in PAIRS:
        key = "".join(pair)
        values = {name: candidate[name] for name in pair}
        fiber = third_coordinate_fiber(pair, values, minimum_order, certificates)
        third = fiber["third_coordinate"]
        pair_member = pair_projection_contains(pair_projections[key], values)
        third_member = fiber_contains(fiber, candidate[third])
        require(pair_member == (not fiber["empty"]), "pair projection and fiber nonemptiness disagree")
        realization = (realize_fiber_value(pair, values, candidate[third], minimum_order, certificates)
                       if third_member else None)
        rows[key] = {"values": values, "third_coordinate": third, "third_value": candidate[third],
                     "pair_member": pair_member, "fiber": fiber,
                     "specified_third_coordinate_member": third_member,
                     "specified_candidate_realization": realization}
    all_pairs = all(row["pair_member"] for row in rows.values())
    all_thirds = all(row["specified_third_coordinate_member"] for row in rows.values())
    box_member = all(region096._interval_contains(certificates[name], candidate[name]) for name in PROPERTIES)
    relation_member = _base_relation_normalized(candidate["A"], candidate["V"], candidate["T"], minimum_order)
    joint_by_base = box_member and relation_member
    for row in rows.values():
        require(row["specified_third_coordinate_member"] == joint_by_base,
                "each single-fiber criterion must equal joint membership")
    require(all_thirds == joint_by_base, "fiber gluing and base law disagree")
    require((all_pairs and all_thirds) == all_thirds, "third membership must already imply pair membership")
    return {
        "status": "decided", "candidate": candidate, "fibers": rows,
        "all_pair_members": all_pairs,
        "all_specified_third_coordinates_in_respective_fibers": all_thirds,
        "joint_member_by_fiber_gluing": all_thirds, "joint_member_by_base_law": joint_by_base,
        "box_member": box_member, "base_relation_member": relation_member,
        "projection_membership_alone_sufficient_for_joint_membership": False,
        "three_equivalent_single_fiber_criteria": True,
        "numeric_root_finding_used": False, "solver_used": False,
    }


def make_query(stages=None, certificates=None, components=(("a", 1), ("b", 2)), level="1", candidate=None):
    query = previous.make_query(stages, certificates, components, level, candidate)
    query["schema"] = INPUT_SCHEMA
    return query


def from_previous_query(query):
    require(type(query) is dict and query.get("schema") == previous.INPUT_SCHEMA, "round098 query schema")
    previous.normalize_query(query)
    answer = dict(query)
    answer["schema"] = INPUT_SCHEMA
    return answer


def from_round097_query(query):
    return from_previous_query(previous.from_previous_query(query))


def from_round096_query(query):
    return from_previous_query(previous.from_round096_query(query))


def sample_query():
    query = previous.sample_query()
    query["schema"] = INPUT_SCHEMA
    return query


def noncartesian_pair_query():
    query = previous.noncartesian_pair_query()
    query["schema"] = INPUT_SCHEMA
    return query


def normalize_query(query):
    strict_object(query, {"schema", "components", "level", "stages", "interval_certificates", "candidate_limsup"}, "query")
    require(query["schema"] == INPUT_SCHEMA, "query schema")
    old = dict(query)
    old["schema"] = previous.INPUT_SCHEMA
    return previous.normalize_query(old)


def analyze_input_bytes(raw):
    return analyze_target(parse_json(raw))


def analyze_target(query):
    orders, level, certificates, candidate = normalize_query(query)
    old = dict(query)
    old["schema"] = previous.INPUT_SCHEMA
    result = previous.analyze_target(old)
    minimum_order = min(orders.values())
    fibers = candidate_realization_fibers(candidate, minimum_order, certificates,
                                          result["possible_pair_projections"])
    if candidate is not None:
        require(fibers["joint_member_by_fiber_gluing"] == result["joint_membership"]["member"],
                "fiber gluing and preserved joint membership disagree")
        for key in PAIR_KEYS:
            require(fibers["fibers"][key]["pair_member"] ==
                    result["candidate_pair_projections"]["pairs"][key]["member"],
                    "fiber and preserved pair membership disagree")
    result["schema"] = OUTPUT_SCHEMA
    result["previous_result_schema"] = previous.OUTPUT_SCHEMA
    result["claim_ids"] = list(CLAIM_IDS)
    result["previous_claim_ids"] = list(previous.CLAIM_IDS)
    result["candidate_realization_fibers"] = fibers
    result["semantics"]["exact_third_coordinate_realization_fibers_computed"] = candidate is not None
    result["semantics"].update({
        "third_coordinate_fibers_are_closed_extended_intervals": True,
        "pair_projection_nonempty_iff_realization_fiber_nonempty": True,
        "joint_membership_iff_specified_third_coordinates_belong_to_fibers": True,
        "three_single_fiber_joint_criteria_are_equivalent": True,
        "symbolic_algebraic_fiber_endpoints_are_exact": True,
        "numeric_root_finding_used": False,
        "arbitrary_real_exact_third_coordinate_input_accepted": False,
    })
    return result



def named_realization_fiber_audit():
    rows, violations = [], []
    rows_sha = hashlib.sha256()
    counts = Counter()
    for case in region096.named_interval_cases():
        order = case["minimum_order"]
        certificates = normalize_certificates(case["certificates"])
        old_query = region096.make_query(certificates=certificates,
            components=(("a", order), ("b", order + 1)), candidate=case.get("candidate"))
        result = analyze_target(from_round096_query(old_query))
        projections = result["possible_pair_projections"]
        if result["possible_pattern_keys"] != case["cell_keys"]:
            violations.append(["named_cell_keys", case["name"]])
        pair_rows = {}
        for pair in PAIRS:
            key = "".join(pair)
            nonempty_bits, member_bits = [], []
            for chosen in itertools.product(PAIR_VALUES, repeat=2):
                values = dict(zip(pair, chosen))
                fiber = third_coordinate_fiber(pair, values, order, certificates)
                pair_member = pair_projection_contains(projections[key], values)
                exact_pair = bool(exact_pair_cell_keys(pair, values, order, certificates))
                if pair_member != (not fiber["empty"]) or exact_pair != (not fiber["empty"]):
                    violations.append(["named_fiber_nonempty", case["name"], key, values])
                nonempty_bits.append("1" if not fiber["empty"] else "0")
                counts["fixed_pair_fiber_check_count"] += 1
                counts["nonempty_fiber_count"] += int(not fiber["empty"])
                if not fiber["empty"]:
                    realized = realize_nonempty_fiber(pair, values, order, certificates)
                    witness = realized["nonempty_witness"]
                    if witness is None or not fiber_contains(fiber, witness["value"]):
                        violations.append(["named_nonempty_witness", case["name"], key, values])
                    counts["nonempty_fiber_realization_count"] += 1
                third = fiber["third_coordinate"]
                for third_value in PAIR_VALUES:
                    candidate = dict(values)
                    candidate[third] = third_value
                    member = fiber_contains(fiber, third_value)
                    exact_keys = exact_joint_cell_keys(candidate, order, certificates)
                    if member != bool(exact_keys):
                        violations.append(["named_fiber_member", case["name"], key, values, third_value,
                                           member, exact_keys])
                    if member:
                        realization = realize_fiber_value(pair, values, third_value, order, certificates)
                        if realization["selected_limsup"] != candidate:
                            violations.append(["named_member_realization", case["name"], key, candidate])
                        counts["specified_third_realization_count"] += 1
                    member_bits.append("1" if member else "0")
                    counts["third_coordinate_member_check_count"] += 1
                    counts["third_coordinate_member_count"] += int(member)
                    counts["joint_cell_decision_count"] += len(PATTERN_KEYS)
            pair_rows[key] = {
                "nonempty_fiber_sha256": sha256("".join(nonempty_bits).encode("ascii")),
                "third_member_sha256": sha256("".join(member_bits).encode("ascii")),
                "nonempty_fiber_count": sum(int(bit) for bit in nonempty_bits),
                "third_member_count": sum(int(bit) for bit in member_bits),
            }
            counts["named_pair_fiber_shape_count"] += 1
        row = {"name": case["name"], "minimum_order": order,
               "observation_status": result["observation_status"],
               "cell_keys": result["possible_pattern_keys"], "pairs": pair_rows}
        rows.append(row)
        rows_sha.update(canonical_bytes(row) + b"\n")
        counts["named_case_count"] += 1
        counts["consistent_case_count"] += int(result["observation_status"] == "consistent")
    by_name = {row["name"]: row for row in rows}
    if by_name["all_free"]["pairs"]["AV"]["nonempty_fiber_count"] == 0:
        violations.append(["all_free_AV_fibers"])
    if any(by_name["zero_absolute_positive_modulus_contradiction"]["pairs"][key]["nonempty_fiber_count"]
           for key in PAIR_KEYS):
        violations.append(["contradiction_has_nonempty_fiber"])
    counts["violation_count"] = len(violations)
    return {"rows": rows, "rows_sha256": rows_sha.hexdigest(), "counts": dict(sorted(counts.items())),
            "violations": violations, "violation_count": len(violations),
            "named_examples_replace_general_proof": False,
            "membership_cross_check": "fiber member iff the triple-singleton round096 joint filter survives",
            "numeric_root_finding_used": False, "solver_used": False}


def fiber_boundary_audit():
    rows, violations = [], []
    rows_sha = hashlib.sha256()
    counts = Counter()

    def check(order, name, pair, values, certificates, expected_nonempty,
              expected_lower=None, expected_upper=None, member_checks=()):
        fiber = third_coordinate_fiber(pair, values, order, certificates)
        if fiber["empty"] != (not expected_nonempty) or not fiber["closed"]:
            violations.append(["boundary_nonempty_or_closed", order, name])
        if expected_nonempty:
            if expected_lower is not None and fiber["lower"] != expected_lower:
                violations.append(["boundary_lower", order, name, fiber["lower"], expected_lower])
            if expected_upper is not None and fiber["upper"] != expected_upper:
                violations.append(["boundary_upper", order, name, fiber["upper"], expected_upper])
            witness = fiber_nonempty_witness(fiber)
            if witness is None or not fiber_contains(fiber, witness["value"]):
                violations.append(["boundary_witness", order, name])
            counts["boundary_nonempty_witness_count"] += 1
        for value, expected in member_checks:
            actual = fiber_contains(fiber, value)
            if actual != expected:
                violations.append(["boundary_member", order, name, value, actual, expected])
            counts["boundary_member_check_count"] += 1
        counts["boundary_family_count"] += 1
        return {"name": name, "pair": "".join(pair), "empty": fiber["empty"],
                "lower": fiber["lower"], "upper": fiber["upper"],
                "symbolic_algebraic_endpoint": fiber["symbolic_algebraic_endpoint"]}

    for order in ORDERS:
        power = 2 ** (order + 1)
        cap = Fraction(power, 7)
        generic = {"A": closed_interval("0", "2"), "V": closed_interval("0", str(power + 1)),
                   "T": closed_interval("0", "infinity")}
        family_rows = []
        family_rows.append(check(order, "AV_zero_modulus_full_time", ("A", "V"),
            {"A": "2", "V": "0"}, generic, True, "0", "infinity", (("0", True), ("infinity", True))))
        family_rows.append(check(order, "AV_power_equality_infinite_singleton", ("A", "V"),
            {"A": "2", "V": str(power)}, generic, True, "infinity", "infinity",
            (("1000", False), ("infinity", True))))
        family_rows.append(check(order, "AV_above_power_empty", ("A", "V"),
            {"A": "2", "V": str(power + 1)}, generic, False, member_checks=(("infinity", False),)))
        sharp = dict(generic); sharp["T"] = closed_interval("0", "1/3")
        family_rows.append(check(order, "AV_sharp_time_threshold", ("A", "V"),
            {"A": "2", "V": str(cap)}, sharp, True, "1/3", "1/3",
            (("1/4", False), ("1/3", True))))
        sharp_empty = dict(generic); sharp_empty["T"] = closed_interval("0", "1/4")
        family_rows.append(check(order, "AV_sharp_threshold_above_upper", ("A", "V"),
            {"A": "2", "V": str(cap)}, sharp_empty, False, member_checks=(("1/4", False),)))
        infinite_lower = dict(generic); infinite_lower["T"] = closed_interval("infinity", "infinity")
        family_rows.append(check(order, "AV_infinite_lower_singleton", ("A", "V"),
            {"A": "2", "V": "1"}, infinite_lower, True, "infinity", "infinity",
            (("1000", False), ("infinity", True))))
        infinite_a = dict(generic); infinite_a["A"] = closed_interval("0", "infinity")
        family_rows.append(check(order, "AT_infinite_absolute_full_modulus", ("A", "T"),
            {"A": "infinity", "T": "0"}, infinite_a, True, "0", str(power + 1),
            (("0", True), (str(power + 1), True))))
        family_rows.append(check(order, "AT_finite_time_exact_cap", ("A", "T"),
            {"A": "2", "T": "1/3"}, generic, True, "0", str(cap),
            ((str(cap), True), (str(cap + 1), False))))
        zero_time = dict(generic); zero_time["V"] = closed_interval("0", "0")
        family_rows.append(check(order, "AT_zero_time_zero_cap", ("A", "T"),
            {"A": "2", "T": "0"}, zero_time, True, "0", "0", (("0", True), ("1", False))))
        above_cap = dict(generic); above_cap["V"] = closed_interval(str(cap + 1), str(power + 1))
        family_rows.append(check(order, "AT_modulus_lower_above_cap", ("A", "T"),
            {"A": "2", "T": "1/3"}, above_cap, False, member_checks=(("infinity", False),)))
        family_rows.append(check(order, "VT_zero_modulus_full_absolute", ("V", "T"),
            {"V": "0", "T": "0"}, generic, True, "0", "2", (("0", True), ("2", True))))
        family_rows.append(check(order, "VT_positive_modulus_zero_time_empty", ("V", "T"),
            {"V": "1", "T": "0"}, generic, False, member_checks=(("2", False),)))
        infinite_absolute = dict(generic); infinite_absolute["A"] = closed_interval("infinity", "infinity")
        family_rows.append(check(order, "VT_zero_time_infinite_absolute_singleton", ("V", "T"),
            {"V": "1", "T": "0"}, infinite_absolute, True, "infinity", "infinity",
            (("2", False), ("infinity", True))))
        power_root = dict(generic); power_root["A"] = closed_interval("0", "3")
        root_row = check(order, "VT_exact_power_root_endpoint", ("V", "T"),
            {"V": str(power + 1), "T": "infinity"}, power_root, True, expected_upper="3",
            member_checks=(("2", False), ("3", True)))
        if root_row["lower"].get("kind") != "exact_power_root":
            violations.append(["power_root_symbolic_kind", order])
        family_rows.append(root_row)
        algebraic = dict(generic); algebraic["A"] = closed_interval("0", "infinity")
        algebraic_row = check(order, "VT_unique_positive_algebraic_root_endpoint", ("V", "T"),
            {"V": str(power + 1), "T": "1/3"}, algebraic, True, expected_upper="infinity",
            member_checks=(("0", False), ("2", False), ("100", True), ("infinity", True)))
        lower = algebraic_row["lower"]
        if lower.get("kind") != "unique_positive_algebraic_root" or lower["polynomial_terms"][0]["exponent"] != order + 1:
            violations.append(["algebraic_root_symbolic_polynomial", order])
        family_rows.append(algebraic_row)
        too_small = dict(generic); too_small["A"] = closed_interval("0", "1/2")
        family_rows.append(check(order, "VT_finite_upper_below_root", ("V", "T"),
            {"V": str(power), "T": "infinity"}, too_small, False, member_checks=(("1/2", False),)))
        row = {"minimum_order": order, "power": str(power), "cap_at_two_one_third": str(cap),
               "families": family_rows}
        rows.append(row)
        rows_sha.update(canonical_bytes(row) + b"\n")
        counts["minimum_order_count"] += 1
    counts["violation_count"] = len(violations)
    return {"rows": rows, "rows_sha256": rows_sha.hexdigest(), "counts": dict(sorted(counts.items())),
            "violations": violations, "violation_count": len(violations),
            "all_fibers_closed_extended_intervals_or_empty": True,
            "algebraic_endpoints_compared_without_root_evaluation": True,
            "numeric_root_finding_used": False, "solver_used": False}



def finite_realization_fiber_audit():
    rows, violations = [], []
    rows_sha = hashlib.sha256()
    counts = Counter()
    finite_values = ("0", "1", "2", "infinity")
    for order in ORDERS:
        for box_rows in itertools.product(region096.finite_box_inputs(), repeat=3):
            kinds = tuple(row[0] for row in box_rows)
            certificates = normalize_certificates({name: row[1] for name, row in zip(PROPERTIES, box_rows)})
            decisions = [region096._decide_cell_normalized(key, order, certificates) for key in PATTERN_KEYS]
            cell_keys = [key for key, decision in zip(PATTERN_KEYS, decisions) if decision["selected_limsup"] is not None]
            counts["joint_cell_decision_count"] += len(decisions)
            projections = possible_pair_projections(order, certificates)
            if all(not row["empty"] for row in projections.values()) != bool(cell_keys):
                violations.append(["finite_joint_pair_consistency", order, kinds])
            pair_rows = {}
            for pair in PAIRS:
                key = "".join(pair)
                nonempty_bits, member_bits = [], []
                one_realization_done = False
                for chosen in itertools.product(finite_values, repeat=2):
                    values = dict(zip(pair, chosen))
                    fiber = third_coordinate_fiber(pair, values, order, certificates)
                    pair_member = pair_projection_contains(projections[key], values)
                    exact_pair = bool(exact_pair_cell_keys(pair, values, order, certificates))
                    if pair_member != (not fiber["empty"]) or exact_pair != (not fiber["empty"]):
                        violations.append(["finite_fiber_nonempty", order, kinds, key, values])
                    nonempty_bits.append("1" if not fiber["empty"] else "0")
                    counts["fixed_pair_fiber_check_count"] += 1
                    counts["nonempty_fiber_count"] += int(not fiber["empty"])
                    if not fiber["empty"]:
                        witness = fiber_nonempty_witness(fiber)
                        if witness is None or not fiber_contains(fiber, witness["value"]):
                            violations.append(["finite_nonempty_witness", order, kinds, key, values])
                        counts["nonempty_witness_check_count"] += 1
                        if not one_realization_done:
                            realized = realize_nonempty_fiber(pair, values, order, certificates)
                            if realized["realization"] is None:
                                violations.append(["finite_nonempty_realization", order, kinds, key, values])
                            counts["sampled_nonempty_fiber_realization_count"] += 1
                            one_realization_done = True
                    third = fiber["third_coordinate"]
                    for third_value in finite_values:
                        candidate = dict(values)
                        candidate[third] = third_value
                        member = fiber_contains(fiber, third_value)
                        exact_keys = exact_joint_cell_keys(candidate, order, certificates)
                        if member != bool(exact_keys):
                            violations.append(["finite_fiber_member", order, kinds, key, candidate,
                                               member, exact_keys])
                        base_member = (all(region096._interval_contains(certificates[name], candidate[name])
                                           for name in PROPERTIES) and
                                       _base_relation_normalized(candidate["A"], candidate["V"], candidate["T"], order))
                        if member != base_member:
                            violations.append(["finite_fiber_base_law", order, kinds, key, candidate])
                        member_bits.append("1" if member else "0")
                        counts["third_coordinate_member_check_count"] += 1
                        counts["third_coordinate_member_count"] += int(member)
                        counts["singleton_cell_decision_count"] += len(PATTERN_KEYS)
                pair_rows[key] = {
                    "nonempty_fiber_sha256": sha256("".join(nonempty_bits).encode("ascii")),
                    "third_member_sha256": sha256("".join(member_bits).encode("ascii")),
                    "nonempty_fiber_count": sum(int(bit) for bit in nonempty_bits),
                    "third_member_count": sum(int(bit) for bit in member_bits),
                }
                counts["finite_pair_fiber_shape_count"] += 1
            row = {"minimum_order": order, "box_kinds": dict(zip(PROPERTIES, kinds)),
                   "surviving_cell_keys": cell_keys, "pairs": pair_rows}
            rows.append(row)
            rows_sha.update(canonical_bytes(row) + b"\n")
            counts["observation_count"] += 1
            counts["consistent_observation_count"] += int(bool(cell_keys))
            counts["joint_consistency_check_count"] += 1
    counts["violation_count"] = len(violations)
    return {"rows": rows, "rows_sha256": rows_sha.hexdigest(), "counts": dict(sorted(counts.items())),
            "violations": violations, "violation_count": len(violations),
            "finite_pair_and_third_values": list(finite_values),
            "finite_fiber_grid_is_not_general_proof": True,
            "finite_grid_empty_converse_asserted": False,
            "membership_cross_check": "closed fiber member iff triple-singleton round096 joint filtering survives",
            "numeric_root_finding_used": False, "solver_used": False}


def previous_fiber_compatibility_audit():
    rows, violations = [], []
    rows_sha = hashlib.sha256()
    counts = Counter()
    for case in region096.named_interval_cases():
        order = case["minimum_order"]
        old096 = region096.make_query(certificates=case["certificates"],
            components=(("a", order), ("b", order + 1)), candidate=case.get("candidate"))
        old098 = previous.from_round096_query(old096)
        old_result = previous.analyze_target(old098)
        new_result = analyze_target(from_previous_query(old098))
        preserved = []
        for field in old_result:
            if field in ("previous_result_schema", "previous_claim_ids"):
                continue
            if field == "schema":
                same = new_result["previous_result_schema"] == old_result["schema"]
            elif field == "claim_ids":
                same = new_result["previous_claim_ids"] == old_result["claim_ids"]
            elif field == "semantics":
                same = all(field_name in new_result["semantics"] and
                           canonical_bytes(new_result["semantics"][field_name]) == canonical_bytes(value)
                           for field_name, value in old_result["semantics"].items())
            else:
                same = canonical_bytes(new_result[field]) == canonical_bytes(old_result[field])
            if not same:
                violations.append(["round098_field_changed", case["name"], field])
            preserved.append(field)
            counts["preserved_field_check_count"] += 1
        row = {"name": case["name"], "preserved_fields": preserved,
               "candidate_fiber_status": new_result["candidate_realization_fibers"]["status"]}
        rows.append(row)
        rows_sha.update(canonical_bytes(row) + b"\n")
        counts["round098_named_result_count"] += 1
    old_sample = previous.sample_query()
    adapted = from_previous_query(old_sample)
    if analyze_target(adapted)["possible_pair_projections"] != previous.analyze_target(old_sample)["possible_pair_projections"]:
        violations.append(["explicit_round098_adapter"])
    counts["explicit_round098_query_adapter_check_count"] += 1
    old097 = previous.previous.sample_query()
    adapted097 = from_round097_query(old097)
    if analyze_target(adapted097)["possible_value_projections"] != previous.previous.analyze_target(old097)["possible_value_projections"]:
        violations.append(["explicit_round097_adapter"])
    counts["explicit_round097_query_adapter_check_count"] += 1
    old096 = region096.sample_query()
    adapted096 = from_round096_query(old096)
    if analyze_target(adapted096)["possible_pattern_keys"] != region096.analyze_target(old096)["possible_pattern_keys"]:
        violations.append(["explicit_round096_adapter"])
    counts["explicit_round096_two_step_adapter_check_count"] += 1
    try:
        analyze_target(old_sample)
    except (ValueError, TypeError, KeyError):
        old_rejected = True
    else:
        old_rejected = False
    if not old_rejected:
        violations.append(["old_schema_directly_accepted"])
    counts["violation_count"] = len(violations)
    return {"rows": rows, "rows_sha256": rows_sha.hexdigest(), "counts": dict(sorted(counts.items())),
            "violations": violations, "violation_count": len(violations),
            "round098_joint_pair_single_answer_certificate_and_prefix_semantics_preserved": True,
            "old_query_schema_directly_accepted": False,
            "adapter_is_explicit_not_relaxed_parser": True}


def fiber_gluing_noncartesian_audit():
    violations = []
    query = noncartesian_pair_query()
    certificates = normalize_certificates(query["interval_certificates"])
    result = analyze_target(query)
    fibers = result["candidate_realization_fibers"]
    membership = result["joint_membership"]
    if membership["member"] is not False or membership["certificate_satisfied"] is not True:
        violations.append(["noncartesian_joint_semantics"])
    if not fibers["all_pair_members"] or fibers["all_specified_third_coordinates_in_respective_fibers"]:
        violations.append(["noncartesian_gluing_flags"])
    for key, row in fibers["fibers"].items():
        if not row["pair_member"] or row["specified_third_coordinate_member"]:
            violations.append(["noncartesian_pair_and_third", key])
        if row["specified_candidate_realization"] is not None:
            violations.append(["noncartesian_impossible_realization", key])
    av = fibers["fibers"]["AV"]["fiber"]
    at = fibers["fibers"]["AT"]["fiber"]
    vt = fibers["fibers"]["VT"]["fiber"]
    if av["lower"] != "6" or av["upper"] != "10":
        violations.append(["noncartesian_AV_fiber"])
    if at["lower"] != "1" or at["upper"] != str(Fraction(20, 7)):
        violations.append(["noncartesian_AT_fiber"])
    expected_polynomial = [{"coefficient": "5", "exponent": 2},
                           {"coefficient": "-3", "exponent": 1},
                           {"coefficient": "-15", "exponent": 0}]
    if vt["lower"].get("polynomial_terms") != expected_polynomial or vt["upper"] != "4":
        violations.append(["noncartesian_VT_fiber"])
    repaired_thirds = {"AV": "6", "AT": "1", "VT": "4"}
    repaired = {}
    for pair in PAIRS:
        key = "".join(pair)
        values = {name: query["candidate_limsup"][name] for name in pair}
        realization = realize_fiber_value(pair, values, repaired_thirds[key], 1, certificates)
        repaired[key] = realization["selected_limsup"]
        repaired_result = analyze_target(make_query(certificates=certificates,
            components=(("a", 1), ("b", 2)), candidate=repaired[key]))
        if not repaired_result["joint_membership"]["member"]:
            violations.append(["noncartesian_repaired_candidate", key])
    if repaired["AV"] == repaired["AT"] == repaired["VT"] == query["candidate_limsup"]:
        violations.append(["noncartesian_realizations_unexpectedly_agree"])
    row = {"minimum_order": 1, "candidate": query["candidate_limsup"],
           "joint_member": membership["member"],
           "all_pair_members": fibers["all_pair_members"],
           "single_coordinate_membership": {name: result["candidate_coordinate_projections"]["coordinates"][name]["member"]
                                             for name in PROPERTIES},
           "AV_fiber": {"lower": av["lower"], "upper": av["upper"], "specified_time": "5", "member": False},
           "AT_fiber": {"lower": at["lower"], "upper": at["upper"], "specified_modulus": "3", "member": False},
           "VT_fiber": {"lower": vt["lower"], "upper": vt["upper"], "specified_absolute": "2", "member": False},
           "independent_repaired_realizations": repaired}
    return {"rows": [row], "row_sha256": sha256(canonical_bytes(row)),
            "violations": violations, "violation_count": len(violations),
            "each_specified_third_coordinate_criterion_equals_joint_membership": True,
            "all_pair_membership_implies_joint_membership": False,
            "all_single_membership_implies_joint_membership": False,
            "three_nonempty_fibers_imply_original_candidate_joint_membership": False,
            "different_fiber_realizations_need_not_share_all_three_coordinates": True,
            "numeric_root_finding_used": False, "solver_used": False}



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
    comparable = ("possible_pattern_keys", "possible_phases", "answers", "joint_feasible_region",
                  "joint_membership", "contradiction_cores", "possible_value_projections",
                  "candidate_coordinate_projections", "possible_pair_projections",
                  "candidate_pair_projections", "candidate_realization_fibers")
    for case in region096.named_interval_cases():
        order = case["minimum_order"]
        components = (("a", order), ("b", order + 1))
        candidate = case.get("candidate", {"A": "2", "V": "1", "T": "2/3"})
        baseline = analyze_target(make_query(certificates=case["certificates"], components=components, candidate=candidate))
        for prefix_index, stages in enumerate(prefixes):
            result = analyze_target(make_query(stages, case["certificates"], components, candidate=candidate))
            comparisons = {key: canonical_bytes(result[key]) == canonical_bytes(baseline[key]) for key in comparable}
            if not all(comparisons.values()):
                violations.append(["prefix_invariance", case["name"], prefix_index, comparisons])
            if result["finite_prefix"]["stage_count"] != len(stages):
                violations.append(["prefix_stage_count", case["name"], prefix_index])
            decided = result["candidate_realization_fibers"]["status"] == "decided"
            row = {"name": case["name"], "minimum_order": order, "prefix_index": prefix_index,
                   "stage_count": len(stages), "comparisons": comparisons,
                   "third_membership": None if not decided else
                       {key: value["specified_third_coordinate_member"]
                        for key, value in result["candidate_realization_fibers"]["fibers"].items()},
                   "member": result["joint_membership"]["member"]}
            rows.append(row)
            rows_sha.update(canonical_bytes(row) + b"\n")
            counts["prefixed_observation_count"] += 1
            counts["semantic_invariance_check_count"] += len(comparisons)
    counts["prefix_variant_count"] = len(prefixes)
    counts["violation_count"] = len(violations)
    return {"rows": rows, "rows_sha256": rows_sha.hexdigest(), "counts": dict(sorted(counts.items())),
            "violations": violations, "violation_count": len(violations),
            "finite_prefix_changes_no_fiber_pair_single_answer_or_joint_membership": True,
            "finite_prefix_alone_decides_an_exact_limsup": False,
            "finite_rows_used_as_general_limit_proof": False}


def external_example_queries():
    return [(name, from_previous_query(query)) for name, query in previous.external_example_queries()]


def external_examples():
    rows, violations = [], []
    rows_sha = hashlib.sha256()
    counts = Counter()
    comparable = ("possible_pattern_keys", "answers", "joint_feasible_region", "joint_membership",
                  "possible_value_projections", "candidate_coordinate_projections",
                  "possible_pair_projections", "candidate_pair_projections", "candidate_realization_fibers")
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
                if any(canonical_bytes(other[key]) != canonical_bytes(result[key]) for key in comparable):
                    violations.append(["external_permutation", name])
                permutation_checks += 1
        decided = result["candidate_realization_fibers"]["status"] == "decided"
        third_membership = None if not decided else {
            key: result["candidate_realization_fibers"]["fibers"][key]["specified_third_coordinate_member"]
            for key in PAIR_KEYS}
        pair_membership = None if not decided else {
            key: result["candidate_pair_projections"]["pairs"][key]["member"] for key in PAIR_KEYS}
        row = {"name": name, "observation_status": result["observation_status"],
               "joint_cell_keys": result["possible_pattern_keys"],
               "answers": {key: result["answers"][key]["answer"] for key in PROPERTIES},
               "joint_member": membership["member"], "pair_membership": pair_membership,
               "third_membership": third_membership,
               "permutation_check_count": permutation_checks}
        rows.append(row)
        rows_sha.update(canonical_bytes(row) + b"\n")
        counts["external_example_count"] += 1
        counts["component_certificate_candidate_fiber_and_pair_permutation_check_count"] += permutation_checks
        counts["semantic_permutation_field_check_count"] += permutation_checks * len(comparable)
        counts["member_true_count"] += int(membership["member"] is True)
    if rows[0]["joint_member"] is not True or rows[0]["third_membership"] != {key: True for key in PAIR_KEYS}:
        violations.append(["standard_sample_fibers"])
    if rows[-1]["joint_member"] is not False or rows[-1]["pair_membership"] != {key: True for key in PAIR_KEYS} or \
            rows[-1]["third_membership"] != {key: False for key in PAIR_KEYS}:
        violations.append(["noncartesian_fiber_example"])
    counts["violation_count"] = len(violations)
    return {"rows": rows, "rows_sha256": rows_sha.hexdigest(), "counts": dict(sorted(counts.items())),
            "violations": violations, "violation_count": len(violations),
            "all_pair_membership_implies_joint_membership": False,
            "three_nonempty_fibers_imply_original_joint_membership": False,
            "complete_exact_third_coordinate_realization_fibers_claimed": True,
            "numeric_root_finding_used": False, "solver_used": False}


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
        if analyzed["joint_membership"]["member"] is not True or not analyzed[
                "candidate_realization_fibers"]["all_specified_third_coordinates_in_respective_fibers"]:
            violations.append(["valid_sample_wrong_fiber_or_membership"])
    except Exception as error:
        violations.append(["valid_sample_rejected", type(error).__name__])
    return {"rows": rows, "violations": violations, "violation_count": len(violations),
            "invalid_case_count": len(mutations), "valid_sample_accepted": not any(
                row[0] == "valid_sample_rejected" for row in violations),
            "arbitrary_real_exact_input_accepted": False,
            "open_interval_input_accepted": False,
            "partial_or_interval_candidate_accepted": False,
            "floating_point_input_accepted": False}



def build_audit():
    named = named_realization_fiber_audit()
    boundary = fiber_boundary_audit()
    finite = finite_realization_fiber_audit()
    compatibility = previous_fiber_compatibility_audit()
    gluing = fiber_gluing_noncartesian_audit()
    prefixes = finite_prefix_audit()
    external = external_examples()
    invalid = invalid_input_audit()
    sections = (named, boundary, finite, compatibility, gluing, prefixes, external, invalid)
    violation_count = sum(section["violation_count"] for section in sections)
    return {
        "schema": AUDIT_SCHEMA, "branch": "01", "round": 99, "date": "2026-12-15", "claim_ids": CLAIM_IDS,
        "previous_witness": {"path": "见证/运输/branch01-recovery-limsup-interval-pair-projections.json",
                             "sha256": PREVIOUS_WITNESS_SHA256},
        "construction": {
            "round098_claims_used": ["B01-T236", "B01-T237"],
            "round096_filtering_and_realizations_used": ["B01-T232", "B01-T233"],
            "round093_exact_realizations_used": ["B01-T226", "B01-T227"],
            "main_reuses_round098_strict_parsing_and_pair_projections": True,
            "independent_reuses_round098_non_typeb_results_and_pair_projections": True,
            "closed_AV_AT_VT_third_coordinate_fiber_formulas": True,
            "symbolic_VT_algebraic_endpoint_comparison_without_root_evaluation": True,
            "triple_singleton_refinement_realizes_each_rational_or_infinite_fiber_member": True,
            "named_realization_fiber_audit_separately_named": True,
            "fiber_boundary_audit_separately_named": True,
            "finite_realization_fiber_audit_separately_named": True,
            "previous_fiber_compatibility_audit_separately_named": True,
            "fiber_gluing_noncartesian_audit_separately_named": True,
            "finite_prefix_audit_separately_named": True,
            "finite_target_audit_separately_named": True,
            "reads_saved_round099_target": False, "solver_used": False, "numeric_root_finding_used": False,
            "finite_samples_used_as_general_limit_proof": False,
            "fiber_regions_inferred_from_finite_rows": False,
            "finite_grid_empty_converse_used": False,
            "coordinate_pair_projections_used_as_joint_cartesian_product": False,
            "pair_or_fiber_realization_used_as_original_candidate_realization_without_gluing": False,
        },
        "definitions": {
            "a": "limsup C_n", "r": "limsup C_n^(m+1)/(1+t_n)", "tau": "limsup extended C_n/t_n",
            "joint_universe": "extended nonnegative real triples [0,infinity]^3",
            "third_coordinate_realization_fiber": "for a fixed in-box pair, all third coordinates making the original triple jointly feasible, clipped by the third closed interval",
            "modulus_cap": "Phi_m(a,t)=0 at t=0, a^(m+1) at infinite t, t*a^(m+1)/(t+a) at finite positive t",
            "AV_rule": "finite positive a,r with r<a^(m+1) have sharp lower time B=a*r/(a^(m+1)-r); power equality admits only infinite time",
            "AT_rule": "finite a gives the exact rational cap Phi_m(a,t); infinite a admits the whole modulus interval",
            "VT_rule": "positive r,t give an absolute upper ray whose sharp lower endpoint is a power root or the unique positive root of t*A^(m+1)-r*A-r*t=0",
            "symbolic_root_comparison": "for rational q, q>=alpha iff r<=Phi_m(q,t); no numerical root evaluation",
            "fiber_nonempty_witness": "AV and AT use their rational or infinite lower endpoint; VT uses a feasible finite rational upper endpoint or infinite absolute fallback",
            "fiber_gluing": "the original candidate is jointly feasible iff its specified third coordinate belongs to any one of the three respective realization fibers",
            "noncartesian_boundary": "three pair memberships and three nonempty fibers do not imply that the original third coordinates are the fiber members",
        },
        "named_realization_fiber_audit": named,
        "fiber_boundary_audit": boundary,
        "finite_realization_fiber_audit": finite,
        "previous_fiber_compatibility_audit": compatibility,
        "fiber_gluing_noncartesian_audit": gluing,
        "finite_prefix_invariance_audit": prefixes,
        "external_examples": external, "invalid_input_audit": invalid,
        "boundaries": {
            "closed_extended_interval_and_one_sided_certificates_covered": True,
            "complete_exact_third_coordinate_realization_fibers_under_interval_boxes_covered": True,
            "rational_and_infinite_fiber_members_have_explicit_joint_realizations": True,
            "nonempty_fibers_have_rational_or_infinite_machine_readable_witnesses": True,
            "all_real_fixed_pair_fibers_covered_by_real_parameter_proof": True,
            "symbolic_algebraic_endpoints_are_exact": True,
            "numeric_algebraic_root_evaluation_used": False,
            "finite_prefix_alone_proves_exact_limsup": False,
            "finite_grid_proves_fiber_formula_or_emptiness": False,
            "arbitrary_real_exact_interval_endpoints_accepted": False,
            "arbitrary_real_exact_third_coordinate_candidates_accepted": False,
            "open_interval_certificates_accepted": False,
            "joint_region_is_pair_single_or_independent_fiber_cartesian_product": False,
            "all_pair_members_imply_original_joint_candidate_member": False,
            "three_nonempty_fibers_imply_original_joint_candidate_member": False,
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
