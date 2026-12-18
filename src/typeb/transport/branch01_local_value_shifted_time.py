"""Branch 01, round 101: local value moduli and shifted-time recovery boundaries."""
from __future__ import annotations

import argparse
import copy
from fractions import Fraction
import json
from pathlib import Path
import sys

from typeb.transport import branch01_independent_time_envelope as previous

base = previous.base
triples = previous.triples
ROOT = Path(__file__).resolve().parents[3]
WITNESS = ROOT / "见证/运输/branch01-local-value-shifted-time.json"
INPUT_SCHEMA = "typeb.branch01.local-value-shifted-time-query.v1"
OUTPUT_SCHEMA = "typeb.branch01.local-value-shifted-time.result.v1"
AUDIT_SCHEMA = "typeb.branch01.local-value-shifted-time.audit.v1"
WITNESS_SCHEMA = AUDIT_SCHEMA
CLAIM_IDS = ["B01-T242", "B01-T243"]
PREVIOUS_WITNESS_SHA256 = "3597af436c7897698711cd26cc60d63502bd9f9d8ec0f536825da874886120f9"
ORDERS = (1, 2, 3, 5)
ORDER_PAIRS = ((1, 1), (1, 2), (2, 1), (2, 3))
TIME_PAIRS = previous.TIME_PAIRS
COST_PAIRS = previous.COST_PAIRS

canonical_bytes = previous.canonical_bytes
sha256 = previous.sha256
require = previous.require
path_label = previous.path_label
parse_json = previous.parse_json


def read_witness():
    return json.loads(WITNESS.read_bytes().decode("utf-8"), object_pairs_hook=triples.no_duplicate_pairs,
                      parse_float=triples.reject_float, parse_constant=triples.reject_constant)


def audit_payload(audit):
    return {key: value for key, value in audit.items() if key != "status"}


def stage(records):
    return previous.stage(records)


def make_query(stages=None, components=(("a", 1), ("b", 2)), level="1"):
    return {"schema": INPUT_SCHEMA,
            "components": [{"component": component, "order": order} for component, order in components],
            "level": str(Fraction(level)), "stages": [] if stages is None else stages}


def sample_query():
    return make_query([
        stage([("a", 0, 0), ("b", 0, 0)]),
        stage([("a", 0, 1), ("b", 19, 0)]),
        stage([("b", 19, 1), ("a", 0, "1/5")]),
        stage([("a", 8, "1/2"), ("b", 16, "1/4")]),
        stage([("a", 1, 0), ("b", 100, "1/3")]),
    ])


def normalize_query(query):
    previous.strict_object(query, {"schema", "components", "level", "stages"}, "query")
    require(query["schema"] == INPUT_SCHEMA, "query schema")
    adapted = copy.deepcopy(query)
    adapted["schema"] = previous.INPUT_SCHEMA
    return previous.normalize_query(adapted)


def to_previous_query(query):
    normalize_query(query)
    adapted = copy.deepcopy(query)
    adapted["schema"] = previous.INPUT_SCHEMA
    return adapted


def from_previous_query(query):
    require(type(query) is dict and query.get("schema") == previous.INPUT_SCHEMA,
            "explicit round100 independent-time schema")
    previous.normalize_query(query)
    return {"schema": INPUT_SCHEMA, "components": copy.deepcopy(query["components"]),
            "level": query["level"], "stages": copy.deepcopy(query["stages"])}


def from_common_time_query(query):
    return from_previous_query(previous.from_common_time_query(query))


def donor_query(n=5, costed_order=1, donor_order=2, extra_orders=()):
    return from_previous_query(previous.donor_query(n, costed_order, donor_order, extra_orders))


def stall_query(n=5, stall_order=1, carrier_order=2):
    require(type(n) is int and n >= 1, "positive-cost stall index")
    return make_query([stage([("stall", 0, Fraction(1, n)), ("carrier", n, 1)])],
                      components=(("stall", stall_order), ("carrier", carrier_order)))


def unbounded_query(n=5):
    require(type(n) is int and n >= 1, "unbounded-cost index")
    return make_query([stage([("only", n * n, n)])], components=(("only", 1),))


def bounded_query(n=5, order=2):
    require(type(n) is int and n >= 1, "bounded-cost index")
    return make_query([stage([("only", n * n, 1)])], components=(("only", order),))


def optimal_ray(order, time):
    return previous.optimal_ray(order, time)


def lower_power(order):
    require(type(order) is int and order >= 1, "positive integer order")
    return Fraction(order, 2 ** (order + 2) * (order + 1))


def analyze_normalized_stage(components, level, records, stage_index):
    row = previous.analyze_normalized_stage(components, level, records, stage_index)
    gap = Fraction(row["total_gap"])
    local_values, shifted_times = [], []
    for record in row["records"]:
        order = record["order"]
        time, cost = Fraction(record["time"]), Fraction(record["prefix_cost"])
        ray = Fraction(record["optimal_ray"])
        local_value = cost / ray
        shifted_time = cost / (1 + time)
        powered_lower = lower_power(order) * local_value ** (order + 1)
        powered_upper = gap ** order * shifted_time
        require(shifted_time <= 16 * local_value, "shifted time is bounded by sixteen local values")
        require(powered_lower <= powered_upper, "powered local-value inequality with M=C")
        record["local_value_relative"] = str(local_value)
        record["shifted_time_relative"] = str(shifted_time)
        record["powered_local_value_lower"] = str(powered_lower)
        record["powered_local_value_upper"] = str(powered_upper)
        local_values.append(local_value)
        shifted_times.append(shifted_time)
    local_sum = sum(local_values, Fraction(0))
    shifted_sum = sum(shifted_times, Fraction(0))
    aggregate_value = Fraction(row["value_relative"])
    require(aggregate_value <= local_sum <= gap, "aggregate value is dominated by local value sum")
    require(shifted_sum <= 16 * local_sum, "aggregate shifted-time comparison")
    shifted_vs_old = None if row["time_relative"] == "infinity" else shifted_sum <= Fraction(row["time_relative"])
    require(shifted_vs_old is not False, "finite old time modulus dominates shifted-time modulus")
    row["local_value_sum"] = str(local_sum)
    row["shifted_time_modulus"] = str(shifted_sum)
    row["aggregate_value_le_local_value_sum"] = True
    row["local_value_sum_le_total_gap"] = True
    row["shifted_time_le_sixteen_local_value_sum"] = True
    row["shifted_time_le_finite_old_time_relative"] = shifted_vs_old
    row["positive_cost_record_count"] = sum(Fraction(record["prefix_cost"]) > 0 for record in row["records"])
    row["zero_cost_record_count"] = len(row["records"]) - row["positive_cost_record_count"]
    return row


def analyze_target(query):
    components, level, stages = normalize_query(query)
    result_stages = [analyze_normalized_stage(components, level, records, index)
                     for index, records in enumerate(stages)]
    old = previous.analyze_target(to_previous_query(query))
    counts = dict(old["counts"])
    counts.update({
        "positive_cost_record_count": sum(row["positive_cost_record_count"] for row in result_stages),
        "zero_cost_record_count": sum(row["zero_cost_record_count"] for row in result_stages),
        "local_value_zero_stage_count": sum(row["local_value_sum"] == "0" for row in result_stages),
        "shifted_time_zero_stage_count": sum(row["shifted_time_modulus"] == "0" for row in result_stages),
        "powered_local_inequality_check_count": len(stages) * len(components),
    })
    return {"schema": OUTPUT_SCHEMA, "claim_ids": CLAIM_IDS,
            "lowest_order": min(components.values()), "growth_power_denominator": min(components.values()) + 1,
            "counts": counts, "stages": result_stages,
            "definitions": {"C": "sum of component prefix costs after own-time reoptimization",
                            "F": "sum of G_order(component time)", "V": "C/F",
                            "Lambda": "sum of c_alpha/G_{a_alpha}(t_alpha)",
                            "U": "sum of c_alpha/(1+t_alpha)",
                            "T": "sum of extended c_alpha/t_alpha from round100",
                            "L_a": "a/(2^(a+2)*(a+1)), the (a+1)-st power of the global ray lower constant"},
            "powered_local_value_inequality": "L_a*(c/G_a(t))^(a+1)<=M^a*c/(1+t) whenever 0<=c<=M",
            "local_to_shifted_inequality": "c/(1+t)<=16*c/G_a(t)",
            "aggregate_to_local_inequality": "C/F<=Lambda<=C",
            "bounded_cost_local_shifted_equivalence": "for fixed finite components and bounded C, Lambda_n->0 iff U_n->0",
            "ordinary_analysis_proves_recovery_limit": False,
            "ordinary_analysis_proves_asymptotic_recovery": False,
            "finite_rows_authorize_recovery_or_clock_inference": False,
            "shifted_time_modulus_replaces_extended_time_relative": False}


def analyze_input_bytes(raw):
    require(type(raw) is bytes, "input bytes")
    return analyze_target(parse_json(raw))


def local_shifted_row(order, time, cost):
    time, cost = Fraction(time), Fraction(cost)
    require(time >= 0 and cost >= 0, "nonnegative local row")
    ray, minimizers = optimal_ray(order, time)
    local_value = cost / ray
    shifted_time = cost / (1 + time)
    tight_powered_lower = lower_power(order) * local_value ** (order + 1)
    tight_powered_upper = cost ** order * shifted_time
    loose_powered_upper = (cost + 2) ** order * shifted_time
    require(ray ** (order + 1) >= lower_power(order) * (1 + time), "global ray lower bound")
    require(shifted_time <= 16 * local_value, "local value controls shifted time")
    require(tight_powered_lower <= tight_powered_upper <= loose_powered_upper,
            "tight and loose bounded-cost powered inequalities")
    old_time = previous.local_time_relative(cost, time)[0]
    if old_time != "infinity":
        require(shifted_time <= old_time, "finite old time controls shifted time")
    return {"order": order, "time": str(time), "cost": str(cost), "optimal_ray": str(ray),
            "optimal_cutoffs": minimizers, "local_value_relative": str(local_value),
            "shifted_time_relative": str(shifted_time), "lower_power": str(lower_power(order)),
            "tight_powered_lower": str(tight_powered_lower), "tight_powered_upper": str(tight_powered_upper),
            "loose_powered_upper": str(loose_powered_upper), "old_time_relative": str(old_time),
            "finite_row_replaces_general_proof": False}


def donor_family_row(costed_order, donor_order, n):
    result = analyze_target(donor_query(n, costed_order, donor_order))
    row = result["stages"][0]
    donor_ray = optimal_ray(donor_order, Fraction(n))[0]
    require(row["total_gap"] == "1" and row["local_value_sum"] == "1", "donor local value")
    require(row["shifted_time_modulus"] == "1" and row["time_relative"] == "infinity", "donor shifted and old time")
    require(Fraction(row["composite_optimal_ray"]) == 1 + donor_ray, "donor envelope")
    require(Fraction(row["value_relative"]) == 1 / (1 + donor_ray), "donor aggregate value")
    return {"costed_order": costed_order, "donor_order": donor_order, "n": n,
            "total_gap": "1", "composite_optimal_ray": row["composite_optimal_ray"],
            "value_relative": row["value_relative"], "local_value_sum": "1", "shifted_time_modulus": "1",
            "time_relative": "infinity", "zero_cost_record_count": 1,
            "analytic_limits": {"absolute": "no", "value": "yes", "local_value": "no",
                                "shifted_time": "no", "time": "no"},
            "aggregate_value_recovery_implies_local_value_recovery": False,
            "finite_row_replaces_general_limit_proof": False}


def stall_family_row(stall_order, carrier_order, n):
    result = analyze_target(stall_query(n, stall_order, carrier_order))
    row = result["stages"][0]
    carrier_ray = optimal_ray(carrier_order, Fraction(n))[0]
    expected_gap = 1 + Fraction(1, n)
    expected_local = Fraction(1, n) + 1 / carrier_ray
    expected_shifted = Fraction(1, n) + Fraction(1, 1 + n)
    require(Fraction(row["total_gap"]) == expected_gap, "stall total gap")
    require(Fraction(row["local_value_sum"]) == expected_local, "stall local sum")
    require(Fraction(row["shifted_time_modulus"]) == expected_shifted, "stall shifted sum")
    require(row["time_relative"] == "infinity" and row["zero_cost_record_count"] == 0, "positive-cost stall")
    require(carrier_ray ** (carrier_order + 1) >= lower_power(carrier_order) * (1 + n), "carrier divergence")
    return {"stall_order": stall_order, "carrier_order": carrier_order, "n": n,
            "total_gap": row["total_gap"], "composite_optimal_ray": row["composite_optimal_ray"],
            "value_relative": row["value_relative"], "local_value_sum": row["local_value_sum"],
            "shifted_time_modulus": row["shifted_time_modulus"], "time_relative": "infinity",
            "zero_cost_record_count": 0,
            "analytic_limits": {"absolute": "no", "value": "yes", "local_value": "yes",
                                "shifted_time": "yes", "time": "no"},
            "zero_cost_time_donor_needed_for_failure": False,
            "local_value_recovery_with_positive_lower_gap_implies_old_time_recovery": False,
            "finite_row_replaces_general_limit_proof": False}


def unbounded_family_row(n):
    row = analyze_target(unbounded_query(n))["stages"][0]
    ray = Fraction(row["composite_optimal_ray"])
    local_value = Fraction(row["local_value_sum"])
    require(ray <= 2 * n and local_value >= Fraction(1, 2), "unbounded local value lower bound")
    require(row["total_gap"] == str(n) and row["time_relative"] == str(Fraction(1, n)), "unbounded cost and old time")
    require(Fraction(row["shifted_time_modulus"]) == Fraction(n, 1 + n * n), "unbounded shifted time")
    return {"n": n, "total_gap": str(n), "composite_optimal_ray": str(ray),
            "value_relative": row["value_relative"], "local_value_sum": row["local_value_sum"],
            "shifted_time_modulus": row["shifted_time_modulus"], "time_relative": row["time_relative"],
            "analytic_limits": {"absolute": "no", "value": "no", "local_value": "no",
                                "shifted_time": "yes", "time": "yes"},
            "bounded_cost_assumption_can_be_removed": False,
            "finite_row_replaces_general_limit_proof": False}


def bounded_family_row(order, n):
    row = analyze_target(bounded_query(n, order))["stages"][0]
    ray = Fraction(row["composite_optimal_ray"])
    require(row["total_gap"] == "1" and row["time_relative"] == str(Fraction(1, n * n)), "bounded family")
    require(Fraction(row["shifted_time_modulus"]) == Fraction(1, 1 + n * n), "bounded shifted time")
    require(Fraction(row["local_value_sum"]) == 1 / ray, "bounded local value")
    require(ray ** (order + 1) >= lower_power(order) * (1 + n * n), "bounded ray divergence")
    return {"order": order, "n": n, "total_gap": "1", "composite_optimal_ray": str(ray),
            "value_relative": row["value_relative"], "local_value_sum": row["local_value_sum"],
            "shifted_time_modulus": row["shifted_time_modulus"], "time_relative": row["time_relative"],
            "analytic_limits": {"absolute": "no", "value": "yes", "local_value": "yes",
                                "shifted_time": "yes", "time": "yes"},
            "finite_row_replaces_general_limit_proof": False}



def permute_query(query):
    result = copy.deepcopy(query)
    result["components"].reverse()
    for row in result["stages"]:
        row["records"].reverse()
    return result


def local_shifted_grid_audit():
    times = (0, Fraction(1, 10), 1, 2, 19, 100)
    costs = (0, Fraction(1, 7), Fraction(1, 2), 1, 2, 19)
    rows = [local_shifted_row(order, time, cost)
            for order in ORDERS for time in times for cost in costs]
    require(all(row["finite_row_replaces_general_proof"] is False for row in rows), "finite grid boundary")
    require(lower_power(1) == Fraction(1, 16) and lower_power(2) == Fraction(1, 24),
            "small-order lower constants")
    finite_old = sum(row["old_time_relative"] != "infinity" for row in rows)
    return {"rows": rows, "rows_sha256": sha256(canonical_bytes(rows)),
            "counts": {"local_row_count": len(rows), "global_ray_lower_bound_check_count": len(rows),
                       "local_to_shifted_check_count": len(rows),
                       "tight_powered_inequality_check_count": len(rows),
                       "loose_powered_inequality_check_count": len(rows),
                       "finite_old_time_comparison_count": finite_old},
            "exact_input_arithmetic": "Fraction and integer powers only",
            "numeric_root_finding_used": False, "finite_grid_replaces_general_proof": False,
            "violation_count": 0}


def recovery_chain_audit():
    rows = [bounded_family_row(order, n) for order in ORDERS for n in (1, 2, 5, 10)]
    for row in rows:
        n = row["n"]
        value = Fraction(row["value_relative"])
        local = Fraction(row["local_value_sum"])
        shifted = Fraction(row["shifted_time_modulus"])
        old_time = Fraction(row["time_relative"])
        require(value == local and shifted <= 16 * local and shifted <= old_time,
                "bounded recovery-chain row")
        require(value > 0 and local > 0 and shifted > 0 and old_time > 0, "positive bounded family moduli")
        require(row["analytic_limits"] == {"absolute": "no", "value": "yes", "local_value": "yes",
                                           "shifted_time": "yes", "time": "yes"},
                "bounded analytic recovery")
    return {"bounded_rows": rows, "bounded_rows_sha256": sha256(canonical_bytes(rows)),
            "counts": {"bounded_recovery_row_count": len(rows),
                       "aggregate_local_identity_check_count": len(rows),
                       "shifted_local_comparison_check_count": len(rows),
                       "shifted_old_time_comparison_check_count": len(rows)},
            "stage_bounds": "C/F<=Lambda<=C and U<=16*Lambda",
            "bounded_reverse_control": "if C<=M, L_a*r_alpha^(a+1)<=M^a*u_alpha for every component",
            "bounded_equivalence_proof": "U<=16Lambda gives one direction; conversely each fixed-order inequality forces its r_alpha->0 when U->0, and once r_alpha<=1 a uniform positive constant times r_alpha^(max_order+1)<=u_alpha; finite summation gives Lambda->0",
            "old_time_control": "whenever T is finite, U<=T; if T<=tau then L_a*r_alpha^(a+1)<=M^a*tau",
            "bounded_cost_recovery_chain": "T=>U->0=>Lambda->0=>V when C is bounded",
            "general_proof_replaced_by_analytic_rows": False, "violation_count": 0}


def sharp_separation_audit():
    donor_rows = [donor_family_row(left, right, n)
                  for left, right in ORDER_PAIRS for n in (1, 2, 5, 10)]
    stall_rows = [stall_family_row(left, right, n)
                  for left, right in ORDER_PAIRS for n in (1, 2, 5, 10)]
    unbounded_rows = [unbounded_family_row(n) for n in (1, 2, 5, 19)]
    require(all(row["analytic_limits"] == {"absolute": "no", "value": "yes", "local_value": "no",
                                           "shifted_time": "no", "time": "no"} for row in donor_rows),
            "donor separation")
    require(all(row["analytic_limits"] == {"absolute": "no", "value": "yes", "local_value": "yes",
                                           "shifted_time": "yes", "time": "no"} for row in stall_rows),
            "positive-cost stall separation")
    require(all(row["analytic_limits"] == {"absolute": "no", "value": "no", "local_value": "no",
                                           "shifted_time": "yes", "time": "yes"} for row in unbounded_rows),
            "unbounded-cost separation")
    require(all(row["zero_cost_record_count"] == 0 for row in stall_rows), "stall uses no zero-cost donor")
    require(all(Fraction(row["local_value_sum"]) >= Fraction(1, 2) for row in unbounded_rows),
            "unbounded local nonrecovery")
    return {"donor_rows": donor_rows, "stall_rows": stall_rows, "unbounded_rows": unbounded_rows,
            "donor_rows_sha256": sha256(canonical_bytes(donor_rows)),
            "stall_rows_sha256": sha256(canonical_bytes(stall_rows)),
            "unbounded_rows_sha256": sha256(canonical_bytes(unbounded_rows)),
            "counts": {"donor_family_row_count": len(donor_rows),
                       "positive_cost_stall_row_count": len(stall_rows),
                       "unbounded_cost_row_count": len(unbounded_rows),
                       "sharp_separation_count": 3},
            "donor_general_proof": "C=Lambda=U=1 and T=infinity, while V=1/(1+G_donor(n))->0 by G_donor(n)->infinity",
            "stall_general_proof": "both costs are positive; Lambda=1/n+1/G_carrier(n)->0 and U=1/n+1/(1+n)->0, but T=infinity and C=1+1/n",
            "unbounded_general_proof": "for c=n,t=n^2, cutoff n gives G_1(t)<=2n, hence V=Lambda>=1/2, while U=n/(1+n^2)->0 and T=1/n->0",
            "zero_cost_donation_is_the_only_obstruction": False,
            "boundedness_can_be_deleted_from_U_to_Lambda": False,
            "finite_rows_replace_general_limit_proofs": False, "violation_count": 0}


def _compare_previous_result(query):
    actual = analyze_target(query)
    expected = previous.analyze_target(to_previous_query(query))
    require(len(actual["stages"]) == len(expected["stages"]), "previous stage count")
    check_count = 0
    for new_row, old_row in zip(actual["stages"], expected["stages"]):
        for field, value in old_row.items():
            if field == "records":
                continue
            require(new_row[field] == value, "round100 field " + field)
            check_count += 1
        new_records = {row["component"]: row for row in new_row["records"]}
        for old_record in old_row["records"]:
            new_record = new_records[old_record["component"]]
            for field, value in old_record.items():
                require(new_record[field] == value, "round100 record field " + field)
                check_count += 1
    return actual, check_count


def previous_independent_time_compatibility_audit():
    queries = [previous.sample_query(), previous.donor_query(5, 1, 2, (3,)),
               from_common_time_query(previous.base.sample_query())]
    rows, total_checks = [], 0
    for old in queries:
        adapted = from_previous_query(old) if old["schema"] == previous.INPUT_SCHEMA else old
        result, checks = _compare_previous_result(adapted)
        total_checks += checks
        rows.append({"old_schema": previous.INPUT_SCHEMA, "new_schema": adapted["schema"],
                     "stage_count": len(result["stages"]), "semantic_field_check_count": checks,
                     "result_sha256": sha256(canonical_bytes(result)),
                     "old_witness_used_to_construct_output": False})
    require(all(from_previous_query(query)["schema"] == INPUT_SCHEMA
                for query in (previous.sample_query(), previous.donor_query(3))), "round100 adapters")
    return {"rows": rows, "rows_sha256": sha256(canonical_bytes(rows)),
            "counts": {"old_query_count": len(rows), "semantic_field_check_count": total_checks},
            "old_schema_directly_accepted_by_new_parser": False,
            "round100_semantics_preserved_and_strictly_extended": True,
            "old_limsup_certificates_silently_reused": False, "violation_count": 0}


def finite_local_value_census():
    rows = []
    counts = {"query_count": 0, "record_count": 0, "finite_line_check_count": 0,
              "local_value_identity_count": 0, "shifted_time_identity_count": 0,
              "powered_local_inequality_check_count": 0, "aggregate_local_bound_check_count": 0,
              "shifted_local_bound_check_count": 0, "finite_old_time_comparison_count": 0,
              "permutation_invariance_check_count": 0, "round100_comparison_count": 0,
              "round100_semantic_field_check_count": 0}
    for orders in ORDER_PAIRS:
        for times in TIME_PAIRS:
            for costs in COST_PAIRS:
                query = make_query([stage([("a", times[0], costs[0]), ("b", times[1], costs[1])])],
                                   components=(("a", orders[0]), ("b", orders[1])), level="3/4")
                result = analyze_target(query)
                row = result["stages"][0]
                gap = sum(map(Fraction, costs), Fraction(0))
                local_values, shifted_values = [], []
                for record in row["records"]:
                    order, time = record["order"], Fraction(record["time"])
                    cost = Fraction(record["prefix_cost"])
                    ray = Fraction(record["optimal_ray"])
                    local, shifted = cost / ray, cost / (1 + time)
                    local_values.append(local); shifted_values.append(shifted)
                    require(str(local) == record["local_value_relative"], "local value identity")
                    require(str(shifted) == record["shifted_time_relative"], "shifted time identity")
                    counts["local_value_identity_count"] += 1
                    counts["shifted_time_identity_count"] += 1
                    require(lower_power(order) * local ** (order + 1) <= gap ** order * shifted,
                            "powered local inequality")
                    counts["powered_local_inequality_check_count"] += 1
                    cutoff = record["optimal_cutoffs"][0]
                    for candidate in range(max(0, cutoff - 2), cutoff + 5):
                        require(ray <= base.affine_line(order, candidate, time), "finite neighboring line")
                        counts["finite_line_check_count"] += 1
                local_sum = sum(local_values, Fraction(0))
                shifted_sum = sum(shifted_values, Fraction(0))
                require(Fraction(row["value_relative"]) <= local_sum <= gap and
                        str(local_sum) == row["local_value_sum"], "aggregate local bounds")
                require(shifted_sum <= 16 * local_sum and str(shifted_sum) == row["shifted_time_modulus"],
                        "aggregate shifted bounds")
                counts["aggregate_local_bound_check_count"] += 1
                counts["shifted_local_bound_check_count"] += 1
                if row["time_relative"] != "infinity":
                    require(shifted_sum <= Fraction(row["time_relative"]), "finite old-time comparison")
                    counts["finite_old_time_comparison_count"] += 1
                require(canonical_bytes(result) == canonical_bytes(analyze_target(permute_query(query))),
                        "component and record permutation")
                counts["permutation_invariance_check_count"] += 1
                _, semantic_checks = _compare_previous_result(query)
                counts["round100_comparison_count"] += 1
                counts["round100_semantic_field_check_count"] += semantic_checks
                counts["query_count"] += 1
                counts["record_count"] += 2
                rows.append({"orders": list(orders), "times": list(map(str, times)),
                             "costs": list(map(str, costs)), "total_gap": row["total_gap"],
                             "value_relative": row["value_relative"], "local_value_sum": row["local_value_sum"],
                             "shifted_time_modulus": row["shifted_time_modulus"],
                             "time_relative": row["time_relative"]})
    return {"rows": rows, "rows_sha256": sha256(canonical_bytes(rows)), "counts": counts,
            "finite_grid_replaces_general_local_value_proof": False,
            "finite_rows_infer_recovery_or_clock_law": False, "violation_count": 0}


def external_example_queries():
    return [sample_query(), donor_query(5), stall_query(5), unbounded_query(5), bounded_query(5, 2),
            from_previous_query(previous.sample_query()),
            from_common_time_query(previous.base.sample_query())]


def external_examples():
    names = ("standard_mixed", "zero_cost_donor", "positive_cost_stall", "unbounded_cost",
             "bounded_recovery", "round100_adapter", "common_time_adapter")
    rows, check_count = [], 0
    semantic_fields = ("total_gap", "composite_optimal_ray", "time_relative", "value_relative",
                       "local_value_sum", "shifted_time_modulus", "value_relative_power")
    for name, query in zip(names, external_example_queries()):
        baseline = analyze_target(query)
        permuted = analyze_target(permute_query(query))
        require(canonical_bytes(baseline) == canonical_bytes(permuted), "external permutation")
        for left, right in zip(baseline["stages"], permuted["stages"]):
            for field in semantic_fields:
                require(left[field] == right[field], "external semantic field")
                check_count += 1
        rows.append({"name": name, "input_sha256": sha256(canonical_bytes(query)),
                     "result_sha256": sha256(canonical_bytes(baseline)),
                     "stage_count": len(baseline["stages"]), "permutation_invariant": True,
                     "limit_inferred_from_finite_input": False})
    return {"rows": rows, "rows_sha256": sha256(canonical_bytes(rows)),
            "counts": {"external_example_count": len(rows), "permutation_check_count": len(rows),
                       "semantic_field_check_count": check_count},
            "finite_external_examples_replace_general_proof": False, "violation_count": 0}


def finite_prefix_audit():
    rows, semantic_checks = [], 0
    for index, query in enumerate(external_example_queries()):
        prefix_records = [{"component": row["component"], "time": "0", "prefix_cost": "7"}
                          for row in query["components"]]
        prefixed = copy.deepcopy(query)
        prefixed["stages"] = [{"records": prefix_records}] + prefixed["stages"]
        baseline = analyze_target(query)
        result = analyze_target(prefixed)
        require(len(result["stages"]) == len(baseline["stages"]) + 1, "prefix length")
        for old_row, new_row in zip(baseline["stages"], result["stages"][1:]):
            for field in old_row:
                if field == "stage_index":
                    continue
                require(old_row[field] == new_row[field], "finite prefix semantic invariance")
                semantic_checks += 1
        rows.append({"query_index": index, "prefix_stage_count": 1,
                     "suffix_stage_count": len(baseline["stages"]), "suffix_semantics_invariant": True,
                     "prefix_proves_any_limsup_or_recovery_limit": False})
    return {"rows": rows, "rows_sha256": sha256(canonical_bytes(rows)),
            "counts": {"prefixed_query_count": len(rows), "semantic_invariance_check_count": semantic_checks},
            "finite_prefix_may_be_prepended_without_changing_tail_limits": True,
            "finite_prefix_alone_proves_limit": False, "violation_count": 0}


def invalid_input_audit():
    cases = []

    def add(name, mutation):
        query = copy.deepcopy(sample_query())
        mutation(query)
        cases.append((name, query))

    add("wrong_schema", lambda q: q.update(schema="wrong"))
    add("extra_top_field", lambda q: q.update(extra=0))
    add("missing_components", lambda q: q.pop("components"))
    add("empty_components", lambda q: q.update(components=[]))
    add("duplicate_component", lambda q: q["components"].append(copy.deepcopy(q["components"][0])))
    add("missing_component_order", lambda q: q["components"][0].pop("order"))
    add("boolean_order", lambda q: q["components"][0].update(order=True))
    add("zero_order", lambda q: q["components"][0].update(order=0))
    add("float_order", lambda q: q["components"][0].update(order=1.0))
    add("empty_component_name", lambda q: q["components"][0].update(component=""))
    add("missing_level", lambda q: q.pop("level"))
    add("negative_level", lambda q: q.update(level="-1"))
    add("boolean_level", lambda q: q.update(level=True))
    add("null_stages", lambda q: q.update(stages=None))
    add("old_common_time_stage", lambda q: q["stages"].__setitem__(0,
            {"common_time": "0", "records": q["stages"][0]["records"]}))
    add("extra_stage_field", lambda q: q["stages"][0].update(common_time="0"))
    add("missing_records", lambda q: q["stages"][0].pop("records"))
    add("empty_records", lambda q: q["stages"][0].update(records=[]))
    add("duplicate_record_component", lambda q: q["stages"][0]["records"].append(
            copy.deepcopy(q["stages"][0]["records"][0])))
    add("unknown_record_component", lambda q: q["stages"][0]["records"].append(
            {"component": "unknown", "time": "0", "prefix_cost": "0"}))
    add("missing_record_coverage", lambda q: q["stages"][0]["records"].pop())
    add("extra_record_field", lambda q: q["stages"][0]["records"][0].update(extra=0))
    add("negative_time", lambda q: q["stages"][0]["records"][0].update(time="-1"))
    add("negative_cost", lambda q: q["stages"][0]["records"][0].update(prefix_cost="-1"))
    add("float_time", lambda q: q["stages"][0]["records"][0].update(time=0.5))
    add("boolean_cost", lambda q: q["stages"][0]["records"][0].update(prefix_cost=True))
    add("null_time", lambda q: q["stages"][0]["records"][0].update(time=None))
    add("old_record_without_time", lambda q: q["stages"][0]["records"][0].pop("time"))
    add("nonobject_stage", lambda q: q["stages"].__setitem__(0, None))
    add("nonobject_record", lambda q: q["stages"][0]["records"].__setitem__(0, None))
    rows = []
    for name, query in cases:
        try:
            analyze_target(query)
            rejected = False
        except (ValueError, TypeError, KeyError, AttributeError):
            rejected = True
        rows.append({"name": name, "rejected": rejected})
    raw_cases = [("invalid_utf8", b"\xff"), ("malformed_json", b"{"),
                 ("nan_constant", b'{"schema":NaN}'), ("infinity_constant", b'{"schema":Infinity}'),
                 ("duplicate_json_key", b'{"schema":"x","schema":"y"}'),
                 ("json_float", canonical_bytes(sample_query()).replace(b'"level":"1"', b'"level":1.0'))]
    for name, raw in raw_cases:
        try:
            analyze_input_bytes(raw)
            rejected = False
        except (ValueError, TypeError, KeyError, AttributeError):
            rejected = True
        rows.append({"name": name, "rejected": rejected})
    violations = [row["name"] for row in rows if not row["rejected"]]
    require(not violations, "invalid inputs must be rejected")
    return {"rows": rows, "invalid_case_count": len(rows), "violation_count": len(violations),
            "all_invalid_cases_rejected": True}


def build_audit():
    grid = local_shifted_grid_audit()
    recovery = recovery_chain_audit()
    separation = sharp_separation_audit()
    finite = finite_local_value_census()
    compatibility = previous_independent_time_compatibility_audit()
    prefixes = finite_prefix_audit()
    external = external_examples()
    invalid = invalid_input_audit()
    sections = (grid, recovery, separation, finite, compatibility, prefixes, external, invalid)
    violation_count = sum(section["violation_count"] for section in sections)
    previous_path = ROOT / "见证/运输/branch01-independent-time-envelope.json"
    require(sha256(previous_path.read_bytes()) == PREVIOUS_WITNESS_SHA256, "round100 witness identity")
    return {"schema": AUDIT_SCHEMA, "branch": "01", "round": 101, "date": "2026-12-16",
            "claim_ids": CLAIM_IDS,
            "previous_witness": {"path": "见证/运输/branch01-independent-time-envelope.json",
                                 "sha256": PREVIOUS_WITNESS_SHA256},
            "construction": {
                "round100_claims_used_as_direct_predecessor": ["B01-T240", "B01-T241"],
                "round089_global_envelope_comparison_used": ["B01-T218", "B01-T219"],
                "main_uses_proved_minimizer_set_and_sorted_aggregation": True,
                "independent_uses_round100_bisection_and_new_exact_local_aggregation": True,
                "strict_local_value_shifted_time_query_schema": True,
                "explicit_round100_and_common_time_adapters_only": True,
                "local_shifted_grid_audit_separately_named": True,
                "recovery_chain_audit_separately_named": True,
                "sharp_separation_audit_separately_named": True,
                "finite_local_value_census_separately_named": True,
                "previous_independent_time_compatibility_audit_separately_named": True,
                "finite_prefix_audit_separately_named": True,
                "reads_saved_round101_target": False, "solver_used": False,
                "numeric_root_finding_used": False, "finite_samples_used_as_general_limit_proof": False,
                "finite_stages_used_to_infer_recovery_or_clock_law": False},
            "definitions": {
                "component_time": "each component has its own arbitrary nonnegative time t_alpha,n",
                "gap": "C_n=sum_alpha c_alpha,n after reoptimization at t_alpha,n",
                "envelope": "F_n=sum_alpha G_{a_alpha}(t_alpha,n)",
                "value_relative": "V_n=C_n/F_n",
                "local_value_modulus": "Lambda_n=sum_alpha c_alpha,n/G_{a_alpha}(t_alpha,n)",
                "shifted_time_modulus": "U_n=sum_alpha c_alpha,n/(1+t_alpha,n)",
                "time_relative": "T_n=sum_alpha theta(c_alpha,n,t_alpha,n) from round100",
                "lower_power": "L_a=a/(2^(a+2)*(a+1))"},
            "local_shifted_grid_audit": grid, "recovery_chain_audit": recovery,
            "sharp_separation_audit": separation, "finite_local_value_census": finite,
            "previous_independent_time_compatibility_audit": compatibility,
            "finite_prefix_audit": prefixes, "external_examples": external,
            "invalid_input_audit": invalid,
            "boundaries": {
                "fixed_finite_positive_integer_algebraic_tail_components_covered": True,
                "each_component_reoptimized_at_its_own_time": True,
                "aggregate_value_dominated_by_local_value_modulus_proved": True,
                "local_value_modulus_dominated_by_total_gap_proved": True,
                "local_value_controls_shifted_time_without_cost_bound_proved": True,
                "bounded_cost_local_value_and_shifted_time_equivalence_proved": True,
                "bounded_cost_T_to_U_to_Lambda_to_V_chain_proved": True,
                "zero_cost_donor_separates_V_from_local_and_shifted_recovery_proved": True,
                "positive_cost_stall_separates_local_and_shifted_recovery_from_T_proved": True,
                "unbounded_cost_sharpness_proved": True,
                "shifted_time_modulus_replaces_extended_time_relative": False,
                "V_with_positive_lower_C_to_T_under_arbitrary_independent_times": False,
                "arbitrary_independent_time_exact_limsup_triples_classified": False,
                "independent_time_joint_regions_projections_or_fibers_classified": False,
                "arbitrary_independent_time_synchronization_performed": False,
                "arbitrary_real_exact_inputs_accepted": False, "arbitrary_real_orders_covered": False,
                "infinite_component_families_covered": False,
                "finite_stage_list_proves_recovery_limit": False,
                "finite_grid_used_as_general_proof": False, "round066_formal_objects_created": False},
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
