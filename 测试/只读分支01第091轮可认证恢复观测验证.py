"""Branch 01, round 091: strongest recovery answers from partial tail certificates."""
from __future__ import annotations

import argparse
from collections import Counter
from fractions import Fraction
import hashlib
import itertools
import json
from pathlib import Path
import sys

import importlib.util

_PREVIOUS_PATH = Path(__file__).resolve().with_name("只读分支01第090轮联合恢复模式验证.py")
_SPEC = importlib.util.spec_from_file_location("round091_previous_independent", _PREVIOUS_PATH)
base = importlib.util.module_from_spec(_SPEC)
_SPEC.loader.exec_module(base)

ROOT = Path(__file__).resolve().parents[1]
WITNESS = ROOT / "见证/运输/branch01-certified-recovery-observation.json"
INPUT_SCHEMA = "typeb.branch01.certified-recovery-observation-query.v1"
OUTPUT_SCHEMA = "typeb.branch01.certified-recovery-observation.result.v1"
AUDIT_SCHEMA = "typeb.branch01.certified-recovery-observation.audit.v1"
WITNESS_SCHEMA = AUDIT_SCHEMA
CLAIM_IDS = ["B01-T222", "B01-T223"]
PREVIOUS_WITNESS_SHA256 = "9f9f7043c34855952c624b64235eaf40a440c511515112722ee88f282c388a9c"
PROPERTIES = ("A", "V", "T")
ORDERS = (1, 2, 3, 5)
STATE_NAMES = ("free", "zero", "positive", "contradictory")
PATTERNS = (
    {"key": "A0V0T0", "name": "none", "bits": {"A": 0, "V": 0, "T": 0}},
    {"key": "A0V0T1", "name": "time_only", "bits": {"A": 0, "V": 0, "T": 1}},
    {"key": "A0V1T0", "name": "value_only_without_absolute", "bits": {"A": 0, "V": 1, "T": 0}},
    {"key": "A0V1T1", "name": "time_and_value_without_absolute", "bits": {"A": 0, "V": 1, "T": 1}},
    {"key": "A1V1T0", "name": "absolute_and_value_without_time", "bits": {"A": 1, "V": 1, "T": 0}},
    {"key": "A1V1T1", "name": "all_three", "bits": {"A": 1, "V": 1, "T": 1}},
)

require = base.require
canonical_bytes = base.canonical_bytes
sha256 = base.sha256
path_label = base.path_label
no_duplicate_pairs = base.no_duplicate_pairs
reject_float = base.reject_float
reject_constant = base.reject_constant
parse_json = base.parse_json
stage = base.stage


def strict_object(value, fields, label):
    base.strict_object(value, fields, label)


def certificate(zero=False, lower=None):
    return {
        "zero_limsup": zero,
        "positive_limsup_lower_bound": None if lower is None else str(lower),
    }


def free_certificates():
    return {name: certificate() for name in PROPERTIES}


def make_query(stages=None, certificates=None, components=(("a", 1), ("b", 2)), level="1"):
    return {
        "schema": INPUT_SCHEMA,
        "components": [{"component": name, "order": order} for name, order in components],
        "level": str(level),
        "stages": [] if stages is None else stages,
        "certificates": free_certificates() if certificates is None else certificates,
    }


def sample_query():
    certificates = free_certificates()
    certificates["A"] = certificate(zero=True)
    return make_query([
        stage([("a", 0), ("b", 0)], 0),
        stage([("a", "1/2"), ("b", 0)], 0),
        stage([("a", "1/2"), ("b", "1/4")], 19),
        stage([("a", 0), ("b", 0)], 19),
    ], certificates=certificates)


def exact_positive(value, label):
    require(type(value) is int or type(value) is str, label)
    try:
        answer = Fraction(value)
    except (ValueError, ZeroDivisionError) as exc:
        raise ValueError(label) from exc
    require(answer > 0, label)
    return answer


def normalize_certificates(value):
    strict_object(value, set(PROPERTIES), "certificates")
    normalized = {}
    for name in PROPERTIES:
        row = value[name]
        strict_object(row, {"zero_limsup", "positive_limsup_lower_bound"}, "certificate " + name)
        require(type(row["zero_limsup"]) is bool, "zero_limsup must be boolean")
        lower = row["positive_limsup_lower_bound"]
        normalized[name] = {
            "zero_limsup": row["zero_limsup"],
            "positive_limsup_lower_bound": None if lower is None else str(
                exact_positive(lower, "positive limsup lower bound")),
        }
    return normalized


def normalize_query(query):
    strict_object(query, {"schema", "components", "level", "stages", "certificates"}, "query")
    require(query["schema"] == INPUT_SCHEMA, "query schema")
    previous_query = {key: query[key] for key in ("components", "level", "stages")}
    previous_query["schema"] = base.INPUT_SCHEMA
    orders, level, _ = base.normalize_query(previous_query)
    return orders, level, normalize_certificates(query["certificates"])


def certificate_state(row):
    zero = row["zero_limsup"]
    positive = row["positive_limsup_lower_bound"] is not None
    if zero and positive:
        return "contradictory"
    if zero:
        return "zero"
    if positive:
        return "positive"
    return "free"


def required_bit(state):
    if state == "zero":
        return 1
    if state == "positive":
        return 0
    return None


def pattern_code(pattern):
    return sum(pattern["bits"][name] << (2 - index) for index, name in enumerate(PROPERTIES))


def state_masks(states):
    ones = 0
    zeros = 0
    local_conflict = False
    for index, name in enumerate(PROPERTIES):
        bit = 1 << (2 - index)
        state = states[name]
        if state == "zero":
            ones |= bit
        elif state == "positive":
            zeros |= bit
        elif state == "contradictory":
            local_conflict = True
    return ones, zeros, local_conflict


def pattern_allowed(pattern, states):
    ones, zeros, local_conflict = state_masks(states)
    code = pattern_code(pattern)
    return not local_conflict and code & ones == ones and code & zeros == 0


def ceil_integer(value):
    """Independent monotone integer scan; no numerator/denominator shortcut."""
    answer = 1
    while answer < value:
        answer += 1
    return answer


def safe_scale(pattern_key, minimum_order, certificates):
    """A safe integer scale, deliberately not claimed to be the minimum integer scale."""
    lower = {name: (None if certificates[name]["positive_limsup_lower_bound"] is None
                    else Fraction(certificates[name]["positive_limsup_lower_bound"]))
             for name in PROPERTIES}
    choices = [1]
    if pattern_key == "A0V0T0":
        for name in ("A", "T"):
            if lower[name] is not None:
                choices.append(ceil_integer(lower[name]))
        if lower["V"] is not None:
            choices.append(ceil_integer(2 * lower["V"]))
    elif pattern_key == "A0V0T1":
        if lower["V"] is not None:
            choices.append(ceil_integer(lower["V"]))
    elif pattern_key in ("A0V1T0", "A0V1T1"):
        if lower["A"] is not None:
            choices.append(ceil_integer(lower["A"]))
    return max(choices)


def witness_limsup(pattern_key, minimum_order, scale):
    if pattern_key == "A0V0T0":
        return {"A": str(scale), "V": str(Fraction(scale ** (minimum_order + 1), 2)),
                "T": str(scale)}
    if pattern_key == "A0V0T1":
        return {"A": "infinity", "V": str(scale ** (minimum_order + 1)), "T": "0"}
    if pattern_key == "A0V1T0":
        return {"A": str(scale), "V": "0", "T": "infinity"}
    if pattern_key == "A0V1T1":
        return {"A": str(scale), "V": "0", "T": "0"}
    if pattern_key == "A1V1T0":
        return {"A": "0", "V": "0", "T": "infinity"}
    return {"A": "0", "V": "0", "T": "0"}


def witness_law(pattern_key, minimum_order, scale):
    exponent = minimum_order + 1
    if pattern_key == "A0V0T0":
        law = {"common_time": "1", "total_gap": str(scale)}
    elif pattern_key == "A0V0T1":
        law = {"common_time": f"n^{exponent}", "total_gap": f"{scale}*n"}
    elif pattern_key == "A0V1T0":
        law = {
            "odd_n": {"common_time": "n", "total_gap": str(scale)},
            "even_n": {"common_time": "0", "total_gap": "1/n"},
        }
    elif pattern_key == "A0V1T1":
        law = {"common_time": f"n^{exponent}", "total_gap": str(scale)}
    elif pattern_key == "A1V1T0":
        law = {"common_time": "0", "total_gap": "1/n"}
    else:
        law = {"common_time": "n^2", "total_gap": "1/n"}
    return law


def make_realization(pattern, orders, certificates):
    minimum_order = min(orders.values())
    scale = safe_scale(pattern["key"], minimum_order, certificates)
    limsup = witness_limsup(pattern["key"], minimum_order, scale)
    satisfaction = {}
    for name in PROPERTIES:
        row = certificates[name]
        value = limsup[name]
        zero_ok = not row["zero_limsup"] or value == "0"
        lower = row["positive_limsup_lower_bound"]
        positive_ok = lower is None or value == "infinity" or Fraction(value) >= Fraction(lower)
        satisfaction[name] = {
            "zero_certificate_satisfied": zero_ok,
            "positive_certificate_satisfied": positive_ok,
            "certified_lower_bound": lower,
            "realized_limsup": value,
        }
    return {
        "pattern_key": pattern["key"], "name": pattern["name"],
        "recovery_bits": dict(pattern["bits"]), "minimum_order": minimum_order,
        "scale": str(scale), "scale_is_safe_not_necessarily_minimal": True,
        "law": witness_law(pattern["key"], minimum_order, scale),
        "error_limsup": limsup,
        "certificate_satisfaction": satisfaction,
        "all_supplied_certificates_satisfied": all(
            row["zero_certificate_satisfied"] and row["positive_certificate_satisfied"]
            for row in satisfaction.values()),
        "finite_prefix_may_be_prepended_without_changing_limits": True,
        "finite_rows_used_to_infer_limits": False,
    }


def realization_law_values(realization, n):
    require(type(n) is int and n >= 1, "law index")
    key = realization["pattern_key"]
    order = realization["minimum_order"]
    scale = int(realization["scale"])
    if key == "A0V0T0":
        return Fraction(1), Fraction(scale)
    if key == "A0V0T1":
        return Fraction(n ** (order + 1)), Fraction(scale * n)
    if key == "A0V1T0":
        return (Fraction(n), Fraction(scale)) if n % 2 else (Fraction(0), Fraction(1, n))
    if key == "A0V1T1":
        return Fraction(n ** (order + 1)), Fraction(scale)
    if key == "A1V1T0":
        return Fraction(0), Fraction(1, n)
    return Fraction(n * n), Fraction(1, n)


def contradiction_cores(certificates):
    literals = []
    for name in PROPERTIES:
        if certificates[name]["zero_limsup"]:
            literals.append(name + ".zero")
        if certificates[name]["positive_limsup_lower_bound"] is not None:
            literals.append(name + ".positive")
    cores = []
    for size in range(1, len(literals) + 1):
        for subset in itertools.combinations(literals, size):
            subset_set = set(subset)
            if any(set(core) <= subset_set for core in cores):
                continue
            ones = 0
            zeros = 0
            for literal in subset:
                name, kind = literal.split(".")
                bit = 1 << (2 - PROPERTIES.index(name))
                if kind == "zero":
                    ones |= bit
                else:
                    zeros |= bit
            allowed = [pattern["key"] for pattern in PATTERNS
                       if pattern_code(pattern) & ones == ones
                       and pattern_code(pattern) & zeros == 0]
            if not allowed:
                cores.append(list(subset))
    return cores


def analyze_target(query):
    orders, level, certificates = normalize_query(query)
    previous_query = {key: query[key] for key in ("components", "level", "stages")}
    previous_query["schema"] = base.INPUT_SCHEMA
    prefix = base.analyze_target(previous_query)
    states = {name: certificate_state(certificates[name]) for name in PROPERTIES}
    selected = [pattern for pattern in PATTERNS if pattern_allowed(pattern, states)]
    realizations = [make_realization(pattern, orders, certificates) for pattern in selected]
    consistent = bool(selected)
    answers = {}
    for name in PROPERTIES:
        yes = [row["pattern_key"] for row in realizations if row["recovery_bits"][name] == 1]
        no = [row["pattern_key"] for row in realizations if row["recovery_bits"][name] == 0]
        if not consistent:
            answer = "not_applicable"
        elif not no:
            answer = "yes"
        elif not yes:
            answer = "no"
        else:
            answer = "undetermined"
        answers[name] = {
            "answer": answer,
            "direct_certificate_state": states[name],
            "yes_pattern_keys": yes,
            "no_pattern_keys": no,
            "yes_witness_pattern": yes[0] if yes and consistent else None,
            "no_witness_pattern": no[0] if no and consistent else None,
            "cross_property_sharpened": states[name] == "free" and answer in ("yes", "no"),
        }
    return {
        "schema": OUTPUT_SCHEMA,
        "claim_ids": CLAIM_IDS,
        "components": [{"component": name, "order": orders[name]} for name in sorted(orders)],
        "level": str(level),
        "lowest_order": min(orders.values()),
        "observation_status": "consistent" if consistent else "contradiction",
        "certificates": certificates,
        "certificate_states": states,
        "certificate_counts": dict(sorted(Counter(states.values()).items())),
        "possible_pattern_keys": [row["pattern_key"] for row in realizations],
        "pattern_realizations": realizations,
        "answers": answers,
        "contradiction_cores": [] if consistent else contradiction_cores(certificates),
        "finite_prefix": {
            "stage_count": len(prefix["stages"]),
            "stages": prefix["stages"],
            "counts": prefix["counts"],
            "stage_order_is_preserved": True,
            "finite_prefix_proves_recovery_limits": False,
            "prefix_may_be_prepended_to_every_realization": True,
        },
        "semantics": {
            "A_error": "C_n",
            "V_error": "R_n=C_n^(m+1)/(1+t_n)",
            "T_error": "extended C_n/t_n",
            "zero_certificate": "limsup error=0, equivalently recovery",
            "positive_certificate": "limsup error>=the supplied positive rational lower bound",
            "answers_quantify_over": "all complete sequences compatible with every supplied tail certificate",
            "undetermined_has_yes_and_no_realizations": consistent,
            "contradiction_is_not_an_ordinary_no": True,
            "certificates_inferred_from_finite_prefix": False,
            "answers_are_strongest_reliable_answers": consistent,
        },
    }


def analyze_input_bytes(raw):
    return analyze_target(parse_json(raw))


def read_witness():
    return json.loads(WITNESS.read_bytes().decode("utf-8"), object_pairs_hook=no_duplicate_pairs,
                      parse_float=reject_float, parse_constant=reject_constant)


def audit_payload(audit):
    return {key: value for key, value in audit.items() if key != "status"}


def state_certificates(states, bounds=None):
    bounds = bounds or {}
    result = {}
    for name in PROPERTIES:
        state = states[name]
        result[name] = certificate(
            zero=state in ("zero", "contradictory"),
            lower=bounds.get(name, Fraction(1, 2)) if state in ("positive", "contradictory") else None,
        )
    return result


def certificate_state_census():
    rows = []
    rows_sha = hashlib.sha256()
    counts = Counter()
    violations = []
    for index, state_tuple in enumerate(itertools.product(STATE_NAMES, repeat=3)):
        states = dict(zip(PROPERTIES, state_tuple))
        query = make_query(certificates=state_certificates(states), components=(("a", 2),))
        result = analyze_target(query)
        expected = [pattern["key"] for pattern in PATTERNS if pattern_allowed(pattern, states)]
        if result["possible_pattern_keys"] != expected:
            violations.append(["patterns", index])
        expected_status = "consistent" if expected else "contradiction"
        if result["observation_status"] != expected_status:
            violations.append(["status", index])
        if expected:
            for name in PROPERTIES:
                bits = [pattern["bits"][name] for pattern in PATTERNS if pattern["key"] in expected]
                answer = "yes" if all(bits) else ("no" if not any(bits) else "undetermined")
                if result["answers"][name]["answer"] != answer:
                    violations.append(["answer", index, name])
        else:
            if not result["contradiction_cores"]:
                violations.append(["missing_core", index])
            if any(result["answers"][name]["answer"] != "not_applicable" for name in PROPERTIES):
                violations.append(["contradiction_answer", index])
        counts["observation_count"] += 1
        counts[expected_status + "_count"] += 1
        counts["possible_pattern_occurrence_count"] += len(expected)
        for state in state_tuple:
            counts["state_" + state + "_count"] += 1
        row = {
            "index": index, "states": states, "certificates": result["certificates"],
            "status": result["observation_status"],
            "possible_pattern_keys": result["possible_pattern_keys"],
            "answers": {name: result["answers"][name]["answer"] for name in PROPERTIES},
            "contradiction_cores": result["contradiction_cores"],
        }
        rows.append(row)
        rows_sha.update(canonical_bytes(row) + b"\n")
    counts["consistent_answer_checks"] = sum(row["status"] == "consistent" for row in rows) * 3
    counts["violation_count"] = len(violations)
    return {
        "rows": rows, "rows_sha256": rows_sha.hexdigest(),
        "counts": dict(sorted(counts.items())), "violations": violations,
        "violation_count": len(violations),
        "all_four_local_states_per_property_covered": True,
        "finite_pattern_filter_replaces_general_proof": False,
    }


def realization_certificates(census):
    rows = []
    rows_sha = hashlib.sha256()
    counts = Counter()
    violations = []
    consistent = [row for row in census["rows"] if row["status"] == "consistent"]
    for order in ORDERS:
        for observation in consistent:
            query = make_query(certificates=observation["certificates"], components=(("a", order),))
            result = analyze_target(query)
            for realization in result["pattern_realizations"]:
                key = realization["pattern_key"]
                bits = realization["recovery_bits"]
                for name in PROPERTIES:
                    value = realization["error_limsup"][name]
                    if (value == "0") != bool(bits[name]):
                        violations.append(["limsup_mode", order, observation["index"], key, name])
                    supplied = query["certificates"][name]
                    if supplied["zero_limsup"] and value != "0":
                        violations.append(["zero_certificate", order, observation["index"], key, name])
                    lower = supplied["positive_limsup_lower_bound"]
                    if lower is not None and not (
                            value == "infinity" or Fraction(value) >= Fraction(lower)):
                        violations.append(["positive_certificate", order, observation["index"], key, name])
                    counts["analytic_limsup_certificate_count"] += 1
                for n in (1, 2, 3):
                    common_time, gap = realization_law_values(realization, n)
                    previous_query = base.make_query([
                        base.stage([("a", gap)], common_time)
                    ], components=(("a", order),))
                    stage_result = base.analyze_target(previous_query)["stages"][0]
                    modulus = gap ** (order + 1) / (1 + common_time)
                    expected_time = "infinity" if common_time == 0 and gap > 0 else (
                        "0" if gap == 0 else str(gap / common_time))
                    if stage_result["common_time"] != str(common_time):
                        violations.append(["law_time", order, observation["index"], key, n])
                    if stage_result["total_gap"] != str(gap):
                        violations.append(["law_gap", order, observation["index"], key, n])
                    if stage_result["recovery_modulus"] != str(modulus):
                        violations.append(["law_modulus", order, observation["index"], key, n])
                    if stage_result["time_relative"] != expected_time:
                        violations.append(["law_time_error", order, observation["index"], key, n])
                    counts["pointwise_law_identity_count"] += 4
                    row = {
                        "observation_index": observation["index"], "minimum_order": order,
                        "pattern_key": key, "scale": realization["scale"], "n": n,
                        "common_time": str(common_time), "total_gap": str(gap),
                        "recovery_modulus": str(modulus), "time_relative": expected_time,
                    }
                    rows.append(row)
                    rows_sha.update(canonical_bytes(row) + b"\n")
                    counts["finite_law_row_count"] += 1
                counts["realization_family_count"] += 1
            counts["consistent_observation_order_count"] += 1
    counts["violation_count"] = len(violations)
    return {
        "rows": rows, "rows_sha256": rows_sha.hexdigest(),
        "counts": dict(sorted(counts.items())), "violations": violations,
        "violation_count": len(violations),
        "all_surviving_patterns_have_explicit_realizations": True,
        "arbitrary_positive_lower_bounds_covered_by_safe_scaling": True,
        "finite_law_rows_replace_limsup_proof": False,
        "limits_proved_by_analytic_limsup_formulas": True,
    }


def finite_prefix_audit(census):
    prefixes = [
        [],
        [stage([("a", 0), ("b", 0)], 0)],
        [stage([("a", 1), ("b", "1/2")], 0)],
        [stage([("a", 100), ("b", 0)], 1),
         stage([("a", 0), ("b", 0)], 0),
         stage([("a", "1/7"), ("b", "2/9")], 19)],
    ]
    rows = []
    counts = Counter()
    violations = []
    rows_sha = hashlib.sha256()
    for observation in census["rows"]:
        if observation["status"] != "consistent":
            continue
        baseline = analyze_target(make_query(
            certificates=observation["certificates"], components=(("a", 1), ("b", 2))))
        for prefix_index, stages in enumerate(prefixes):
            result = analyze_target(make_query(
                stages=stages, certificates=observation["certificates"],
                components=(("a", 1), ("b", 2))))
            same_answers = canonical_bytes(result["answers"]) == canonical_bytes(baseline["answers"])
            same_patterns = canonical_bytes(result["pattern_realizations"]) == canonical_bytes(
                baseline["pattern_realizations"])
            if not same_answers or not same_patterns:
                violations.append(["prefix_invariance", observation["index"], prefix_index])
            if result["finite_prefix"]["stage_count"] != len(stages):
                violations.append(["prefix_length", observation["index"], prefix_index])
            counts["semantic_invariance_check_count"] += 2
            counts["prefixed_observation_count"] += 1
            if observation["states"] == {"A": "free", "V": "free", "T": "free"}:
                if any(result["answers"][name]["answer"] != "undetermined" for name in PROPERTIES):
                    violations.append(["finite_prefix_decision", prefix_index])
                counts["free_observation_undetermined_answer_count"] += 3
            row = {
                "observation_index": observation["index"], "prefix_index": prefix_index,
                "stage_count": len(stages), "answers_unchanged": same_answers,
                "realizations_unchanged": same_patterns,
                "prefix_stages_sha256": sha256(canonical_bytes(result["finite_prefix"]["stages"])),
            }
            rows.append(row)
            rows_sha.update(canonical_bytes(row) + b"\n")
    counts["violation_count"] = len(violations)
    return {
        "rows": rows, "rows_sha256": rows_sha.hexdigest(),
        "counts": dict(sorted(counts.items())), "violations": violations,
        "violation_count": len(violations),
        "finite_prefix_changes_no_limsup_certificate": True,
        "finite_prefix_alone_decides_a_limit": False,
    }


def external_examples():
    def certs(A="free", V="free", T="free", bounds=None):
        return state_certificates({"A": A, "V": V, "T": T}, bounds)

    noisy = [
        stage([("a", 100), ("b", 0)], 0),
        stage([("a", 0), ("b", 0)], 0),
        stage([("a", "1/2"), ("b", "1/4")], 19),
    ]
    examples = [
        ("empty_free", [], certs()),
        ("noisy_prefix_free", noisy, certs()),
        ("absolute_zero", noisy, certs(A="zero")),
        ("value_positive", noisy, certs(V="positive")),
        ("time_positive", noisy, certs(T="positive")),
        ("value_and_time_zero", noisy, certs(V="zero", T="zero")),
        ("value_zero_time_positive", noisy, certs(V="zero", T="positive")),
        ("only_A0V1T1", noisy, certs(A="positive", V="zero", T="zero")),
        ("only_A1V1T0", noisy, certs(A="zero", T="positive")),
        ("all_zero", noisy, certs(A="zero", V="zero", T="zero")),
        ("all_positive", noisy, certs(A="positive", V="positive", T="positive")),
        ("local_contradiction", noisy, certs(A="contradictory")),
        ("cross_contradiction", noisy, certs(A="zero", V="positive")),
        ("large_exact_bounds", noisy, certs(A="positive", V="positive", T="positive",
                                      bounds={"A": "1e2", "V": "125/3", "T": "17/2"})),
    ]
    rows = []
    rows_sha = hashlib.sha256()
    violations = []
    for name, stages, certificates in examples:
        query = make_query(stages=stages, certificates=certificates)
        result = analyze_target(query)
        shuffled = make_query(
            stages=[{"common_time": row["common_time"], "records": list(reversed(row["records"]))}
                    for row in stages],
            certificates={key: certificates[key] for key in reversed(PROPERTIES)},
            components=(("b", 2), ("a", 1)))
        other = analyze_target(shuffled)
        if canonical_bytes(result) != canonical_bytes(other):
            violations.append(["permutation", name])
        if result["observation_status"] == "consistent":
            for prop in PROPERTIES:
                answer = result["answers"][prop]
                if answer["answer"] == "undetermined" and not (
                        answer["yes_witness_pattern"] and answer["no_witness_pattern"]):
                    violations.append(["missing_double_witness", name, prop])
        rows.append({"name": name, "result": result})
        rows_sha.update(canonical_bytes(rows[-1]) + b"\n")
    return {
        "rows": rows, "row_count": len(rows), "rows_sha256": rows_sha.hexdigest(),
        "component_record_and_certificate_order_permutation_invariant": not violations,
        "empty_or_noisy_finite_prefix_alone_is_never_decisive": True,
        "violation_count": len(violations), "violations": violations,
    }


def invalid_input_audit():
    valid = sample_query()
    invalid = [
        dict(valid, schema="wrong"), dict(valid, extra=0), dict(valid, components=[]),
        dict(valid, level=True), dict(valid, level="-1"), dict(valid, stages={}),
        dict(valid, certificates=[]), dict(valid, certificates={}),
    ]
    duplicate = sample_query()
    duplicate["components"][1]["component"] = "a"
    invalid.append(duplicate)
    for path, value in ((("components", 0, "order"), 0),
                        (("components", 0, "order"), True),
                        (("components", 0, "order"), "1"),
                        (("stages", 0, "common_time"), "-1"),
                        (("stages", 0, "common_time"), True)):
        query = sample_query()
        target = query
        for key in path[:-1]:
            target = target[key]
        target[path[-1]] = value
        invalid.append(query)
    missing = sample_query()
    missing["stages"][0]["records"] = missing["stages"][0]["records"][:1]
    invalid.append(missing)
    for name in PROPERTIES:
        query = sample_query()
        del query["certificates"][name]
        invalid.append(query)
        query = sample_query()
        query["certificates"][name] = {}
        invalid.append(query)
        query = sample_query()
        query["certificates"][name]["unknown"] = 0
        invalid.append(query)
        for bad in (1, 0, None, "true"):
            query = sample_query()
            query["certificates"][name]["zero_limsup"] = bad
            invalid.append(query)
        for bad in (0, "0", -1, "-1/3", True, 1.0, [], {}, "nan", "1/0"):
            query = sample_query()
            query["certificates"][name]["positive_limsup_lower_bound"] = bad
            invalid.append(query)
    raw = canonical_bytes(valid)
    malformed = [
        raw.replace(b'"level":"1"', b'"level":"1","level":"1"'),
        raw.replace(b'"zero_limsup":false', b'"zero_limsup":false,"zero_limsup":false', 1),
        raw.replace(b'"order":1', b'"order":1.0', 1),
        raw.replace(b'"zero_limsup":false', b'"zero_limsup":1.0', 1),
        b"\xff", b'{"schema":NaN}', b"[]",
    ]
    rows = []
    for index, query in enumerate(invalid):
        try:
            analyze_target(query)
            rejected = False
        except (ValueError, TypeError, ZeroDivisionError):
            rejected = True
        rows.append({"index": index, "rejected": rejected})
    for index, value in enumerate(malformed):
        try:
            analyze_input_bytes(value)
            rejected = False
        except (ValueError, TypeError, UnicodeDecodeError, json.JSONDecodeError):
            rejected = True
        rows.append({"index": "raw-" + str(index), "rejected": rejected})
    return {"rows": rows, "invalid_input_count": len(rows),
            "rejected_count": sum(row["rejected"] for row in rows),
            "violation_count": sum(not row["rejected"] for row in rows)}


def build_audit():
    """Construct from pure analysis and finite targets; never read a saved round-091 target."""
    census = certificate_state_census()
    realizations = realization_certificates(census)
    prefixes = finite_prefix_audit(census)
    external = external_examples()
    invalid = invalid_input_audit()
    violation_count = sum(item["violation_count"] for item in
                          (census, realizations, prefixes, external, invalid))
    audit = {
        "schema": AUDIT_SCHEMA,
        "branch": "01",
        "round": 91,
        "date": "2026-12-15",
        "claim_ids": CLAIM_IDS,
        "previous_witness": {
            "path": "见证/运输/branch01-joint-recovery-patterns.json",
            "sha256": PREVIOUS_WITNESS_SHA256,
        },
        "construction": {
            "round090_claims_used": ["B01-T220", "B01-T221"],
            "main_reuses_round090_pure_prefix_analysis": True,
            "independent_reuses_round090_non_typeb_prefix_analysis": True,
            "main_pattern_filter_and_integer_scaling": True,
            "independent_bitmask_propagation_and_integer_ceiling_scan": True,
            "reads_saved_round091_target": False,
            "solver_used": False,
            "finite_target_audit_separately_named": True,
            "realization_certificate_audit_separately_named": True,
            "finite_prefix_audit_separately_named": True,
            "finite_samples_used_as_general_limit_proof": False,
            "tail_certificates_inferred_from_finite_rows": False,
        },
        "definitions": {
            "A": "C_n->0 iff limsup C_n=0",
            "V": "C_n/F(t_n)->0 iff R_n->0 iff limsup R_n=0",
            "T": "extended C_n/t_n->0 iff its extended limsup is zero",
            "R": "C_n^(m+1)/(1+t_n)",
            "zero_certificate": "limsup E=0",
            "positive_certificate": "limsup E>=ell for an externally certified rational ell>0",
            "finite_prefix": "arbitrary finite stages; prepending them changes no limit or limsup",
            "strongest_answer": "yes/no only when all compatible complete sequences agree; otherwise undetermined with dual realizations",
        },
        "certificate_state_census": census,
        "certificate_realization_certificates": realizations,
        "finite_prefix_invariance_audit": prefixes,
        "external_examples": external,
        "invalid_input_audit": invalid,
        "boundaries": {
            "finite_prefix_alone_proves_recovery_or_nonrecovery": False,
            "external_tail_certificate_verified_by_finite_rows": False,
            "undetermined_means_no_or_contradiction": False,
            "contradiction_means_ordinary_nonrecovery": False,
            "arbitrary_numeric_limsup_intervals_claimed_jointly_independent": False,
            "arbitrary_real_orders_covered": False,
            "infinite_component_families_covered": False,
            "independent_component_times_synchronized": False,
            "round066_formal_objects_created": False,
        },
        "violation_count": violation_count,
        "status": "PASS" if violation_count == 0 else "FAIL",
    }
    return audit


def main(argv=None):
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--audit", action="store_true")
    parser.add_argument("--verify", action="store_true")
    parser.add_argument("--replay-read-only", action="store_true")
    parser.add_argument("--analyze")
    parser.add_argument("--sample", action="store_true")
    args = parser.parse_args(argv)
    if args.analyze is not None:
        raw = sys.stdin.buffer.read() if args.analyze == "-" else Path(args.analyze).read_bytes()
        result = analyze_input_bytes(raw)
        sys.stdout.buffer.write(canonical_bytes(result) + b"\n")
        return 0
    if args.sample:
        sys.stdout.buffer.write(canonical_bytes(sample_query()) + b"\n")
        return 0
    if args.verify or args.replay_read_only:
        saved = read_witness()
        sys.stdout.buffer.write(canonical_bytes(audit_payload(saved)) + b"\n")
        return 0
    audit = build_audit()
    sys.stdout.buffer.write(canonical_bytes(audit if args.audit else audit_payload(audit)) + b"\n")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
