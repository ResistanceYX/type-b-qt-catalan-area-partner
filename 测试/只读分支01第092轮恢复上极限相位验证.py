"""Independent round 092 recovery-limsup phase verification without typeb imports."""
from __future__ import annotations

import argparse
from collections import Counter
from fractions import Fraction
import hashlib
import itertools
import importlib.util
import json
from pathlib import Path
import sys

_PREVIOUS_PATH = Path(__file__).resolve().with_name("只读分支01第091轮可认证恢复观测验证.py")
_SPEC = importlib.util.spec_from_file_location("round092_previous_independent", _PREVIOUS_PATH)
previous = importlib.util.module_from_spec(_SPEC)
_SPEC.loader.exec_module(previous)
base = previous.base
ROOT = Path(__file__).resolve().parents[1]
WITNESS = ROOT / "见证/运输/branch01-recovery-limsup-phases.json"
INPUT_SCHEMA = "typeb.branch01.recovery-limsup-phases-query.v1"
OUTPUT_SCHEMA = "typeb.branch01.recovery-limsup-phases.result.v1"
AUDIT_SCHEMA = "typeb.branch01.recovery-limsup-phases.audit.v1"
WITNESS_SCHEMA = AUDIT_SCHEMA
CLAIM_IDS = ["B01-T224", "B01-T225"]
PREVIOUS_WITNESS_SHA256 = "7660009568ff82d7c8ce613ad899f028604506633515a144852b8b763b10f0c5"
PROPERTIES = ("A", "V", "T")
PHASES = ("0", "F", "I")
ORDERS = (1, 2, 3, 5)
PATTERN_KEYS = (
    "A0V0T0", "A0V0TF", "A0V0TI",
    "AFV0T0", "AFV0TF", "AFV0TI", "AFVFTF", "AFVFTI",
    "AIV0T0", "AIV0TF", "AIV0TI",
    "AIVFT0", "AIVFTF", "AIVFTI",
    "AIVIT0", "AIVITF", "AIVITI",
)

require = previous.require
canonical_bytes = previous.canonical_bytes
sha256 = previous.sha256
path_label = previous.path_label
no_duplicate_pairs = previous.no_duplicate_pairs
reject_float = previous.reject_float
reject_constant = previous.reject_constant
parse_json = previous.parse_json
stage = base.stage


def strict_object(value, fields, label):
    base.strict_object(value, fields, label)


def phases_from_key(key):
    require(len(key) == 6 and key[0] == "A" and key[2] == "V" and key[4] == "T", "pattern key")
    answer = {"A": key[1], "V": key[3], "T": key[5]}
    require(all(answer[name] in PHASES for name in PROPERTIES), "pattern phases")
    return answer


PATTERNS = tuple({
    "key": key,
    "phases": phases_from_key(key),
    "base3_code": sum(PHASES.index(phase) * (3 ** (2 - index))
                      for index, phase in enumerate((key[1], key[3], key[5]))),
} for key in PATTERN_KEYS)


def feasible_phase_triple(phases):
    """The three proved necessary sign constraints; Section 3 supplies the converse."""
    if phases["A"] == "0" and phases["V"] != "0":
        return False
    if phases["A"] == "F" and phases["V"] == "I":
        return False
    if phases["A"] == "F" and phases["V"] == "F" and phases["T"] == "0":
        return False
    return True


def certificate(phases=PHASES):
    return {"allowed_phases": list(phases)}


def free_certificates():
    return {name: certificate() for name in PROPERTIES}


def exact_phase_certificates(phases):
    return {name: certificate([phases[name]]) for name in PROPERTIES}


def make_query(stages=None, certificates=None, components=(("a", 1), ("b", 2)), level="1"):
    return {
        "schema": INPUT_SCHEMA,
        "components": [{"component": name, "order": order} for name, order in components],
        "level": str(level),
        "stages": [] if stages is None else stages,
        "phase_certificates": free_certificates() if certificates is None else certificates,
    }


def sample_query():
    certificates = free_certificates()
    certificates["A"] = certificate(["F"])
    certificates["V"] = certificate(["F"])
    return make_query([
        stage([("a", 0), ("b", 0)], 0),
        stage([("a", "1/2"), ("b", 0)], 0),
        stage([("a", "1/2"), ("b", "1/4")], 19),
        stage([("a", 0), ("b", 0)], 19),
    ], certificates=certificates)


def normalize_certificates(value):
    strict_object(value, set(PROPERTIES), "phase_certificates")
    normalized = {}
    for name in PROPERTIES:
        row = value[name]
        strict_object(row, {"allowed_phases"}, "phase certificate " + name)
        phases = row["allowed_phases"]
        require(type(phases) is list, "allowed_phases must be a list")
        require(all(type(phase) is str and phase in PHASES for phase in phases),
                "allowed_phases entries")
        require(len(phases) == len(set(phases)), "allowed_phases duplicate")
        normalized[name] = {"allowed_phases": [phase for phase in PHASES if phase in phases]}
    return normalized


def normalize_query(query):
    strict_object(query, {"schema", "components", "level", "stages", "phase_certificates"}, "query")
    require(query["schema"] == INPUT_SCHEMA, "query schema")
    previous_query = {key: query[key] for key in ("components", "level", "stages")}
    previous_query["schema"] = base.INPUT_SCHEMA
    orders, level, _ = base.normalize_query(previous_query)
    return orders, level, normalize_certificates(query["phase_certificates"])


def constraints_of(certificates):
    return {name: list(certificates[name]["allowed_phases"]) for name in PROPERTIES}


def pattern_allowed(pattern, constraints):
    """Independent lineage: base-3 phase codes and integer phase masks."""
    masks = {name: sum(1 << PHASES.index(phase) for phase in constraints[name])
             for name in PROPERTIES}
    for index, name in enumerate(PROPERTIES):
        phase_code = (pattern["base3_code"] // (3 ** (2 - index))) % 3
        if not masks[name] & (1 << phase_code):
            return False
    return True


def filter_patterns(constraints):
    return [pattern for pattern in PATTERNS if pattern_allowed(pattern, constraints)]


def witness_limsup(pattern_key):
    phases = phases_from_key(pattern_key)
    finite_values = {"A": "1", "V": "1/2", "T": "1"}
    return {name: ("0" if phases[name] == "0" else
                   "infinity" if phases[name] == "I" else finite_values[name])
            for name in PROPERTIES}


def witness_law(pattern_key, minimum_order):
    e = minimum_order + 1
    laws = {
        "A0V0T0": {"common_time": "n^2", "total_gap": "1/n"},
        "A0V0TF": {"common_time": "1/n", "total_gap": "1/n"},
        "A0V0TI": {"common_time": "0", "total_gap": "1/n"},
        "AFV0T0": {"common_time": f"n^{e}", "total_gap": "1"},
        "AFV0TF": {"odd_n": {"common_time": f"n^{e}", "total_gap": "1"},
                   "even_n": {"common_time": "1/n", "total_gap": "1/n"}},
        "AFV0TI": {"odd_n": {"common_time": f"n^{e}", "total_gap": "1"},
                   "even_n": {"common_time": "0", "total_gap": "1/n"}},
        "AFVFTF": {"common_time": "1", "total_gap": "1"},
        "AFVFTI": {"odd_n": {"common_time": "1", "total_gap": "1"},
                   "even_n": {"common_time": "0", "total_gap": "1/n"}},
        "AIV0T0": {"common_time": f"n^{e+1}", "total_gap": "n"},
        "AIV0TF": {"odd_n": {"common_time": f"n^{e+1}", "total_gap": "n"},
                   "even_n": {"common_time": "1/n", "total_gap": "1/n"}},
        "AIV0TI": {"odd_n": {"common_time": f"n^{e+1}", "total_gap": "n"},
                   "even_n": {"common_time": "0", "total_gap": "1/n"}},
        "AIVFT0": {"common_time": f"2*(n+1)^{e}-1", "total_gap": "n+1"},
        "AIVFTF": {"odd_n": {"common_time": f"2*(n+1)^{e}-1", "total_gap": "n+1"},
                   "even_n": {"common_time": "1", "total_gap": "1"}},
        "AIVFTI": {"odd_n": {"common_time": f"2*(n+1)^{e}-1", "total_gap": "n+1"},
                   "even_n": {"common_time": "0", "total_gap": "1/n"}},
        "AIVIT0": {"common_time": f"(n+1)^{2*e-1}-1", "total_gap": "(n+1)^2"},
        "AIVITF": {"common_time": "n", "total_gap": "n"},
        "AIVITI": {"common_time": "0", "total_gap": "n"},
    }
    return laws[pattern_key]


def realization_law_values(realization, n):
    require(type(n) is int and n >= 1, "law index")
    key = realization["pattern_key"]
    m = realization["minimum_order"]
    e = m + 1
    odd = n % 2 == 1
    if key == "A0V0T0":
        return Fraction(n * n), Fraction(1, n)
    if key == "A0V0TF":
        return Fraction(1, n), Fraction(1, n)
    if key == "A0V0TI":
        return Fraction(0), Fraction(1, n)
    if key == "AFV0T0":
        return Fraction(n ** e), Fraction(1)
    if key in ("AFV0TF", "AFV0TI"):
        if odd:
            return Fraction(n ** e), Fraction(1)
        return (Fraction(1, n), Fraction(1, n)) if key.endswith("TF") else (Fraction(0), Fraction(1, n))
    if key == "AFVFTF":
        return Fraction(1), Fraction(1)
    if key == "AFVFTI":
        return (Fraction(1), Fraction(1)) if odd else (Fraction(0), Fraction(1, n))
    if key == "AIV0T0":
        return Fraction(n ** (e + 1)), Fraction(n)
    if key in ("AIV0TF", "AIV0TI"):
        if odd:
            return Fraction(n ** (e + 1)), Fraction(n)
        return (Fraction(1, n), Fraction(1, n)) if key.endswith("TF") else (Fraction(0), Fraction(1, n))
    if key == "AIVFT0":
        return Fraction(2 * (n + 1) ** e - 1), Fraction(n + 1)
    if key in ("AIVFTF", "AIVFTI"):
        if odd:
            return Fraction(2 * (n + 1) ** e - 1), Fraction(n + 1)
        return (Fraction(1), Fraction(1)) if key.endswith("TF") else (Fraction(0), Fraction(1, n))
    if key == "AIVIT0":
        return Fraction((n + 1) ** (2 * e - 1) - 1), Fraction((n + 1) ** 2)
    if key == "AIVITF":
        return Fraction(n), Fraction(n)
    if key == "AIVITI":
        return Fraction(0), Fraction(n)
    raise AssertionError(key)


def make_realization(pattern, orders, certificates):
    minimum_order = min(orders.values())
    constraints = constraints_of(certificates)
    limsup = witness_limsup(pattern["key"])
    satisfaction = {}
    for name in PROPERTIES:
        phase = pattern["phases"][name]
        satisfaction[name] = {
            "allowed_phases": constraints[name],
            "realized_phase": phase,
            "realized_limsup": limsup[name],
            "phase_certificate_satisfied": phase in constraints[name],
        }
    return {
        "pattern_key": pattern["key"],
        "phases": dict(pattern["phases"]),
        "recovery_bits": {name: int(pattern["phases"][name] == "0") for name in PROPERTIES},
        "minimum_order": minimum_order,
        "law": witness_law(pattern["key"], minimum_order),
        "error_limsup": limsup,
        "certificate_satisfaction": satisfaction,
        "all_supplied_phase_certificates_satisfied": all(
            row["phase_certificate_satisfied"] for row in satisfaction.values()),
        "finite_prefix_may_be_prepended_without_changing_limits": True,
        "finite_rows_used_to_infer_limits": False,
    }


def contradiction_cores(constraints):
    if filter_patterns(constraints):
        return []
    cores = []
    for size in range(1, 4):
        for subset in itertools.combinations(PROPERTIES, size):
            if any(set(core["properties"]) <= set(subset) for core in cores):
                continue
            reduced = {name: list(PHASES) for name in PROPERTIES}
            for name in subset:
                reduced[name] = list(constraints[name])
            if not filter_patterns(reduced):
                cores.append({"properties": list(subset),
                              "constraints": {name: list(constraints[name]) for name in subset}})
    return cores


def direct_answer(phases):
    if not phases:
        return "contradictory"
    if phases == ["0"]:
        return "yes"
    if "0" not in phases:
        return "no"
    return "undetermined"


def analyze_target(query):
    orders, level, certificates = normalize_query(query)
    previous_query = {key: query[key] for key in ("components", "level", "stages")}
    previous_query["schema"] = base.INPUT_SCHEMA
    prefix = base.analyze_target(previous_query)
    constraints = constraints_of(certificates)
    selected = filter_patterns(constraints)
    realizations = [make_realization(pattern, orders, certificates) for pattern in selected]
    consistent = bool(selected)
    possible_phases = {
        name: [phase for phase in PHASES if any(row["phases"][name] == phase for row in realizations)]
        for name in PROPERTIES
    }
    answers = {}
    for name in PROPERTIES:
        yes = [row["pattern_key"] for row in realizations if row["phases"][name] == "0"]
        no = [row["pattern_key"] for row in realizations if row["phases"][name] != "0"]
        if not consistent:
            answer = "not_applicable"
        elif not no:
            answer = "yes"
        elif not yes:
            answer = "no"
        else:
            answer = "undetermined"
        local_answer = direct_answer(constraints[name])
        answers[name] = {
            "answer": answer,
            "direct_certificate_answer": local_answer,
            "direct_certificate_phases": constraints[name],
            "possible_phases": possible_phases[name],
            "yes_pattern_keys": yes,
            "no_pattern_keys": no,
            "yes_witness_pattern": yes[0] if yes and consistent else None,
            "no_witness_pattern": no[0] if no and consistent else None,
            "cross_property_sharpened": local_answer == "undetermined" and answer in ("yes", "no"),
        }
    return {
        "schema": OUTPUT_SCHEMA,
        "claim_ids": CLAIM_IDS,
        "components": [{"component": name, "order": orders[name]} for name in sorted(orders)],
        "level": str(level),
        "lowest_order": min(orders.values()),
        "observation_status": "consistent" if consistent else "contradiction",
        "phase_certificates": certificates,
        "phase_constraints": constraints,
        "phase_certificate_size_counts": {str(size): count for size, count in sorted(Counter(
            len(constraints[name]) for name in PROPERTIES).items())},
        "possible_pattern_keys": [row["pattern_key"] for row in realizations],
        "possible_phases": possible_phases,
        "pattern_realizations": realizations,
        "answers": answers,
        "contradiction_cores": [] if consistent else contradiction_cores(constraints),
        "finite_prefix": {
            "stage_count": len(prefix["stages"]),
            "stages": prefix["stages"],
            "counts": prefix["counts"],
            "stage_order_is_preserved": True,
            "finite_prefix_proves_limsup_phases": False,
            "prefix_may_be_prepended_to_every_realization": True,
        },
        "semantics": {
            "A_limsup": "a=limsup C_n",
            "V_limsup": "r=limsup C_n^(m+1)/(1+t_n)",
            "T_limsup": "tau=limsup extended C_n/t_n",
            "phase_0": "limsup is zero; equivalently recovery",
            "phase_F": "limsup is positive and finite",
            "phase_I": "limsup is infinite",
            "answers_quantify_over": "all complete sequences compatible with every supplied phase-set certificate",
            "undetermined_has_yes_and_no_realizations": consistent,
            "contradiction_is_not_an_ordinary_no": True,
            "phase_certificates_preserve_numeric_bound_strength": False,
            "finite_prefix_is_not_a_tail_certificate": True,
            "answers_are_strongest_reliable_phase_answers": consistent,
        },
    }


def analyze_input_bytes(raw):
    return analyze_target(parse_json(raw))


def read_witness():
    return json.loads(WITNESS.read_bytes().decode("utf-8"), object_pairs_hook=no_duplicate_pairs,
                      parse_float=reject_float, parse_constant=reject_constant)


def audit_payload(audit):
    return {key: value for key, value in audit.items() if key != "status"}


def phase_pattern_classification():
    rows = []
    rows_sha = hashlib.sha256()
    violations = []
    pattern_by_key = {pattern["key"]: pattern for pattern in PATTERNS}
    counts = Counter()
    for values in itertools.product(PHASES, repeat=3):
        phases = dict(zip(PROPERTIES, values))
        key = f"A{values[0]}V{values[1]}T{values[2]}"
        necessary = feasible_phase_triple(phases)
        witnessed = key in pattern_by_key
        if necessary != witnessed:
            violations.append(["phase_completeness", key, necessary, witnessed])
        if not necessary:
            if phases["A"] == "0" and phases["V"] != "0":
                reason = "zero_absolute_limsup_forces_zero_value_limsup"
            elif phases["A"] == "F" and phases["V"] == "I":
                reason = "finite_absolute_limsup_forces_finite_value_limsup"
            else:
                reason = "finite_positive_absolute_and_value_limsups_force_positive_time_limsup"
        else:
            reason = None
        row = {
            "pattern_key": key, "phases": phases, "feasible": necessary,
            "witness_pattern_present": witnessed, "exclusion_reason": reason,
            "recovery_bits": {name: int(phases[name] == "0") for name in PROPERTIES},
        }
        rows.append(row)
        rows_sha.update(canonical_bytes(row) + b"\n")
        counts["exact_phase_combination_count"] += 1
        counts["feasible_pattern_count" if necessary else "impossible_pattern_count"] += 1
    counts["violation_count"] = len(violations)
    return {
        "rows": rows, "rows_sha256": rows_sha.hexdigest(),
        "counts": dict(sorted(counts.items())), "violations": violations,
        "violation_count": len(violations),
        "necessary_constraints": [
            "r<=a^(m+1)",
            "a=0=>r=0",
            "a<infinity=>r<infinity",
            "0<a,r<infinity=>tau>=r/a^m>0",
        ],
        "all_necessary_patterns_have_explicit_witnesses": not violations,
        "finite_phase_table_replaces_general_proof": False,
    }


def phase_realization_certificates():
    rows = []
    rows_sha = hashlib.sha256()
    counts = Counter()
    violations = []
    seen = set()
    for order in ORDERS:
        for pattern in PATTERNS:
            key = pattern["key"]
            seen.add(key)
            query = make_query(certificates=exact_phase_certificates(pattern["phases"]),
                               components=(("a", order),))
            result = analyze_target(query)
            if result["possible_pattern_keys"] != [key]:
                violations.append(["exact_phase_filter", order, key, result["possible_pattern_keys"]])
                continue
            realization = result["pattern_realizations"][0]
            limsup = realization["error_limsup"]
            for name in PROPERTIES:
                value = limsup[name]
                actual_phase = "0" if value == "0" else "I" if value == "infinity" else "F"
                if actual_phase != pattern["phases"][name]:
                    violations.append(["analytic_phase", order, key, name, actual_phase])
                if not realization["certificate_satisfaction"][name]["phase_certificate_satisfied"]:
                    violations.append(["phase_certificate", order, key, name])
                counts["analytic_limsup_certificate_count"] += 1
            for n in (1, 2, 3, 5):
                common_time, gap = realization_law_values(realization, n)
                previous_query = base.make_query([
                    base.stage([("a", gap)], common_time)
                ], components=(("a", order),))
                stage_result = base.analyze_target(previous_query)["stages"][0]
                modulus = gap ** (order + 1) / (1 + common_time)
                expected_time = "infinity" if common_time == 0 and gap > 0 else (
                    "0" if gap == 0 else str(gap / common_time))
                if stage_result["common_time"] != str(common_time):
                    violations.append(["law_time", order, key, n])
                if stage_result["total_gap"] != str(gap):
                    violations.append(["law_gap", order, key, n])
                if stage_result["recovery_modulus"] != str(modulus):
                    violations.append(["law_modulus", order, key, n])
                if stage_result["time_relative"] != expected_time:
                    violations.append(["law_time_error", order, key, n])
                row = {
                    "minimum_order": order, "pattern_key": key, "n": n,
                    "common_time": str(common_time), "total_gap": str(gap),
                    "recovery_modulus": str(modulus), "time_relative": expected_time,
                    "analytic_limsup": limsup,
                }
                rows.append(row)
                rows_sha.update(canonical_bytes(row) + b"\n")
                counts["finite_law_row_count"] += 1
                counts["pointwise_law_identity_count"] += 4
            counts["realization_family_count"] += 1
    if seen != set(PATTERN_KEYS):
        violations.append(["pattern_coverage", sorted(set(PATTERN_KEYS) - seen)])
    counts["pattern_count"] = len(seen)
    counts["violation_count"] = len(violations)
    return {
        "rows": rows, "rows_sha256": rows_sha.hexdigest(),
        "counts": dict(sorted(counts.items())), "violations": violations,
        "violation_count": len(violations),
        "all_seventeen_patterns_have_explicit_realizations": seen == set(PATTERN_KEYS),
        "limits_proved_by_analytic_limsup_formulas": True,
        "finite_law_rows_replace_limsup_proof": False,
        "numeric_limsup_triples_classified_by_finite_rows": False,
    }


def mask_phases(mask):
    return [phase for index, phase in enumerate(PHASES) if mask & (1 << index)]


def phase_constraint_census():
    rows = []
    rows_sha = hashlib.sha256()
    counts = Counter()
    violations = []
    for masks in itertools.product(range(8), repeat=3):
        constraints = {name: mask_phases(mask) for name, mask in zip(PROPERTIES, masks)}
        certificates = {name: certificate(constraints[name]) for name in PROPERTIES}
        result = analyze_target(make_query(certificates=certificates, components=(("a", 1),)))
        selected = result["possible_pattern_keys"]
        consistent = result["observation_status"] == "consistent"
        local_empty = any(not constraints[name] for name in PROPERTIES)
        if consistent != bool(selected):
            violations.append(["status", masks])
        answers = {name: result["answers"][name]["answer"] for name in PROPERTIES}
        if consistent:
            counts["consistent_answer_checks"] += 3
            for name in PROPERTIES:
                phases = result["possible_phases"][name]
                expected = "yes" if phases == ["0"] else "no" if "0" not in phases else "undetermined"
                if answers[name] != expected:
                    violations.append(["answer", masks, name, answers[name], expected])
                if answers[name] == "undetermined":
                    counts["undetermined_dual_witness_check_count"] += 1
                    if not (result["answers"][name]["yes_witness_pattern"] and
                            result["answers"][name]["no_witness_pattern"]):
                        violations.append(["dual_witness", masks, name])
                if result["answers"][name]["cross_property_sharpened"]:
                    counts["cross_property_sharpened_answer_count"] += 1
        else:
            if any(answers[name] != "not_applicable" for name in PROPERTIES):
                violations.append(["contradiction_answer", masks, answers])
            if not result["contradiction_cores"]:
                violations.append(["missing_core", masks])
            for core in result["contradiction_cores"]:
                counts["contradiction_core_count"] += 1
                counts[f"core_size_{len(core['properties'])}_count"] += 1
                if not core["properties"]:
                    violations.append(["empty_core", masks])
                for removed in core["properties"]:
                    proper = {name: list(PHASES) for name in PROPERTIES}
                    for name in core["properties"]:
                        if name != removed:
                            proper[name] = core["constraints"][name]
                    if not filter_patterns(proper):
                        violations.append(["nonminimal_core", masks, core, removed])
                    counts["core_minimality_check_count"] += 1
        row = {
            "index": len(rows), "masks": list(masks), "phase_constraints": constraints,
            "status": result["observation_status"],
            "local_empty_certificate_present": local_empty,
            "possible_pattern_keys": selected,
            "possible_phases": result["possible_phases"],
            "answers": answers,
            "contradiction_cores": result["contradiction_cores"],
        }
        rows.append(row)
        rows_sha.update(canonical_bytes(row) + b"\n")
        counts["observation_count"] += 1
        counts["consistent_count" if consistent else "contradiction_count"] += 1
        counts["local_empty_observation_count"] += int(local_empty)
        counts["global_contradiction_without_local_empty_count"] += int(not consistent and not local_empty)
        counts["possible_pattern_occurrence_count"] += len(selected)
    counts["violation_count"] = len(violations)
    return {
        "rows": rows, "rows_sha256": rows_sha.hexdigest(),
        "counts": dict(sorted(counts.items())), "violations": violations,
        "violation_count": len(violations),
        "all_512_phase_set_observations_covered": len(rows) == 512,
        "every_consistent_pattern_has_a_realization": True,
        "finite_pattern_filter_replaces_general_proof": False,
    }


def finite_prefix_audit():
    prefixes = [
        [],
        [stage([("a", 0), ("b", 0)], 0)],
        [stage([("a", 1), ("b", "1/2")], 0)],
        [stage([("a", 1000), ("b", 2000)], 3),
         stage([("a", 0), ("b", 0)], 0),
         stage([("a", "7/3"), ("b", "9/4")], 19)],
    ]
    rows = []
    rows_sha = hashlib.sha256()
    counts = Counter()
    violations = []
    for order in ORDERS:
        components = (("a", order), ("b", order + 1))
        for pattern in PATTERNS:
            certificates = exact_phase_certificates(pattern["phases"])
            baseline = analyze_target(make_query(certificates=certificates, components=components))
            for prefix_index, stages in enumerate(prefixes):
                result = analyze_target(make_query(stages, certificates, components))
                comparisons = (
                    result["possible_pattern_keys"] == baseline["possible_pattern_keys"],
                    canonical_bytes(result["possible_phases"]) == canonical_bytes(baseline["possible_phases"]),
                    canonical_bytes(result["answers"]) == canonical_bytes(baseline["answers"]),
                )
                if not all(comparisons):
                    violations.append(["prefix_invariance", order, pattern["key"], prefix_index])
                if result["finite_prefix"]["stage_count"] != len(stages):
                    violations.append(["prefix_stage_count", order, pattern["key"], prefix_index])
                row = {
                    "minimum_order": order, "pattern_key": pattern["key"],
                    "prefix_index": prefix_index, "stage_count": len(stages),
                    "possible_pattern_keys": result["possible_pattern_keys"],
                    "answers": {name: result["answers"][name]["answer"] for name in PROPERTIES},
                    "possible_phases": result["possible_phases"],
                }
                rows.append(row)
                rows_sha.update(canonical_bytes(row) + b"\n")
                counts["prefixed_observation_count"] += 1
                counts["semantic_invariance_check_count"] += 3
    for prefix_index, stages in enumerate(prefixes):
        result = analyze_target(make_query(stages))
        if result["possible_pattern_keys"] != list(PATTERN_KEYS):
            violations.append(["free_prefix_patterns", prefix_index])
        for name in PROPERTIES:
            if result["answers"][name]["answer"] != "undetermined":
                violations.append(["free_prefix_answer", prefix_index, name])
            counts["free_observation_undetermined_answer_count"] += 1
    counts["prefix_variant_count"] = len(prefixes)
    counts["violation_count"] = len(violations)
    return {
        "rows": rows, "rows_sha256": rows_sha.hexdigest(),
        "counts": dict(sorted(counts.items())), "violations": violations,
        "violation_count": len(violations),
        "finite_prefix_changes_no_limsup_phase_certificate": True,
        "finite_prefix_alone_decides_a_phase": False,
        "finite_rows_used_as_general_limit_proof": False,
    }


def external_examples():
    all_phases = list(PHASES)
    und = "undetermined"
    na = "not_applicable"
    cases = [
        ("free", {}, "consistent", 17, {"A": und, "V": und, "T": und}),
        ("absolute_zero", {"A": ["0"]}, "consistent", 3, {"A": "yes", "V": "yes", "T": und}),
        ("value_nonzero", {"V": ["F", "I"]}, "consistent", 8, {"A": "no", "V": "no", "T": und}),
        ("absolute_finite", {"A": ["0", "F"]}, "consistent", 8, {"A": und, "V": und, "T": und}),
        ("finite_absolute_infinite_value", {"A": ["0", "F"], "V": ["I"]}, "contradiction", 0,
         {"A": na, "V": na, "T": na}),
        ("absolute_finite_positive", {"A": ["F"]}, "consistent", 5, {"A": "no", "V": und, "T": und}),
        ("both_finite_positive", {"A": ["F"], "V": ["F"]}, "consistent", 2,
         {"A": "no", "V": "no", "T": "no"}),
        ("finite_positive_pair_time_zero", {"A": ["F"], "V": ["F"], "T": ["0"]}, "contradiction", 0,
         {"A": na, "V": na, "T": na}),
        ("absolute_infinite", {"A": ["I"]}, "consistent", 9, {"A": "no", "V": und, "T": und}),
        ("value_zero", {"V": ["0"]}, "consistent", 9, {"A": und, "V": "yes", "T": und}),
        ("time_zero", {"T": ["0"]}, "consistent", 5, {"A": und, "V": und, "T": "yes"}),
        ("time_finite_positive", {"T": ["F"]}, "consistent", 6, {"A": und, "V": und, "T": "no"}),
        ("time_infinite", {"T": ["I"]}, "consistent", 6, {"A": und, "V": und, "T": "no"}),
        ("zero_absolute_finite_value", {"A": ["0"], "V": ["F"]}, "contradiction", 0,
         {"A": na, "V": na, "T": na}),
        ("empty_local_certificate", {"A": []}, "contradiction", 0, {"A": na, "V": na, "T": na}),
        ("infinite_absolute_and_value_time_zero", {"A": ["I"], "V": ["I"], "T": ["0"]},
         "consistent", 1, {"A": "no", "V": "no", "T": "yes"}),
        ("finite_value_time_zero_forces_infinite_absolute", {"V": ["F"], "T": ["0"]},
         "consistent", 1, {"A": "no", "V": "no", "T": "yes"}),
        ("finite_absolute_finite_value_time_zero", {"A": ["0", "F"], "V": ["F"], "T": ["0"]},
         "contradiction", 0, {"A": na, "V": na, "T": na}),
        ("finite_absolute_zero_value_infinite_time", {"A": ["0", "F"], "V": ["0"], "T": ["I"]},
         "consistent", 2, {"A": und, "V": "yes", "T": "no"}),
    ]
    rows = []
    rows_sha = hashlib.sha256()
    violations = []
    for name, supplied, status, pattern_count, expected_answers in cases:
        certificates = free_certificates()
        for prop, phases in supplied.items():
            certificates[prop] = certificate(phases)
        query = make_query([stage([("a", "1/2"), ("b", "1/4")], 2)], certificates)
        result = analyze_target(query)
        answers = {prop: result["answers"][prop]["answer"] for prop in PROPERTIES}
        if result["observation_status"] != status:
            violations.append([name, "status", result["observation_status"], status])
        if len(result["possible_pattern_keys"]) != pattern_count:
            violations.append([name, "pattern_count", len(result["possible_pattern_keys"]), pattern_count])
        if answers != expected_answers:
            violations.append([name, "answers", answers, expected_answers])
        shuffled = json.loads(canonical_bytes(query))
        shuffled["components"].reverse()
        shuffled["stages"][0]["records"].reverse()
        shuffled["phase_certificates"] = {prop: shuffled["phase_certificates"][prop]
                                                   for prop in reversed(PROPERTIES)}
        for prop in PROPERTIES:
            shuffled["phase_certificates"][prop]["allowed_phases"].reverse()
        other = analyze_target(shuffled)
        if canonical_bytes(result) != canonical_bytes(other):
            violations.append([name, "permutation_invariance"])
        row = {
            "name": name, "phase_constraints": result["phase_constraints"],
            "status": result["observation_status"],
            "possible_pattern_keys": result["possible_pattern_keys"],
            "possible_phases": result["possible_phases"], "answers": answers,
            "contradiction_cores": result["contradiction_cores"],
        }
        rows.append(row)
        rows_sha.update(canonical_bytes(row) + b"\n")
    return {
        "rows": rows, "row_count": len(rows), "rows_sha256": rows_sha.hexdigest(),
        "violations": violations, "violation_count": len(violations),
        "component_record_certificate_and_phase_order_permutation_invariant": True,
        "stage_order_is_semantic": True,
        "empty_phase_certificate_means_contradiction": True,
        "finite_prefix_alone_is_never_decisive": True,
        "numeric_lower_bound_strength_preserved": False,
    }


def invalid_input_audit():
    valid = sample_query()
    invalid = []

    def add(label, query):
        invalid.append((label, query))

    add("wrong_schema", dict(valid, schema="wrong"))
    add("extra_top_field", dict(valid, extra=0))
    for field in ("schema", "components", "level", "stages", "phase_certificates"):
        query = dict(valid)
        del query[field]
        add("missing_" + field, query)
    for label, query in (
        ("empty_components", dict(valid, components=[])),
        ("boolean_level", dict(valid, level=True)),
        ("negative_level", dict(valid, level="-1")),
        ("object_stages", dict(valid, stages={})),
        ("array_certificates", dict(valid, phase_certificates=[])),
        ("empty_certificates", dict(valid, phase_certificates={})),
    ):
        add(label, query)
    duplicate = json.loads(canonical_bytes(valid))
    duplicate["components"][1]["component"] = "a"
    add("duplicate_component", duplicate)
    for name in PROPERTIES:
        query = json.loads(canonical_bytes(valid))
        del query["phase_certificates"][name]
        add(name + "_missing_property", query)
        for label, row in (
            ("row_array", []), ("row_null", None), ("missing_allowed", {}),
            ("extra_row_field", {"allowed_phases": ["0"], "extra": 0}),
            ("allowed_null", {"allowed_phases": None}),
            ("allowed_string", {"allowed_phases": "0"}),
            ("allowed_object", {"allowed_phases": {}}),
            ("allowed_integer", {"allowed_phases": 1}),
            ("allowed_boolean", {"allowed_phases": True}),
            ("duplicate_phase", {"allowed_phases": ["0", "0"]}),
        ):
            query = json.loads(canonical_bytes(valid))
            query["phase_certificates"][name] = row
            add(name + "_" + label, query)
        for bad in ("zero", "f", "", 0, True, None, [], {}):
            query = json.loads(canonical_bytes(valid))
            query["phase_certificates"][name]["allowed_phases"] = [bad]
            add(name + "_bad_phase_" + repr(bad), query)
    query = json.loads(canonical_bytes(valid))
    query["phase_certificates"]["X"] = certificate()
    add("unknown_certificate_property", query)
    query = json.loads(canonical_bytes(valid))
    query["stages"][0]["common_time"] = "-1"
    add("negative_common_time", query)
    query = json.loads(canonical_bytes(valid))
    query["stages"][0]["records"][0]["prefix_cost"] = "-1"
    add("negative_prefix_cost", query)
    query = json.loads(canonical_bytes(valid))
    query["stages"][0]["records"][0]["prefix_cost"] = 1.0
    add("floating_prefix_cost", query)

    rows = []
    for label, query in invalid:
        try:
            analyze_target(query)
            rejected = False
        except ValueError:
            rejected = True
        rows.append({"kind": "query", "label": label, "rejected": rejected})

    raw = canonical_bytes(valid)
    malformed = [
        ("duplicate_level", raw.replace(b'"level":"1"', b'"level":"1","level":"1"')),
        ("duplicate_allowed", raw.replace(b'"allowed_phases":["F"]',
                                          b'"allowed_phases":["F"],"allowed_phases":["F"]', 1)),
        ("float_order", raw.replace(b'"order":1', b'"order":1.0', 1)),
        ("float_phase", raw.replace(b'"allowed_phases":["F"]', b'"allowed_phases":1.0', 1)),
        ("invalid_utf8", b"\xff"), ("nan", b'{"schema":NaN}'), ("array_json", b"[]"),
    ]
    for label, value in malformed:
        try:
            analyze_input_bytes(value)
            rejected = False
        except ValueError:
            rejected = True
        rows.append({"kind": "raw", "label": label, "rejected": rejected})
    return {
        "rows": rows, "invalid_input_count": len(rows),
        "rejected_count": sum(row["rejected"] for row in rows),
        "violation_count": sum(not row["rejected"] for row in rows),
        "all_invalid_inputs_rejected": all(row["rejected"] for row in rows),
    }


def build_audit():
    """Construct from proved laws and finite targets; never read a saved round-092 target."""
    classification = phase_pattern_classification()
    realizations = phase_realization_certificates()
    census = phase_constraint_census()
    prefixes = finite_prefix_audit()
    external = external_examples()
    invalid = invalid_input_audit()
    violation_count = sum(item["violation_count"] for item in
                          (classification, realizations, census, prefixes, external, invalid))
    return {
        "schema": AUDIT_SCHEMA,
        "branch": "01",
        "round": 92,
        "date": "2026-12-15",
        "claim_ids": CLAIM_IDS,
        "previous_witness": {
            "path": "见证/运输/branch01-certified-recovery-observation.json",
            "sha256": PREVIOUS_WITNESS_SHA256,
        },
        "construction": {
            "round091_claims_used": ["B01-T222", "B01-T223"],
            "main_reuses_round091_strict_parsing_and_round090_prefix_analysis": True,
            "independent_reuses_round091_non_typeb_prefix_analysis": True,
            "main_symbolic_phase_set_membership_and_explicit_laws": True,
            "independent_base3_phase_codes_and_bitmask_constraints": True,
            "reads_saved_round092_target": False,
            "solver_used": False,
            "finite_target_audit_separately_named": True,
            "realization_certificate_audit_separately_named": True,
            "phase_constraint_census_separately_named": True,
            "finite_prefix_audit_separately_named": True,
            "finite_samples_used_as_general_limit_proof": False,
            "phase_certificates_inferred_from_finite_rows": False,
        },
        "definitions": {
            "a": "limsup C_n",
            "r": "limsup C_n^(m+1)/(1+t_n)",
            "tau": "limsup extended C_n/t_n",
            "phase_0": "zero",
            "phase_F": "positive finite",
            "phase_I": "infinite",
            "pointwise_bounds": "R<=C^(m+1) and R<=C^m*T",
            "strongest_phase_answer": "yes/no only when all 17-pattern survivors agree; undetermined has explicit dual realizations",
        },
        "phase_pattern_classification": classification,
        "phase_realization_certificates": realizations,
        "phase_constraint_census": census,
        "finite_prefix_invariance_audit": prefixes,
        "external_examples": external,
        "invalid_input_audit": invalid,
        "boundaries": {
            "finite_prefix_alone_proves_limsup_phase": False,
            "external_phase_certificate_verified_by_finite_rows": False,
            "undetermined_means_no_or_contradiction": False,
            "contradiction_means_ordinary_nonrecovery": False,
            "arbitrary_numeric_limsup_triples_classified": False,
            "phase_certificates_preserve_numeric_lower_bound_strength": False,
            "arbitrary_real_orders_covered": False,
            "infinite_component_families_covered": False,
            "independent_component_times_synchronized": False,
            "round066_formal_objects_created": False,
        },
        "violation_count": violation_count,
        "status": "PASS" if violation_count == 0 else "FAIL",
    }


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
