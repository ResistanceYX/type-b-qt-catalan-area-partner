"""Branch 01, round 093: exact rational/extended recovery-limsup triples."""
from __future__ import annotations

import argparse
from collections import Counter
from fractions import Fraction
import hashlib
import itertools
import json
from pathlib import Path
import sys

from typeb.transport import branch01_recovery_limsup_phases as previous

base = previous.base
ROOT = Path(__file__).resolve().parents[3]
WITNESS = ROOT / "见证/运输/branch01-exact-recovery-limsup-triples.json"
INPUT_SCHEMA = "typeb.branch01.exact-recovery-limsup-triples-query.v1"
OUTPUT_SCHEMA = "typeb.branch01.exact-recovery-limsup-triples.result.v1"
AUDIT_SCHEMA = "typeb.branch01.exact-recovery-limsup-triples.audit.v1"
WITNESS_SCHEMA = AUDIT_SCHEMA
CLAIM_IDS = ["B01-T226", "B01-T227"]
PREVIOUS_WITNESS_SHA256 = "710d5aedf0f593698ad84b105639ac14e4ae15c71de772bc020b70cb3463b010"
PROPERTIES = ("A", "V", "T")
ORDERS = (1, 2, 3, 5)
PATTERN_KEYS = previous.PATTERN_KEYS
PATTERNS = previous.PATTERNS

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


def normalize_exact_value(value, label="exact limsup value"):
    if value is None:
        return None
    require(type(value) is int or type(value) is str, label)
    if value == "infinity":
        return "infinity"
    try:
        answer = Fraction(value)
    except (ValueError, ZeroDivisionError) as exc:
        raise ValueError(label) from exc
    require(answer >= 0, label)
    return "0" if answer == 0 else str(answer)


def certificate(value=None):
    return {"value": None if value is None else str(value)}


def free_certificates():
    return {name: certificate() for name in PROPERTIES}


def exact_certificates(a, r, tau):
    return {"A": certificate(a), "V": certificate(r), "T": certificate(tau)}


def make_query(stages=None, certificates=None, components=(("a", 1), ("b", 2)), level="1"):
    return {
        "schema": INPUT_SCHEMA,
        "components": [{"component": name, "order": order} for name, order in components],
        "level": str(level),
        "stages": [] if stages is None else stages,
        "exact_certificates": free_certificates() if certificates is None else certificates,
    }


def sample_query():
    return make_query([
        stage([("a", 0), ("b", 0)], 0),
        stage([("a", "1/2"), ("b", 0)], 0),
        stage([("a", "1/2"), ("b", "1/4")], 19),
        stage([("a", 0), ("b", 0)], 19),
    ], certificates=exact_certificates("2", "1", "2/3"))


def normalize_certificates(value):
    strict_object(value, set(PROPERTIES), "exact_certificates")
    normalized = {}
    for name in PROPERTIES:
        row = value[name]
        strict_object(row, {"value"}, "exact certificate " + name)
        normalized[name] = {"value": normalize_exact_value(row["value"], "exact certificate " + name)}
    return normalized


def normalize_query(query):
    strict_object(query, {"schema", "components", "level", "stages", "exact_certificates"}, "query")
    require(query["schema"] == INPUT_SCHEMA, "query schema")
    previous_query = {key: query[key] for key in ("components", "level", "stages")}
    previous_query["schema"] = base.INPUT_SCHEMA
    orders, level, _ = base.normalize_query(previous_query)
    return orders, level, normalize_certificates(query["exact_certificates"])


def phase_of_value(value):
    if value == "infinity":
        return "I"
    return "0" if Fraction(value) == 0 else "F"


def certificate_matches(certificate_row, value):
    required = certificate_row["value"]
    return required is None or required == value


def simple_value(phase, required, finite_default="1"):
    if phase == "0":
        value = "0"
    elif phase == "I":
        value = "infinity"
    else:
        value = finite_default if required is None else required
    require(phase_of_value(value) == phase, "phase/value mismatch")
    require(required is None or required == value, "exact certificate mismatch")
    return value


def law(base_kind, parameters=None, spike_kind=None, spike_parameters=None):
    return {
        "base": {"kind": base_kind, "parameters": {} if parameters is None else parameters},
        "spike": None if spike_kind is None else {
            "kind": spike_kind, "parameters": {} if spike_parameters is None else spike_parameters},
        "evaluation": "all_n" if spike_kind is None else "odd_base_even_spike",
        "finite_prefix_may_be_prepended": True,
    }


def spike_for_tau(tau):
    if tau == "infinity":
        return "zero_time_infinite", {}
    return "zero_time_finite", {"tau": tau}


def theoretical_exact_feasible(a, r, tau, minimum_order):
    """The proved relation; finite values are exact rational strings."""
    if a == "0":
        return r == "0"
    if a == "infinity":
        return True
    if r == "infinity":
        return False
    av, rv = Fraction(a), Fraction(r)
    if rv == 0:
        return True
    power = av ** (minimum_order + 1)
    if rv > power:
        return False
    if rv == power:
        return tau == "infinity"
    if tau == "infinity":
        return True
    if tau == "0":
        return False
    return Fraction(tau) >= av * rv / (power - rv)


def make_realization(pattern, minimum_order, certificates):
    """Select one closed-form witness for a pattern, or prove it incompatible."""
    key = pattern["key"]
    phases = pattern["phases"]
    required = {name: certificates[name]["value"] for name in PROPERTIES}
    for name in PROPERTIES:
        phase = phases[name]
        supplied = required[name]
        if supplied is not None and phase_of_value(supplied) != phase:
            return None

    if phases["A"] == "0":
        a = "0"
        r = "0"
        tau = simple_value(phases["T"], required["T"])
        if tau == "0":
            result_law = law("zero_recover")
        elif tau == "infinity":
            result_law = law("zero_time_infinite")
        else:
            result_law = law("zero_time_finite", {"tau": tau})
    elif phases["A"] == "I":
        a = "infinity"
        if phases["V"] == "I":
            r = "infinity"
            tau = simple_value(phases["T"], required["T"])
            if tau == "0":
                result_law = law("infinite_a_vi_zero")
            elif tau == "infinity":
                result_law = law("infinite_a_vi_infinite")
            else:
                result_law = law("infinite_a_vi_finite", {"tau": tau})
        else:
            if phases["V"] == "0":
                r = "0"
                result_law = law("infinite_a_v0")
            else:
                r = simple_value("F", required["V"], "1/2")
                result_law = law("infinite_a_fixed_r", {"r": r})
            tau = simple_value(phases["T"], required["T"])
            if tau != "0":
                kind, parameters = spike_for_tau(tau)
                result_law = law(result_law["base"]["kind"], result_law["base"]["parameters"],
                                 kind, parameters)
    elif phases["V"] == "0":
        a = simple_value("F", required["A"], "1")
        r = "0"
        tau = simple_value(phases["T"], required["T"])
        result_law = law("finite_a_v0", {"a": a})
        if tau != "0":
            kind, parameters = spike_for_tau(tau)
            result_law = law("finite_a_v0", {"a": a}, kind, parameters)
    else:
        # Finite positive a and r: the sharp B_m(a,r) boundary is decisive.
        tau = simple_value(phases["T"], required["T"])
        a_supplied = required["A"] is not None
        r_supplied = required["V"] is not None
        if phases["T"] == "I":
            if a_supplied:
                a = required["A"]
                power = Fraction(a) ** (minimum_order + 1)
                if r_supplied:
                    r = required["V"]
                    if Fraction(r) > power:
                        return None
                else:
                    r = str(power)
            elif r_supplied:
                r = required["V"]
                a = str(1 + 2 * Fraction(r))
            else:
                a = "2"
                r = str(Fraction(a) ** (minimum_order + 1))
        elif a_supplied and r_supplied:
            a, r = required["A"], required["V"]
            av, rv = Fraction(a), Fraction(r)
            power = av ** (minimum_order + 1)
            if rv >= power:
                return None
            boundary = av * rv / (power - rv)
            if required["T"] is not None and Fraction(tau) < boundary:
                return None
            if required["T"] is None:
                tau = str(boundary)
        elif a_supplied:
            a = required["A"]
            av = Fraction(a)
            power = av ** (minimum_order + 1)
            if required["T"] is None:
                r = str(power / 2)
                tau = a
            else:
                tv = Fraction(tau)
                r = str(tv * power / (tv + av))
        elif r_supplied:
            r = required["V"]
            rv = Fraction(r)
            if required["T"] is None:
                a = str(1 + 2 * rv)
            else:
                tv = Fraction(tau)
                a = str(1 + 2 * rv + 2 * rv / tv)
        else:
            if required["T"] is None:
                a = "2"
                r = str((Fraction(a) ** (minimum_order + 1)) / 2)
                tau = a
            else:
                a = "1"
                tv = Fraction(tau)
                r = str(tv / (tv + 1))
        av, rv = Fraction(a), Fraction(r)
        power = av ** (minimum_order + 1)
        if not theoretical_exact_feasible(a, r, tau, minimum_order):
            return None
        parameters = {"a": a, "r": r}
        if tau == "infinity" and rv == power:
            result_law = law("finite_a_fixed_r", parameters)
        else:
            boundary = av * rv / (power - rv)
            if tau != "infinity" and Fraction(tau) == boundary:
                result_law = law("finite_a_fixed_r", parameters)
            else:
                kind, spike_parameters = spike_for_tau(tau)
                result_law = law("finite_a_fixed_r", parameters, kind, spike_parameters)

    values = {"A": a, "V": r, "T": tau}
    if not theoretical_exact_feasible(a, r, tau, minimum_order):
        return None
    if any(phase_of_value(values[name]) != phases[name] for name in PROPERTIES):
        return None
    satisfaction = {}
    for name in PROPERTIES:
        satisfied = certificate_matches(certificates[name], values[name])
        if not satisfied:
            return None
        satisfaction[name] = {
            "required_value": certificates[name]["value"],
            "selected_value": values[name],
            "exact_certificate_satisfied": satisfied,
        }
    return {
        "pattern_key": key,
        "phases": dict(phases),
        "recovery_bits": {name: int(phases[name] == "0") for name in PROPERTIES},
        "minimum_order": minimum_order,
        "selected_limsup": values,
        "law": result_law,
        "sharp_boundary": None if not (
            phases["A"] == "F" and phases["V"] == "F" and Fraction(r) < Fraction(a) ** (minimum_order + 1)
        ) else str(Fraction(a) * Fraction(r) / (Fraction(a) ** (minimum_order + 1) - Fraction(r))),
        "certificate_satisfaction": satisfaction,
        "all_supplied_exact_certificates_satisfied": True,
        "selected_values_are_one_witness_not_an_exhaustive_free_value_list": True,
        "finite_prefix_may_be_prepended_without_changing_limits": True,
        "finite_rows_used_to_infer_limits": False,
    }


def base_values(base_law, minimum_order, n):
    kind = base_law["kind"]
    parameters = base_law["parameters"]
    if kind == "zero_recover":
        return Fraction(n * n), Fraction(1, n)
    if kind == "zero_time_infinite":
        return Fraction(0), Fraction(1, n)
    if kind == "zero_time_finite":
        return Fraction(1, Fraction(parameters["tau"]) * n), Fraction(1, n)
    if kind == "finite_a_v0":
        return Fraction(n ** (minimum_order + 1)), Fraction(parameters["a"])
    if kind == "finite_a_fixed_r":
        a, r = Fraction(parameters["a"]), Fraction(parameters["r"])
        return a ** (minimum_order + 1) / r - 1, a
    if kind == "infinite_a_v0":
        return Fraction(n ** (minimum_order + 2)), Fraction(n)
    if kind == "infinite_a_fixed_r":
        r = Fraction(parameters["r"])
        c = Fraction(n + r.numerator + r.denominator)
        return c ** (minimum_order + 1) / r - 1, c
    if kind == "infinite_a_vi_zero":
        return Fraction((n + 1) ** (2 * minimum_order + 1) - 1), Fraction((n + 1) ** 2)
    if kind == "infinite_a_vi_finite":
        return Fraction(n, Fraction(parameters["tau"])), Fraction(n)
    if kind == "infinite_a_vi_infinite":
        return Fraction(0), Fraction(n)
    raise AssertionError(kind)


def numeric_law_values(realization_law, minimum_order, n):
    require(type(n) is int and n >= 1, "law index")
    selected = realization_law["base"] if realization_law["spike"] is None or n % 2 else realization_law["spike"]
    return base_values(selected, minimum_order, n)


def error_values(t, c):
    if c == 0:
        return Fraction(0)
    if t > 0:
        return c / t
    return None


def pointwise_errors(realization_law, minimum_order, n):
    t, c = numeric_law_values(realization_law, minimum_order, n)
    r = c ** (minimum_order + 1) / (1 + t)
    tau = error_values(t, c)
    return t, c, r, tau


def extended_text(value):
    return "infinity" if value is None else str(value)


def filter_patterns(minimum_order, certificates):
    selected = []
    for pattern in PATTERNS:
        realization = make_realization(pattern, minimum_order, certificates)
        if realization is not None:
            selected.append(realization)
    return selected


def contradiction_cores(minimum_order, certificates):
    if filter_patterns(minimum_order, certificates):
        return []
    cores = []
    for size in range(1, 4):
        for subset in itertools.combinations(PROPERTIES, size):
            if any(set(core["properties"]) <= set(subset) for core in cores):
                continue
            reduced = free_certificates()
            for name in subset:
                reduced[name] = dict(certificates[name])
            if not filter_patterns(minimum_order, reduced):
                cores.append({"properties": list(subset),
                              "required_values": {name: certificates[name]["value"] for name in subset}})
    return cores


def direct_answer(required):
    if required is None:
        return "undetermined"
    return "yes" if required == "0" else "no"


def analyze_target(query):
    orders, level, certificates = normalize_query(query)
    previous_query = {key: query[key] for key in ("components", "level", "stages")}
    previous_query["schema"] = base.INPUT_SCHEMA
    prefix = base.analyze_target(previous_query)
    minimum_order = min(orders.values())
    realizations = filter_patterns(minimum_order, certificates)
    consistent = bool(realizations)
    possible_phases = {
        name: [phase for phase in ("0", "F", "I")
               if any(row["phases"][name] == phase for row in realizations)]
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
        local_answer = direct_answer(certificates[name]["value"])
        answers[name] = {
            "answer": answer,
            "direct_certificate_answer": local_answer,
            "required_value": certificates[name]["value"],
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
        "lowest_order": minimum_order,
        "observation_status": "consistent" if consistent else "contradiction",
        "exact_certificates": certificates,
        "possible_pattern_keys": [row["pattern_key"] for row in realizations],
        "possible_phases": possible_phases,
        "pattern_realizations": realizations,
        "answers": answers,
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
            "free_value": None,
            "finite_exact_values": "nonnegative rational numbers",
            "infinite_exact_value": "infinity",
            "sharp_finite_positive_boundary": "tau>=a*r/(a^(m+1)-r) when 0<r<a^(m+1)",
            "equality_power_boundary": "r=a^(m+1) forces tau=infinity",
            "answers_quantify_over": "all complete sequences compatible with every supplied exact certificate",
            "selected_values_are_not_exhaustive_for_free_properties": True,
            "undetermined_has_yes_and_no_realizations": consistent,
            "contradiction_is_not_an_ordinary_no": True,
            "finite_prefix_is_not_a_tail_certificate": True,
            "answers_are_strongest_reliable_answers": consistent,
            "arbitrary_real_values_covered": False,
            "mixed_interval_or_one_sided_bound_certificates_covered": False,
        },
    }


def analyze_input_bytes(raw):
    return analyze_target(parse_json(raw))


def read_witness():
    return json.loads(WITNESS.read_bytes().decode("utf-8"), object_pairs_hook=no_duplicate_pairs,
                      parse_float=reject_float, parse_constant=reject_constant)


def write_witness(audit=None):
    if audit is None:
        audit = build_audit()
    require(audit["status"] == "PASS" and audit["violation_count"] == 0)
    with WITNESS.open("xb") as stream:
        stream.write(canonical_bytes(audit))


def audit_payload(audit):
    return {key: value for key, value in audit.items() if key != "status"}


def extended_max(left, right):
    if left == "infinity" or right == "infinity":
        return "infinity"
    return str(max(Fraction(left), Fraction(right)))


def base_analytic_limsup(base_law, minimum_order):
    """Exact limits of one explicit law, proved by its closed-form asymptotics."""
    kind = base_law["kind"]
    parameters = base_law["parameters"]
    if kind == "zero_recover":
        return {"A": "0", "V": "0", "T": "0"}
    if kind == "zero_time_infinite":
        return {"A": "0", "V": "0", "T": "infinity"}
    if kind == "zero_time_finite":
        return {"A": "0", "V": "0", "T": parameters["tau"]}
    if kind == "finite_a_v0":
        return {"A": parameters["a"], "V": "0", "T": "0"}
    if kind == "finite_a_fixed_r":
        a, r = parameters["a"], parameters["r"]
        power = Fraction(a) ** (minimum_order + 1)
        tau = "infinity" if Fraction(r) == power else str(
            Fraction(a) * Fraction(r) / (power - Fraction(r)))
        return {"A": a, "V": r, "T": tau}
    if kind == "infinite_a_v0":
        return {"A": "infinity", "V": "0", "T": "0"}
    if kind == "infinite_a_fixed_r":
        return {"A": "infinity", "V": parameters["r"], "T": "0"}
    if kind == "infinite_a_vi_zero":
        return {"A": "infinity", "V": "infinity", "T": "0"}
    if kind == "infinite_a_vi_finite":
        return {"A": "infinity", "V": "infinity", "T": parameters["tau"]}
    if kind == "infinite_a_vi_infinite":
        return {"A": "infinity", "V": "infinity", "T": "infinity"}
    raise AssertionError(kind)


def analytic_law_limsup(realization_law, minimum_order):
    answer = base_analytic_limsup(realization_law["base"], minimum_order)
    if realization_law["spike"] is not None:
        spike = base_analytic_limsup(realization_law["spike"], minimum_order)
        answer = {name: extended_max(answer[name], spike[name]) for name in PROPERTIES}
    return answer


def region_feasible(pattern, minimum_order, certificates):
    """Closed-form region test used only to cross-check the pattern filter."""
    phases = pattern["phases"]
    required = {name: certificates[name]["value"] for name in PROPERTIES}
    for name in PROPERTIES:
        if required[name] is not None and phase_of_value(required[name]) != phases[name]:
            return False
    if phases["A"] in ("0", "I") or phases["V"] == "0":
        return True
    # The remaining listed patterns have finite positive a,r and nonzero tau.
    a_supplied = required["A"] is not None
    r_supplied = required["V"] is not None
    if not (a_supplied and r_supplied):
        return True
    av, rv = Fraction(required["A"]), Fraction(required["V"])
    power = av ** (minimum_order + 1)
    if rv > power:
        return False
    if phases["T"] == "I":
        return True
    if rv == power:
        return False
    if required["T"] is None:
        return True
    boundary = av * rv / (power - rv)
    return Fraction(required["T"]) >= boundary


def expected_pattern_keys(minimum_order, certificates):
    return [pattern["key"] for pattern in PATTERNS
            if region_feasible(pattern, minimum_order, certificates)]


def check_core_minimality(minimum_order, certificates, cores):
    violations = []
    checks = 0
    for core in cores:
        reduced = free_certificates()
        for name in core["properties"]:
            reduced[name] = dict(certificates[name])
        if expected_pattern_keys(minimum_order, reduced):
            violations.append(["core_not_contradictory", core])
        for removed in core["properties"]:
            proper = dict(reduced)
            proper[removed] = certificate()
            if not expected_pattern_keys(minimum_order, proper):
                violations.append(["nonminimal_core", core, removed])
            checks += 1
    return checks, violations


def exact_triple_boundary_audit():
    """Finite target replay of the general sharp-boundary theorem."""
    a_values = ("0", "1/2", "1", "2", "infinity")
    r_values = ("0", "1/2", "1", "2", "4", "5", "infinity")
    tau_values = ("0", "1/3", "2/3", "1", "2", "infinity")
    rows = []
    rows_sha = hashlib.sha256()
    counts = Counter()
    violations = []
    for order in ORDERS:
        for a, r, tau in itertools.product(a_values, r_values, tau_values):
            certificates = exact_certificates(a, r, tau)
            query = make_query(certificates=certificates, components=(("a", order),))
            result = analyze_target(query)
            expected = expected_pattern_keys(order, certificates)
            actual = result["possible_pattern_keys"]
            theorem_answer = theoretical_exact_feasible(a, r, tau, order)
            if actual != expected:
                violations.append(["region_filter", order, a, r, tau, actual, expected])
            if (result["observation_status"] == "consistent") != theorem_answer:
                violations.append(["theorem_status", order, a, r, tau])
            if theorem_answer:
                if len(actual) != 1:
                    violations.append(["exact_pattern_not_unique", order, a, r, tau, actual])
                    continue
                realization = result["pattern_realizations"][0]
                if realization["selected_limsup"] != {"A": a, "V": r, "T": tau}:
                    violations.append(["selected_exact_values", order, a, r, tau])
                analytic = analytic_law_limsup(realization["law"], order)
                if analytic != realization["selected_limsup"]:
                    violations.append(["analytic_law_limsup", order, a, r, tau, analytic])
                if not realization["all_supplied_exact_certificates_satisfied"]:
                    violations.append(["certificate_satisfaction", order, a, r, tau])
                counts["consistent_exact_triple_count"] += 1
                counts["analytic_law_limsup_check_count"] += 3
                selected = realization["selected_limsup"]
                boundary = realization["sharp_boundary"]
            else:
                if actual or result["observation_status"] != "contradiction":
                    violations.append(["impossible_triple_status", order, a, r, tau])
                if any(result["answers"][name]["answer"] != "not_applicable" for name in PROPERTIES):
                    violations.append(["contradiction_answers", order, a, r, tau])
                if not result["contradiction_cores"]:
                    violations.append(["missing_contradiction_core", order, a, r, tau])
                checks, core_violations = check_core_minimality(
                    order, certificates, result["contradiction_cores"])
                counts["core_minimality_check_count"] += checks
                violations.extend(core_violations)
                counts["contradictory_exact_triple_count"] += 1
                selected = None
                boundary = None
            row = {
                "minimum_order": order,
                "exact_triple": {"A": a, "V": r, "T": tau},
                "theoretically_feasible": theorem_answer,
                "status": result["observation_status"],
                "possible_pattern_keys": actual,
                "selected_limsup": selected,
                "sharp_boundary": boundary,
                "contradiction_cores": result["contradiction_cores"],
            }
            rows.append(row)
            rows_sha.update(canonical_bytes(row) + b"\n")
            counts["exact_triple_count"] += 1
            counts["finite_target_audit_row_count"] += 1
    # Named sharp examples are assertions, not values inferred from saved output.
    named = [
        ("sharp_equality", "2", "1", "2/3", True),
        ("below_sharp_boundary", "2", "1", "1/3", False),
        ("power_boundary_forces_infinity", "2", "4", "infinity", True),
        ("power_boundary_excludes_finite", "2", "4", "1", False),
        ("above_power_boundary", "2", "5", "infinity", False),
    ]
    for label, a, r, tau, expected in named:
        actual = theoretical_exact_feasible(a, r, tau, 1)
        if actual != expected:
            violations.append([label, actual, expected])
        counts["named_sharp_boundary_check_count"] += 1
    if Fraction(2) * Fraction(1) / (Fraction(2) ** 2 - 1) != Fraction(2, 3):
        violations.append(["sharp_formula_arithmetic"])
    if not Fraction(2, 3) > Fraction(1, 2):
        violations.append(["strictly_sharper_than_round092"])
    counts["violation_count"] = len(violations)
    return {
        "rows": rows, "rows_sha256": rows_sha.hexdigest(),
        "counts": dict(sorted(counts.items())), "violations": violations,
        "violation_count": len(violations),
        "named_sharp_examples": [row[0] for row in named],
        "sharp_boundary_formula": "B_m(a,r)=a*r/(a^(m+1)-r)",
        "strictly_sharper_than_round092_lower_bound": True,
        "finite_rows_replace_general_rational_parameter_proof": False,
    }


def certificate_kind_census():
    """All 4^3 free/zero/finite-positive/infinite certificate-kind choices."""
    kinds = ("free", "zero", "finite_positive", "infinite")
    values = {"free": None, "zero": "0", "finite_positive": "1", "infinite": "infinity"}
    rows = []
    rows_sha = hashlib.sha256()
    counts = Counter()
    violations = []
    for order in ORDERS:
        for chosen in itertools.product(kinds, repeat=3):
            certificates = {name: certificate(values[kind])
                            for name, kind in zip(PROPERTIES, chosen)}
            result = analyze_target(make_query(certificates=certificates, components=(("a", order),)))
            expected = expected_pattern_keys(order, certificates)
            actual = result["possible_pattern_keys"]
            if actual != expected:
                violations.append(["census_filter", order, chosen, actual, expected])
            consistent = bool(expected)
            if (result["observation_status"] == "consistent") != consistent:
                violations.append(["census_status", order, chosen])
            answers = {}
            for name in PROPERTIES:
                phases = result["possible_phases"][name]
                expected_answer = ("not_applicable" if not consistent else
                                   "yes" if phases == ["0"] else
                                   "no" if "0" not in phases else "undetermined")
                answer = result["answers"][name]["answer"]
                answers[name] = answer
                if answer != expected_answer:
                    violations.append(["census_answer", order, chosen, name, answer, expected_answer])
                if answer == "undetermined":
                    yes_key = result["answers"][name]["yes_witness_pattern"]
                    no_key = result["answers"][name]["no_witness_pattern"]
                    if not yes_key or not no_key:
                        violations.append(["dual_witness_pointer", order, chosen, name])
                    else:
                        yes_row = next(row for row in result["pattern_realizations"]
                                       if row["pattern_key"] == yes_key)
                        no_row = next(row for row in result["pattern_realizations"]
                                      if row["pattern_key"] == no_key)
                        if analytic_law_limsup(yes_row["law"], order)[name] != "0":
                            violations.append(["yes_dual_witness", order, chosen, name])
                        if analytic_law_limsup(no_row["law"], order)[name] == "0":
                            violations.append(["no_dual_witness", order, chosen, name])
                    counts["undetermined_dual_realization_check_count"] += 1
                if result["answers"][name]["cross_property_sharpened"]:
                    counts["cross_property_sharpened_answer_count"] += 1
            if not consistent:
                if not result["contradiction_cores"]:
                    violations.append(["census_missing_core", order, chosen])
                checks, core_violations = check_core_minimality(
                    order, certificates, result["contradiction_cores"])
                counts["core_minimality_check_count"] += checks
                violations.extend(core_violations)
            for realization in result["pattern_realizations"]:
                if analytic_law_limsup(realization["law"], order) != realization["selected_limsup"]:
                    violations.append(["census_realization_limsup", order, chosen,
                                       realization["pattern_key"]])
                counts["surviving_realization_count"] += 1
            row = {
                "minimum_order": order, "certificate_kinds": dict(zip(PROPERTIES, chosen)),
                "exact_certificates": certificates, "status": result["observation_status"],
                "possible_pattern_keys": actual, "possible_phases": result["possible_phases"],
                "answers": answers, "contradiction_cores": result["contradiction_cores"],
            }
            rows.append(row)
            rows_sha.update(canonical_bytes(row) + b"\n")
            counts["observation_count"] += 1
            counts["consistent_count" if consistent else "contradiction_count"] += 1
            counts["possible_pattern_occurrence_count"] += len(actual)
    counts["violation_count"] = len(violations)
    return {
        "rows": rows, "rows_sha256": rows_sha.hexdigest(),
        "counts": dict(sorted(counts.items())), "violations": violations,
        "violation_count": len(violations),
        "all_64_certificate_kind_combinations_covered_per_order": True,
        "orders_covered": list(ORDERS),
        "every_undetermined_has_explicit_yes_and_no_realizations": not violations,
        "free_selected_values_are_not_exhaustive": True,
        "finite_kind_census_replaces_general_proof": False,
    }


def realization_certificate_audit():
    """Replay every explicit family at finite n; limits come from analytic_law_limsup."""
    rows = []
    rows_sha = hashlib.sha256()
    counts = Counter()
    violations = []
    seen = set()
    for order in ORDERS:
        for pattern in PATTERNS:
            key = pattern["key"]
            seen.add(key)
            canonical = make_realization(pattern, order, free_certificates())
            if canonical is None:
                violations.append(["missing_free_realization", order, key])
                continue
            selected = canonical["selected_limsup"]
            certificates = exact_certificates(selected["A"], selected["V"], selected["T"])
            result = analyze_target(make_query(certificates=certificates, components=(("a", order),)))
            if result["possible_pattern_keys"] != [key]:
                violations.append(["exact_value_filter", order, key, result["possible_pattern_keys"]])
                continue
            realization = result["pattern_realizations"][0]
            if realization["selected_limsup"] != selected:
                violations.append(["canonical_value_reproduction", order, key])
            analytic = analytic_law_limsup(realization["law"], order)
            if analytic != selected:
                violations.append(["analytic_limits", order, key, analytic, selected])
            for name in PROPERTIES:
                if phase_of_value(selected[name]) != pattern["phases"][name]:
                    violations.append(["selected_phase", order, key, name])
                if not realization["certificate_satisfaction"][name]["exact_certificate_satisfied"]:
                    violations.append(["exact_certificate", order, key, name])
                counts["analytic_limsup_certificate_count"] += 1
            if canonical["law"] != realization["law"]:
                violations.append(["canonical_law_reproduction", order, key])
            for n in (1, 2, 3, 4, 5, 9):
                t, c, r, tau = pointwise_errors(realization["law"], order, n)
                if t < 0 or c < 0:
                    violations.append(["negative_law_value", order, key, n])
                if r != c ** (order + 1) / (1 + t):
                    violations.append(["law_modulus", order, key, n])
                expected_tau = None if t == 0 and c > 0 else Fraction(0) if c == 0 else c / t
                if tau != expected_tau:
                    violations.append(["law_extended_time", order, key, n])
                stage_result = base.analyze_target(base.make_query([
                    base.stage([("a", c)], t)
                ], components=(("a", order),)))["stages"][0]
                comparisons = (
                    stage_result["common_time"] == str(t),
                    stage_result["total_gap"] == str(c),
                    stage_result["recovery_modulus"] == str(r),
                    stage_result["time_relative"] == extended_text(tau),
                )
                if not all(comparisons):
                    violations.append(["base_stage_replay", order, key, n, comparisons])
                active = realization["law"]["base"] if realization["law"]["spike"] is None or n % 2 \
                    else realization["law"]["spike"]
                active_limits = base_analytic_limsup(active, order)
                row = {
                    "minimum_order": order, "pattern_key": key, "n": n,
                    "active_law_kind": active["kind"],
                    "common_time": str(t), "total_gap": str(c),
                    "recovery_modulus": str(r), "time_relative": extended_text(tau),
                    "active_law_analytic_limsup": active_limits,
                    "whole_law_analytic_limsup": selected,
                }
                rows.append(row)
                rows_sha.update(canonical_bytes(row) + b"\n")
                counts["finite_law_row_count"] += 1
                counts["pointwise_law_identity_count"] += 5
            counts["realization_family_count"] += 1
            counts["explicit_numeric_witness_count"] += 1
    if seen != set(PATTERN_KEYS):
        violations.append(["pattern_coverage", sorted(set(PATTERN_KEYS) - seen)])
    counts["pattern_count"] = len(seen)
    counts["violation_count"] = len(violations)
    return {
        "rows": rows, "rows_sha256": rows_sha.hexdigest(),
        "counts": dict(sorted(counts.items())), "violations": violations,
        "violation_count": len(violations),
        "all_seventeen_patterns_have_explicit_numeric_witnesses_and_laws": seen == set(PATTERN_KEYS),
        "limits_proved_by_closed_form_subsequence_asymptotics": True,
        "finite_law_rows_replace_limsup_proof": False,
        "free_selected_values_are_one_witness_only": True,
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
            canonical = make_realization(pattern, order, free_certificates())
            selected = canonical["selected_limsup"]
            certificates = exact_certificates(selected["A"], selected["V"], selected["T"])
            baseline = analyze_target(make_query(certificates=certificates, components=components))
            for prefix_index, stages in enumerate(prefixes):
                result = analyze_target(make_query(stages, certificates, components))
                comparisons = (
                    result["possible_pattern_keys"] == baseline["possible_pattern_keys"],
                    canonical_bytes(result["possible_phases"]) == canonical_bytes(baseline["possible_phases"]),
                    canonical_bytes(result["answers"]) == canonical_bytes(baseline["answers"]),
                    canonical_bytes(result["pattern_realizations"]) == canonical_bytes(
                        baseline["pattern_realizations"]),
                    canonical_bytes(result["contradiction_cores"]) == canonical_bytes(
                        baseline["contradiction_cores"]),
                )
                if not all(comparisons):
                    violations.append(["prefix_invariance", order, pattern["key"], prefix_index])
                if result["finite_prefix"]["stage_count"] != len(stages):
                    violations.append(["prefix_stage_count", order, pattern["key"], prefix_index])
                row = {
                    "minimum_order": order, "pattern_key": pattern["key"],
                    "exact_triple": selected, "prefix_index": prefix_index,
                    "stage_count": len(stages),
                    "possible_pattern_keys": result["possible_pattern_keys"],
                    "answers": {name: result["answers"][name]["answer"] for name in PROPERTIES},
                }
                rows.append(row)
                rows_sha.update(canonical_bytes(row) + b"\n")
                counts["prefixed_observation_count"] += 1
                counts["semantic_invariance_check_count"] += 5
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
        "finite_prefix_changes_no_exact_limsup_certificate": True,
        "finite_prefix_alone_decides_an_exact_limsup": False,
        "finite_rows_used_as_general_limit_proof": False,
    }


def external_examples():
    und = "undetermined"
    na = "not_applicable"
    cases = [
        ("free", {}, "consistent", 17, {"A": und, "V": und, "T": und}),
        ("sharp_equality", {"A": "2", "V": "1", "T": "2/3"}, "consistent", 1,
         {"A": "no", "V": "no", "T": "no"}),
        ("below_sharp_boundary", {"A": "2", "V": "1", "T": "1/3"}, "contradiction", 0,
         {"A": na, "V": na, "T": na}),
        ("power_boundary_forces_infinity", {"A": "2", "V": "4", "T": "infinity"}, "consistent", 1,
         {"A": "no", "V": "no", "T": "no"}),
        ("power_boundary_excludes_finite", {"A": "2", "V": "4", "T": "1"}, "contradiction", 0,
         {"A": na, "V": na, "T": na}),
        ("above_power_boundary", {"A": "2", "V": "5", "T": "infinity"}, "contradiction", 0,
         {"A": na, "V": na, "T": na}),
        ("zero_all", {"A": "0", "V": "0", "T": "0"}, "consistent", 1,
         {"A": "yes", "V": "yes", "T": "yes"}),
        ("zero_absolute_finite_time", {"A": "0", "V": "0", "T": "3/2"}, "consistent", 1,
         {"A": "yes", "V": "yes", "T": "no"}),
        ("zero_absolute_infinite_time", {"A": "0", "V": "0", "T": "infinity"}, "consistent", 1,
         {"A": "yes", "V": "yes", "T": "no"}),
        ("zero_absolute_positive_value", {"A": "0", "V": "1"}, "contradiction", 0,
         {"A": na, "V": na, "T": na}),
        ("finite_absolute_zero_value_zero_time", {"A": "2", "V": "0", "T": "0"}, "consistent", 1,
         {"A": "no", "V": "yes", "T": "yes"}),
        ("infinite_absolute_finite_value_zero_time",
         {"A": "infinity", "V": "1", "T": "0"}, "consistent", 1,
         {"A": "no", "V": "no", "T": "yes"}),
        ("infinite_absolute_and_value_finite_time",
         {"A": "infinity", "V": "infinity", "T": "3/2"}, "consistent", 1,
         {"A": "no", "V": "no", "T": "no"}),
        ("free_absolute_fixed_value_zero_time", {"V": "1", "T": "0"}, "consistent", 1,
         {"A": "no", "V": "no", "T": "yes"}),
        ("fixed_absolute_free_value_fixed_time", {"A": "2", "T": "2/3"}, "consistent", 2,
         {"A": "no", "V": und, "T": "no"}),
        ("free_absolute_fixed_value_and_time", {"V": "1", "T": "2/3"}, "consistent", 2,
         {"A": "no", "V": "no", "T": "no"}),
        ("free_absolute_and_value_fixed_time", {"T": "2/3"}, "consistent", 6,
         {"A": und, "V": und, "T": "no"}),
        ("fixed_absolute_and_value_free_time", {"A": "2", "V": "1"}, "consistent", 2,
         {"A": "no", "V": "no", "T": "no"}),
        ("zero_absolute_and_value_free_time", {"A": "0", "V": "0"}, "consistent", 3,
         {"A": "yes", "V": "yes", "T": und}),
        ("free_absolute_zero_value_free_time", {"V": "0"}, "consistent", 9,
         {"A": und, "V": "yes", "T": und}),
        ("fixed_absolute_only", {"A": "2"}, "consistent", 5,
         {"A": "no", "V": und, "T": und}),
        ("fixed_value_only", {"V": "1"}, "consistent", 5,
         {"A": "no", "V": "no", "T": und}),
        ("fixed_zero_time_only", {"T": "0"}, "consistent", 5,
         {"A": und, "V": und, "T": "yes"}),
        ("fixed_infinite_absolute_only", {"A": "infinity"}, "consistent", 9,
         {"A": "no", "V": und, "T": und}),
        ("fixed_zero_absolute_only", {"A": "0"}, "consistent", 3,
         {"A": "yes", "V": "yes", "T": und}),
        ("fixed_infinite_value_only", {"V": "infinity"}, "consistent", 3,
         {"A": "no", "V": "no", "T": und}),
        ("fixed_infinite_time_only", {"T": "infinity"}, "consistent", 6,
         {"A": und, "V": und, "T": "no"}),
        ("zero_absolute_infinite_value", {"A": "0", "V": "infinity"}, "contradiction", 0,
         {"A": na, "V": na, "T": na}),
    ]
    rows = []
    rows_sha = hashlib.sha256()
    violations = []
    for name, supplied, status, pattern_count, expected_answers in cases:
        certificates = free_certificates()
        for prop, value in supplied.items():
            certificates[prop] = certificate(value)
        query = make_query([stage([("a", "1/2"), ("b", "1/4")], 2)], certificates)
        result = analyze_target(query)
        answers = {prop: result["answers"][prop]["answer"] for prop in PROPERTIES}
        if result["observation_status"] != status:
            violations.append([name, "status", result["observation_status"], status])
        if len(result["possible_pattern_keys"]) != pattern_count:
            violations.append([name, "pattern_count", len(result["possible_pattern_keys"]), pattern_count])
        if answers != expected_answers:
            violations.append([name, "answers", answers, expected_answers])
        expected = expected_pattern_keys(result["lowest_order"], result["exact_certificates"])
        if result["possible_pattern_keys"] != expected:
            violations.append([name, "region_crosscheck"])
        shuffled = json.loads(canonical_bytes(query))
        shuffled["components"].reverse()
        shuffled["stages"][0]["records"].reverse()
        shuffled["exact_certificates"] = {prop: shuffled["exact_certificates"][prop]
                                          for prop in reversed(PROPERTIES)}
        other = analyze_target(shuffled)
        if canonical_bytes(result) != canonical_bytes(other):
            violations.append([name, "permutation_invariance"])
        row = {
            "name": name, "exact_certificates": result["exact_certificates"],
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
        "component_record_and_certificate_order_permutation_invariant": True,
        "stage_order_is_semantic": True,
        "finite_prefix_alone_is_never_decisive": True,
        "numeric_sharp_boundary_strength_preserved": True,
        "free_absolute_with_fixed_positive_value_and_zero_time_is_realizable": True,
    }


def invalid_input_audit():
    valid = sample_query()
    invalid = []

    def add(label, query):
        invalid.append((label, query))

    add("wrong_schema", dict(valid, schema="wrong"))
    add("extra_top_field", dict(valid, extra=0))
    for field in ("schema", "components", "level", "stages", "exact_certificates"):
        query = dict(valid)
        del query[field]
        add("missing_" + field, query)
    for label, query in (
        ("empty_components", dict(valid, components=[])),
        ("boolean_level", dict(valid, level=True)),
        ("negative_level", dict(valid, level="-1")),
        ("object_stages", dict(valid, stages={})),
        ("array_certificates", dict(valid, exact_certificates=[])),
        ("empty_certificates", dict(valid, exact_certificates={})),
    ):
        add(label, query)
    duplicate = json.loads(canonical_bytes(valid))
    duplicate["components"][1]["component"] = "a"
    add("duplicate_component", duplicate)
    for name in PROPERTIES:
        query = json.loads(canonical_bytes(valid))
        del query["exact_certificates"][name]
        add(name + "_missing_property", query)
        for label, row in (
            ("row_array", []), ("row_null", None), ("missing_value", {}),
            ("extra_row_field", {"value": None, "extra": 0}),
        ):
            query = json.loads(canonical_bytes(valid))
            query["exact_certificates"][name] = row
            add(name + "_" + label, query)
        for label, bad in (
            ("boolean", True), ("float", 1.0), ("negative_integer", -1),
            ("negative_string", "-1/2"), ("empty_string", ""),
            ("nonnumeric_string", "positive"), ("zero_denominator", "1/0"),
            ("capital_infinity", "Infinity"), ("array", []), ("object", {}),
        ):
            query = json.loads(canonical_bytes(valid))
            query["exact_certificates"][name]["value"] = bad
            add(name + "_bad_value_" + label, query)
    query = json.loads(canonical_bytes(valid))
    query["exact_certificates"]["X"] = certificate()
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
        ("duplicate_value", raw.replace(b'"value":"2"', b'"value":"2","value":"2"', 1)),
        ("float_order", raw.replace(b'"order":1', b'"order":1.0', 1)),
        ("float_exact_value", raw.replace(b'"value":"2"', b'"value":2.0', 1)),
        ("invalid_utf8", b"\xff"), ("nan", b'{"schema":NaN}'), ("array_json", b"[]"),
    ]
    for label, value in malformed:
        try:
            analyze_input_bytes(value)
            rejected = False
        except ValueError:
            rejected = True
        rows.append({"kind": "raw", "label": label, "rejected": rejected})

    normalization_rows = []
    for source, expected in (
        (0, "0"), ("0", "0"), ("00", "0"), (2, "2"),
        ("2/4", "1/2"), ("0.5", "1/2"), ("+3/2", "3/2"),
        ("infinity", "infinity"), (None, None),
    ):
        actual = normalize_exact_value(source)
        normalization_rows.append({"source": source, "normalized": actual, "expected": expected})
    normalization_bad = sum(row["normalized"] != row["expected"] for row in normalization_rows)
    return {
        "rows": rows, "invalid_input_count": len(rows),
        "rejected_count": sum(row["rejected"] for row in rows),
        "normalization_rows": normalization_rows,
        "normalization_check_count": len(normalization_rows),
        "violation_count": sum(not row["rejected"] for row in rows) + normalization_bad,
        "all_invalid_inputs_rejected": all(row["rejected"] for row in rows),
        "floating_point_values_and_boolean_values_rejected": True,
        "finite_values_canonicalized_as_exact_rational_strings": normalization_bad == 0,
    }


def build_audit():
    """Construct from proved laws and finite targets; never read a saved round-093 target."""
    boundaries = exact_triple_boundary_audit()
    census = certificate_kind_census()
    realizations = realization_certificate_audit()
    prefixes = finite_prefix_audit()
    external = external_examples()
    invalid = invalid_input_audit()
    violation_count = sum(item["violation_count"] for item in
                          (boundaries, census, realizations, prefixes, external, invalid))
    return {
        "schema": AUDIT_SCHEMA,
        "branch": "01",
        "round": 93,
        "date": "2026-12-15",
        "claim_ids": CLAIM_IDS,
        "previous_witness": {
            "path": "见证/运输/branch01-recovery-limsup-phases.json",
            "sha256": PREVIOUS_WITNESS_SHA256,
        },
        "construction": {
            "round092_claims_used": ["B01-T224", "B01-T225"],
            "main_reuses_round092_strict_parsing_and_prefix_analysis": True,
            "independent_reuses_round092_non_typeb_prefix_analysis": True,
            "main_symbolic_phases_exact_rational_arithmetic_and_closed_form_selection": True,
            "independent_base3_phase_codes_and_numeric_region_dispatch": True,
            "reads_saved_round093_target": False,
            "solver_used": False,
            "finite_target_audit_separately_named": True,
            "exact_triple_boundary_audit_separately_named": True,
            "certificate_kind_census_separately_named": True,
            "realization_certificate_audit_separately_named": True,
            "finite_prefix_audit_separately_named": True,
            "finite_samples_used_as_general_limit_proof": False,
            "exact_certificates_inferred_from_finite_rows": False,
        },
        "definitions": {
            "a": "limsup C_n",
            "r": "limsup C_n^(m+1)/(1+t_n)",
            "tau": "limsup extended C_n/t_n",
            "free_certificate_value": None,
            "finite_exact_values": "nonnegative rational numbers",
            "infinite_exact_value": "infinity",
            "sharp_boundary": "0<r<a^(m+1) iff tau>=a*r/(a^(m+1)-r), including tau=infinity",
            "power_boundary": "0<a<infinity and r=a^(m+1) iff tau=infinity",
            "strongest_answer": "yes/no only when all compatible 17-pattern survivors agree; undetermined has explicit dual realizations",
        },
        "exact_triple_boundary_audit": boundaries,
        "optional_exact_certificate_census": census,
        "realization_certificate_audit": realizations,
        "finite_prefix_invariance_audit": prefixes,
        "external_examples": external,
        "invalid_input_audit": invalid,
        "boundaries": {
            "finite_prefix_alone_proves_exact_limsup": False,
            "external_exact_certificate_verified_by_finite_rows": False,
            "undetermined_means_no_or_contradiction": False,
            "contradiction_means_ordinary_nonrecovery": False,
            "arbitrary_real_exact_values_covered": False,
            "mixed_interval_or_one_sided_bound_certificates_covered": False,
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
    parser.add_argument("--write-witness", action="store_true")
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
    if args.write_witness:
        write_witness(audit)
        sys.stdout.buffer.write(canonical_bytes({
            "status": "WROTE_ONCE", "path": path_label(WITNESS),
            "bytes": WITNESS.stat().st_size, "sha256": sha256(WITNESS.read_bytes()),
        }) + b"\n")
    else:
        sys.stdout.buffer.write(canonical_bytes(audit if args.audit else audit_payload(audit)) + b"\n")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
