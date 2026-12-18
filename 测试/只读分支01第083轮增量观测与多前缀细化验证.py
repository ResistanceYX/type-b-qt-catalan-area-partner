"""Independent standard-library verifier for branch 01, round 083. No typeb import."""
from __future__ import annotations

import argparse
from fractions import Fraction
import hashlib
import json
import math
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[1]
WITNESS = ROOT / "见证/运输/branch01-incremental-refinement.json"
INPUT_SCHEMA = "typeb.branch01.incremental-refinement-query.v1"
OUTPUT_SCHEMA = "typeb.branch01.incremental-refinement.result.v1"
AUDIT_SCHEMA = "typeb.branch01.incremental-refinement.audit.v1"
CLAIM_IDS = ["B01-T206", "B01-T207"]
PREVIOUS_WITNESS_SHA256 = "e70ceb579bc1617c995046729e2ffe855a9d898589d4fcf48314dc297b15a715"
LEVELS = (Fraction(0), Fraction(1, 2), Fraction(1), Fraction(2))
TAIL_LEVELS = (Fraction(0), Fraction(1, 2), Fraction(1), Fraction(3, 2), Fraction(2))


def require(condition, message="invalid input"):
    if not condition:
        raise ValueError(message)


def no_duplicate_pairs(pairs):
    result = {}
    for key, value in pairs:
        require(key not in result, "duplicate JSON key")
        result[key] = value
    return result


def reject_float(value):
    raise ValueError("JSON floats are forbidden")


def reject_constant(value):
    raise ValueError("nonfinite JSON constants are forbidden")


def parse_json(raw):
    require(type(raw) is bytes, "input must be bytes")
    try:
        text = raw.decode("utf-8")
    except UnicodeDecodeError as error:
        raise ValueError("invalid UTF-8") from error
    try:
        value = json.loads(text, object_pairs_hook=no_duplicate_pairs,
                           parse_float=reject_float, parse_constant=reject_constant)
    except (json.JSONDecodeError, RecursionError) as error:
        raise ValueError("invalid JSON") from error
    return value


def canonical_bytes(value):
    return json.dumps(value, ensure_ascii=False, sort_keys=True,
                      separators=(",", ":"), allow_nan=False).encode("utf-8")


def sha256(raw):
    return hashlib.sha256(raw).hexdigest()


def rational(value, name="rational"):
    require(type(value) in (str, int) and type(value) is not bool, name)
    try:
        result = Fraction(value)
    except (ValueError, ZeroDivisionError) as error:
        raise ValueError(name) from error
    return result


def upper_value(row):
    return math.inf if row["upper"] == "infinity" else Fraction(row["upper"])


def exact_text(value):
    return "infinity" if value == math.inf else str(value)


def certificate_pool():
    return [
        {"id": "A", "compatible": ["r0", "r1"], "lower": "0", "upper": "1",
         "sources": ["audit:A", "shared"]},
        {"id": "B", "compatible": ["r1", "r2"], "lower": "0", "upper": "1",
         "sources": ["audit:B"]},
        {"id": "C", "compatible": ["r0"], "lower": "0", "upper": "0",
         "sources": ["audit:C", "shared"]},
        {"id": "D", "compatible": ["r0", "r1", "r2"], "lower": "2", "upper": "infinity",
         "sources": ["audit:D"]},
        {"id": "E", "compatible": ["r0", "r1"], "lower": "1/2", "upper": "infinity",
         "sources": ["audit:E"]},
        {"id": "F", "compatible": ["r1"], "lower": "0", "upper": "infinity",
         "sources": ["audit:F"]},
        {"id": "G", "compatible": ["r2"], "lower": "0", "upper": "1",
         "sources": ["audit:G", "shared"]},
        {"id": "H", "compatible": ["r0", "r1", "r2"], "lower": "0", "upper": "infinity",
         "sources": ["audit:H"]},
    ]


def normalize_certificate(certificate, universe):
    require(type(certificate) is dict and
            set(certificate) == {"id", "compatible", "lower", "upper", "sources"},
            "certificate fields")
    identifier = certificate["id"]
    require(type(identifier) is str and identifier, "certificate id")
    compatible = certificate["compatible"]
    require(type(compatible) is list and compatible, "compatible set")
    require(all(type(item) is str for item in compatible), "compatible extension")
    require(len(set(compatible)) == len(compatible), "duplicate compatible extension")
    require(set(compatible) <= set(universe), "compatible extension outside universe")
    sources = certificate["sources"]
    require(type(sources) is list and sources and
            all(type(source) is str and source for source in sources), "sources")
    require(len(set(sources)) == len(sources), "duplicate source")
    lower = rational(certificate["lower"], "lower")
    require(lower >= 0, "negative lower")
    if certificate["upper"] == "infinity":
        upper = math.inf
    else:
        upper = rational(certificate["upper"], "upper")
    require(upper >= 0 and lower <= upper, "empty certificate interval")
    return {"id": identifier, "compatible": sorted(compatible), "lower": str(lower),
            "upper": exact_text(upper), "sources": sorted(sources)}


def parse_tail(tail):
    require(type(tail) is dict and type(tail.get("kind")) is str, "tail")
    if tail["kind"] == "constant":
        require(set(tail) == {"kind"}, "constant tail fields")
        return {"kind": "constant"}
    require(tail["kind"] == "geometric", "tail kind")
    require(set(tail) == {"kind", "lower_limit", "upper_limit", "ratio"},
            "geometric tail fields")
    lower = rational(tail["lower_limit"], "tail lower limit")
    upper = rational(tail["upper_limit"], "tail upper limit")
    ratio = rational(tail["ratio"], "tail ratio")
    require(0 <= lower <= upper, "tail limit interval")
    require(0 <= ratio < 1, "tail ratio")
    return {"kind": "geometric", "lower_limit": str(lower),
            "upper_limit": str(upper), "ratio": str(ratio)}


def normalize(query):
    require(type(query) is dict and set(query) ==
            {"schema", "universe", "initial_certificates", "increments", "level", "tail"},
            "query fields")
    require(query["schema"] == INPUT_SCHEMA, "input schema")
    universe = query["universe"]
    require(type(universe) is list and universe and
            all(type(item) is str and item for item in universe), "universe")
    require(len(set(universe)) == len(universe), "duplicate universe extension")
    universe = sorted(universe)
    level = rational(query["level"], "level")
    require(level >= 0, "negative level")
    tail = parse_tail(query["tail"])
    require(type(query["initial_certificates"]) is list and query["initial_certificates"],
            "initial certificates")
    require(type(query["increments"]) is list, "increments")
    initial = [normalize_certificate(certificate, universe)
               for certificate in query["initial_certificates"]]
    require(len({certificate["id"] for certificate in initial}) == len(initial),
            "duplicate initial certificate")
    initial.sort(key=lambda certificate: certificate["id"])
    seen = {certificate["id"] for certificate in initial}
    increments = []
    for increment in query["increments"]:
        require(type(increment) is list, "increment")
        normalized = [normalize_certificate(certificate, universe)
                      for certificate in increment]
        identifiers = [certificate["id"] for certificate in normalized]
        require(len(set(identifiers)) == len(identifiers), "duplicate increment certificate")
        require(not (seen & set(identifiers)), "globally duplicate certificate")
        normalized.sort(key=lambda certificate: certificate["id"])
        increments.append(normalized)
        seen.update(identifiers)
    return {"schema": INPUT_SCHEMA, "universe": universe,
            "initial_certificates": initial, "increments": increments,
            "level": str(level), "tail": tail}


def answers(lower, upper, level):
    absolute = "member" if upper <= level else "nonmember" if lower > level else "undetermined"
    exact = "yes" if upper == 0 else "no" if lower > 0 else "undetermined"
    return absolute, exact


def pointwise_stage(stage, universe, certificates, new_certificates, level):
    join = []
    active_lower_at_extension = {}
    for extension in universe:
        active = [certificate for certificate in certificates
                  if extension in certificate["compatible"]]
        if active:
            active_lower_at_extension[extension] = max(
                Fraction(certificate["lower"]) for certificate in active)
        if len(active) == len(certificates):
            join.append(extension)
    lower = max(Fraction(certificate["lower"]) for certificate in certificates)
    upper = min(upper_value(certificate) for certificate in certificates)
    consistent = bool(join) and lower <= upper
    contradiction = None if consistent else (
        "empty_compatible_intersection" if not join else "empty_certified_interval")
    if consistent:
        absolute, exact = answers(lower, upper, level)
    else:
        absolute = exact = "not_applicable"
    return {
        "stage": stage,
        "new_certificate_ids": [certificate["id"] for certificate in new_certificates],
        "cumulative_certificate_ids": sorted(certificate["id"] for certificate in certificates),
        "cumulative_certificate_count": len(certificates),
        "source_union": sorted({source for certificate in certificates
                                for source in certificate["sources"]}),
        "status": "consistent" if consistent else "contradictory",
        "contradiction_kind": contradiction,
        "common_extensions": join,
        "lower": str(lower), "upper": exact_text(upper),
        "absolute_level": absolute, "exact_sequence": exact,
    }


def tail_values(last, tail, step):
    if tail["kind"] == "constant":
        return Fraction(last["lower"]), upper_value(last)
    ratio = Fraction(tail["ratio"])
    a, b = Fraction(tail["lower_limit"]), Fraction(tail["upper_limit"])
    ell, u = Fraction(last["lower"]), upper_value(last)
    power = ratio ** step
    return a - (a - ell) * power, b + (u - b) * power


def attainment(stages, key, target):
    for row in stages:
        value = upper_value(row) if key == "upper" else Fraction(row[key])
        if value == target:
            return row["stage"]
    return None


def make_limit(normalized, stages):
    last = stages[-1]
    tail = normalized["tail"]
    if tail["kind"] == "constant":
        lower, upper, ratio = Fraction(last["lower"]), upper_value(last), None
    else:
        lower = Fraction(tail["lower_limit"])
        upper = Fraction(tail["upper_limit"])
        ratio = Fraction(tail["ratio"])
        require(upper_value(last) != math.inf, "geometric tail needs finite upper")
        require(Fraction(last["lower"]) <= lower <= upper <= upper_value(last),
                "geometric limits outside last interval")
    lower_stage = attainment(stages, "lower", lower)
    upper_stage = attainment(stages, "upper", upper)
    if tail["kind"] == "geometric" and ratio == 0:
        lower_stage = last["stage"] + 1 if lower_stage is None else lower_stage
        upper_stage = last["stage"] + 1 if upper_stage is None else upper_stage
    if tail["kind"] == "constant":
        require(lower_stage is not None and upper_stage is not None)
    return {
        "model_exists": True,
        "semantics": "all joint certificate models satisfying every finite prefix",
        "tail_kind": tail["kind"], "ratio": exact_text(ratio) if ratio is not None else None,
        "common_extensions": last["common_extensions"],
        "lower": exact_text(lower), "upper": exact_text(upper),
        "lower_attained_at_finite_stage": lower_stage is not None,
        "upper_attained_at_finite_stage": upper_stage is not None,
        "lower_attainment_stage": lower_stage, "upper_attainment_stage": upper_stage,
        "fixed_actual_extrema_inferred": False,
    }


def least_power_at_most(ratio, target):
    """Least k>=1 with ratio**k <= target, for 0<ratio<1 and 0<target<1."""
    require(0 < ratio < 1 and 0 < target < 1)
    low, high = 0, 1
    while ratio ** high > target:
        low, high = high, high * 2
    while high - low > 1:
        middle = (low + high) // 2
        if ratio ** middle <= target:
            high = middle
        else:
            low = middle
    return high


def least_power_below(ratio, target):
    """Least k>=1 with ratio**k < target, for 0<ratio<1 and 0<target<=1."""
    require(0 < ratio < 1 and 0 < target <= 1)
    low, high = 0, 1
    while ratio ** high >= target:
        low, high = high, high * 2
    while high - low > 1:
        middle = (low + high) // 2
        if ratio ** middle < target:
            high = middle
        else:
            low = middle
    return high


def independent_first(stages, normalized, limit, wanted):
    key = "absolute_level" if wanted in ("member", "nonmember") else "exact_sequence"
    for row in stages:
        if row[key] == wanted:
            return row["stage"]
    tail = normalized["tail"]
    if tail["kind"] == "constant":
        return None
    last = stages[-1]
    ell, u = Fraction(last["lower"]), upper_value(last)
    a, b = Fraction(tail["lower_limit"]), Fraction(tail["upper_limit"])
    ratio = Fraction(tail["ratio"])
    level = Fraction(normalized["level"])
    step = None
    if wanted in ("member", "yes"):
        threshold = level if wanted == "member" else Fraction(0)
        if b > threshold:
            return None
        if ratio == 0:
            step = 1
        elif b == threshold:
            return None
        else:
            target = (threshold - b) / (u - b)
            if target >= 1:
                step = 0
            elif target > 0:
                step = least_power_at_most(ratio, target)
    else:
        threshold = level if wanted == "nonmember" else Fraction(0)
        if a <= threshold:
            return None
        if ratio == 0:
            step = 1
        elif a == ell:
            step = 0
        else:
            target = (a - threshold) / (a - ell)
            if target > 1:
                step = 0
            elif target > 0:
                step = least_power_below(ratio, target)
    if step is None:
        return None
    if step == 0:
        raise AssertionError("history scan missed a stage-zero decision")
    return last["stage"] + step


def undetermined_witnesses(limit, level, kind):
    lower, upper = Fraction(limit["lower"]), upper_value(limit)
    absolute, exact = answers(lower, upper, level)
    answer = absolute if kind == "absolute_level" else exact
    if answer != "undetermined":
        return None
    extension = limit["common_extensions"][0]
    if kind == "absolute_level":
        positive = level + 1 if upper == math.inf else upper
        return {"member": {"extension": extension, "threshold": str(lower)},
                "nonmember": {"extension": extension, "threshold": exact_text(positive)}}
    positive = Fraction(1) if upper == math.inf else upper
    return {"zero": {"extension": extension, "threshold": "0"},
            "positive": {"extension": extension, "threshold": exact_text(positive)}}


def evolution(normalized, stages, limit, kind):
    level = Fraction(normalized["level"])
    lower, upper = Fraction(limit["lower"]), upper_value(limit)
    absolute, exact = answers(lower, upper, level)
    if kind == "absolute_level":
        positive, negative = "member", "nonmember"
        positive_key, negative_key = "first_member_stage", "first_nonmember_stage"
        limit_answer = absolute
    else:
        positive, negative = "yes", "no"
        positive_key, negative_key = "first_yes_stage", "first_no_stage"
        limit_answer = exact
    first_positive = independent_first(stages, normalized, limit, positive)
    first_negative = independent_first(stages, normalized, limit, negative)
    require(first_positive is None or first_negative is None)
    finite_answer = (positive if first_positive is not None else
                     negative if first_negative is not None else "undetermined")
    discrepancy = finite_answer != limit_answer
    if discrepancy:
        require(finite_answer == "undetermined" and limit_answer == positive)
        discrepancy_kind = ("nonattained_upper_limit_at_level"
                            if kind == "absolute_level" else "nonattained_zero_upper_limit")
    else:
        discrepancy_kind = "none"
    definite = [value for value in (first_positive, first_negative) if value is not None]
    return {
        "stage_answers": [row[kind] for row in stages],
        "observed_answer": stages[-1][kind], "eventual_finite_answer": finite_answer,
        "limit_answer": limit_answer, positive_key: first_positive, negative_key: first_negative,
        "first_definite_stage": min(definite) if definite else None,
        "persistent_undetermined": finite_answer == "undetermined",
        "finite_limit_discrepancy": discrepancy, "discrepancy_kind": discrepancy_kind,
        "limit_undetermined_witnesses": undetermined_witnesses(limit, level, kind),
        "definite_answers_never_reverse_under_consistent_refinement": True,
    }


def contradiction_evolution(stages, kind):
    return {
        "stage_answers": [row[kind] for row in stages],
        "observed_answer": stages[-1][kind], "eventual_finite_answer": "not_applicable",
        "limit_answer": "not_applicable",
        ("first_member_stage" if kind == "absolute_level" else "first_yes_stage"): None,
        ("first_nonmember_stage" if kind == "absolute_level" else "first_no_stage"): None,
        "first_definite_stage": None, "persistent_undetermined": False,
        "finite_limit_discrepancy": False, "discrepancy_kind": "not_applicable",
        "limit_undetermined_witnesses": None,
        "definite_answers_never_reverse_under_consistent_refinement": True,
    }


def build(query):
    normalized = normalize(query)
    certificates = []
    stages = []
    increments = [normalized["initial_certificates"]] + normalized["increments"]
    for stage, increment in enumerate(increments):
        certificates = sorted(certificates + increment, key=lambda certificate: certificate["id"])
        stages.append(pointwise_stage(stage, normalized["universe"], certificates,
                                      increment, Fraction(normalized["level"])))
    contradictions = [row["stage"] for row in stages if row["status"] == "contradictory"]
    first_contradiction = min(contradictions) if contradictions else None
    if first_contradiction is None:
        limit = make_limit(normalized, stages)
        absolute = evolution(normalized, stages, limit, "absolute_level")
        exact = evolution(normalized, stages, limit, "exact_sequence")
        status = "consistent"
    else:
        limit = {
            "model_exists": False,
            "semantics": "all joint certificate models satisfying every finite prefix",
            "tail_kind": normalized["tail"]["kind"], "ratio": normalized["tail"].get("ratio"),
            "common_extensions": None, "lower": None, "upper": None,
            "lower_attained_at_finite_stage": None, "upper_attained_at_finite_stage": None,
            "lower_attainment_stage": None, "upper_attainment_stage": None,
            "fixed_actual_extrema_inferred": False, "reason": "contradictory_finite_prefix",
        }
        absolute = contradiction_evolution(stages, "absolute_level")
        exact = contradiction_evolution(stages, "exact_sequence")
        status = "contradictory"
    return {
        "schema": OUTPUT_SCHEMA, "input": normalized, "status": status,
        "observed_stage_count": len(stages), "stages": stages,
        "first_contradiction_stage": first_contradiction, "contradiction_is_absorbing": True,
        "limit": limit, "evolution": {"absolute_level": absolute, "exact_sequence": exact},
        "construction_reads_saved_target": False, "ordinary_analysis_reads_repository_files": False,
        "solver_used": False, "arbitrary_infinite_stream_algorithm_claimed": False,
        "fixed_actual_threshold_answer_claimed": False,
    }


def build_bytes(raw):
    return build(parse_json(raw))


def make_stream(indices, level=Fraction(0), tail=None):
    pool = certificate_pool()
    return {"schema": INPUT_SCHEMA, "universe": ["r0", "r1", "r2"],
            "initial_certificates": [dict(pool[indices[0]])],
            "increments": [[dict(pool[index])] for index in indices[1:]],
            "level": str(level), "tail": {"kind": "constant"} if tail is None else tail}


def geometric_query(lower_limit, upper_limit, ratio, level):
    return {"schema": INPUT_SCHEMA, "universe": ["r0", "r1"],
            "initial_certificates": [{"id": "base", "compatible": ["r0", "r1"],
                                      "lower": "0", "upper": "2", "sources": ["audit:base"]}],
            "increments": [[{"id": "narrow", "compatible": ["r0"], "lower": "0",
                             "upper": "2", "sources": ["audit:narrow"]}]],
            "level": str(level), "tail": {"kind": "geometric",
                "lower_limit": str(lower_limit), "upper_limit": str(upper_limit),
                "ratio": str(ratio)}}


def permutations_recursive(items, length, prefix=()):
    if len(prefix) == length:
        yield prefix
        return
    for item in items:
        if item not in prefix:
            yield from permutations_recursive(items, length, prefix + (item,))


def finite_prefix_stream_census():
    rows = []
    counts = {"history_count": 0, "query_count": 0, "stage_result_count": 0,
              "consistent_query_count": 0, "contradictory_query_count": 0,
              "monotonic_bound_check_count": 0, "common_extension_subset_check_count": 0,
              "consistent_definite_preservation_check_count": 0,
              "contradiction_absorption_check_count": 0, "constant_limit_check_count": 0,
              "first_decision_check_count": 0, "level_member": 0, "level_nonmember": 0,
              "level_undetermined": 0, "level_not_applicable": 0, "exact_yes": 0,
              "exact_no": 0, "exact_undetermined": 0, "exact_not_applicable": 0}
    pool = certificate_pool()
    for length in (1, 2, 3):
        for indices in permutations_recursive(range(len(pool)), length):
            counts["history_count"] += 1
            for level in LEVELS:
                result = build(make_stream(indices, level))
                counts["query_count"] += 1
                stages = result["stages"]
                counts["stage_result_count"] += len(stages)
                for before, after in zip(stages, stages[1:]):
                    require(Fraction(before["lower"]) <= Fraction(after["lower"]))
                    require(upper_value(before) >= upper_value(after))
                    counts["monotonic_bound_check_count"] += 2
                    require(set(after["common_extensions"]) <= set(before["common_extensions"]))
                    counts["common_extension_subset_check_count"] += 1
                    for key, definite in (("absolute_level", {"member", "nonmember"}),
                                          ("exact_sequence", {"yes", "no"})):
                        if before[key] in definite and after["status"] == "consistent":
                            require(after[key] == before[key])
                            counts["consistent_definite_preservation_check_count"] += 1
                        if before["status"] == "contradictory":
                            require(after["status"] == "contradictory" and after[key] == "not_applicable")
                contradiction = result["first_contradiction_stage"]
                if contradiction is not None:
                    counts["contradictory_query_count"] += 1
                    require(all(row["status"] == "contradictory" for row in stages[contradiction:]))
                    counts["contradiction_absorption_check_count"] += len(stages) - contradiction
                else:
                    counts["consistent_query_count"] += 1
                    last = stages[-1]
                    require(result["limit"]["lower"] == last["lower"] and
                            result["limit"]["upper"] == last["upper"])
                    counts["constant_limit_check_count"] += 1
                    for kind, prefix in (("absolute_level", "level"), ("exact_sequence", "exact")):
                        current = result["evolution"][kind]
                        require(current["eventual_finite_answer"] == last[kind] and
                                current["limit_answer"] == last[kind])
                        counts[prefix + "_" + last[kind]] += 1
                        for answer, key in (("member", "first_member_stage"),
                                            ("nonmember", "first_nonmember_stage"),
                                            ("yes", "first_yes_stage"), ("no", "first_no_stage")):
                            if key not in current:
                                continue
                            expected = next((row["stage"] for row in stages if row[kind] == answer), None)
                            require(current[key] == expected)
                            counts["first_decision_check_count"] += 1
                rows.append({"indices": list(indices), "level": str(level), "status": result["status"],
                    "first_contradiction_stage": contradiction,
                    "stage_bounds": [[row["lower"], row["upper"]] for row in stages],
                    "stage_common_extension_counts": [len(row["common_extensions"]) for row in stages],
                    "level_evolution": result["evolution"]["absolute_level"]["stage_answers"],
                    "exact_evolution": result["evolution"]["exact_sequence"]["stage_answers"],
                    "level_limit": result["evolution"]["absolute_level"]["limit_answer"],
                    "exact_limit": result["evolution"]["exact_sequence"]["limit_answer"]})
    return {"name": "finite_prefix_stream_census", "family_sizes": [1, 2, 3],
            "levels": [str(level) for level in LEVELS], "tail_kind": "constant",
            "counts": counts, "rows": rows, "rows_sha256": sha256(canonical_bytes(rows)),
            "finite_audit_replaces_general_proof": False,
            "main_analysis_enumerates_future_stages": False, "violation_count": 0}


def iterated_first(stages, tail, kind, wanted, level):
    for row in stages:
        if row[kind] == wanted:
            return row["stage"]
    if tail["kind"] == "constant":
        return None
    last = stages[-1]
    for step in range(1, 129):
        lower, upper = tail_values(last, tail, step)
        if kind == "absolute_level":
            current = ("member" if upper <= level else
                       "nonmember" if lower > level else "undetermined")
        else:
            current = "yes" if upper == 0 else "no" if lower > 0 else "undetermined"
        if current == wanted:
            return last["stage"] + step
    return None


def geometric_tail_census():
    values = [Fraction(0), Fraction(1, 2), Fraction(1), Fraction(3, 2), Fraction(2)]
    ratios = [Fraction(0), Fraction(1, 2), Fraction(2, 3)]
    rows = []
    counts = {"query_count": 0, "tail_formula_step_count": 0, "tail_bound_check_count": 0,
              "tail_monotonicity_check_count": 0, "attainment_check_count": 0,
              "limit_answer_check_count": 0, "finite_answer_check_count": 0,
              "discrepancy_check_count": 0, "finite_limit_discrepancy_count": 0,
              "nonattained_member_discrepancy_count": 0, "nonattained_zero_discrepancy_count": 0,
              "level_member": 0, "level_nonmember": 0, "level_undetermined": 0,
              "exact_yes": 0, "exact_no": 0, "exact_undetermined": 0}
    for a in values:
        for b in values:
            if a > b:
                continue
            for ratio in ratios:
                for level in TAIL_LEVELS:
                    query = geometric_query(a, b, ratio, level)
                    result = build(query)
                    require(result["status"] == "consistent")
                    counts["query_count"] += 1
                    stages, tail, last = result["stages"], query["tail"], result["stages"][-1]
                    ell, u = Fraction(last["lower"]), Fraction(last["upper"])
                    previous = (ell, u)
                    for step in range(17):
                        lower, upper = tail_values(last, tail, step)
                        require(ell <= lower <= a and b <= upper <= u and lower <= upper)
                        counts["tail_bound_check_count"] += 4
                        if step:
                            require(previous[0] <= lower and previous[1] >= upper)
                            counts["tail_monotonicity_check_count"] += 2
                        previous = (lower, upper)
                        counts["tail_formula_step_count"] += 1
                    limit = result["limit"]
                    require(limit["lower"] == str(a) and limit["upper"] == str(b))
                    for key, target in (("lower", a), ("upper", b)):
                        expected = attainment(stages, key, target)
                        if expected is None and ratio == 0:
                            expected = last["stage"] + 1
                        require(limit[key + "_attainment_stage"] == expected)
                        counts["attainment_check_count"] += 1
                    absolute = result["evolution"]["absolute_level"]
                    exact = result["evolution"]["exact_sequence"]
                    expected_level, expected_exact = answers(a, b, level)
                    require(absolute["limit_answer"] == expected_level and
                            exact["limit_answer"] == expected_exact)
                    counts["limit_answer_check_count"] += 2
                    counts["level_" + expected_level] += 1
                    counts["exact_" + expected_exact] += 1
                    for kind, current, pairs in (
                            ("absolute_level", absolute,
                             (("member", "first_member_stage"),
                              ("nonmember", "first_nonmember_stage"))),
                            ("exact_sequence", exact,
                             (("yes", "first_yes_stage"), ("no", "first_no_stage")))):
                        for answer, key in pairs:
                            actual = iterated_first(stages, tail, kind, answer, level)
                            if actual is None and current[key] is not None:
                                raise AssertionError((tail, level, answer, current[key]))
                            if actual is not None:
                                require(current[key] == actual)
                            counts["finite_answer_check_count"] += 1
                    for current, kind in ((absolute, "absolute_level"), (exact, "exact_sequence")):
                        discrepancy = current["finite_limit_discrepancy"]
                        require(discrepancy == (current["eventual_finite_answer"] != current["limit_answer"]))
                        if discrepancy:
                            require(current["persistent_undetermined"])
                            counts["finite_limit_discrepancy_count"] += 1
                            if kind == "absolute_level":
                                require(expected_level == "member" and a <= level == b and
                                        limit["upper_attainment_stage"] is None)
                                counts["nonattained_member_discrepancy_count"] += 1
                            else:
                                require(expected_exact == "yes" and b == 0 and
                                        limit["upper_attainment_stage"] is None)
                                counts["nonattained_zero_discrepancy_count"] += 1
                        counts["discrepancy_check_count"] += 1
                    rows.append({"lower_limit": str(a), "upper_limit": str(b),
                        "ratio": str(ratio), "level": str(level),
                        "level_finite": absolute["eventual_finite_answer"], "level_limit": expected_level,
                        "exact_finite": exact["eventual_finite_answer"], "exact_limit": expected_exact,
                        "first_member_stage": absolute["first_member_stage"],
                        "first_nonmember_stage": absolute["first_nonmember_stage"],
                        "first_yes_stage": exact["first_yes_stage"], "first_no_stage": exact["first_no_stage"],
                        "upper_attainment_stage": limit["upper_attainment_stage"],
                        "level_discrepancy": absolute["finite_limit_discrepancy"],
                        "exact_discrepancy": exact["finite_limit_discrepancy"]})
    return {"name": "geometric_tail_census", "levels": [str(level) for level in TAIL_LEVELS],
            "ratios": [str(ratio) for ratio in ratios], "observed_tail_steps_per_query": 17,
            "counts": counts, "rows": rows, "rows_sha256": sha256(canonical_bytes(rows)),
            "finite_iteration_proves_general_limit": False, "violation_count": 0}


def external_examples():
    specifications = [
        ("constant_member", make_stream((0, 2), Fraction(0))),
        ("constant_nonmember", make_stream((0, 4), Fraction(0))),
        ("constant_persistent_undetermined", make_stream((0,), Fraction(1, 2))),
        ("nonattained_limit_member", geometric_query(0, 1, Fraction(1, 2), 1)),
        ("attained_limit_member", geometric_query(0, 1, 0, 1)),
        ("strict_crossing_before_limit", geometric_query(0, Fraction(1, 2), Fraction(1, 2), 1)),
        ("limit_nonmember", geometric_query(Fraction(3, 2), 2, Fraction(1, 2), 1)),
        ("nonattained_limit_zero", geometric_query(0, 0, Fraction(1, 2), 0)),
        ("contradiction_absorbing", make_stream((0, 3, 4), Fraction(1))),
    ]
    rows = []
    for name, query in specifications:
        result = build(query)
        level = result["evolution"]["absolute_level"]
        exact = result["evolution"]["exact_sequence"]
        if name == "constant_member":
            require(level["eventual_finite_answer"] == "member" and level["first_member_stage"] == 1)
        elif name == "constant_nonmember":
            require(level["eventual_finite_answer"] == "nonmember" and level["first_nonmember_stage"] == 1)
        elif name == "nonattained_limit_member":
            require(level["finite_limit_discrepancy"] and level["limit_answer"] == "member")
        elif name == "attained_limit_member":
            require(not level["finite_limit_discrepancy"] and level["first_member_stage"] == 2)
        elif name == "strict_crossing_before_limit":
            require(level["first_member_stage"] == 3)
        elif name == "limit_nonmember":
            require(level["first_nonmember_stage"] == 3 and exact["first_no_stage"] == 2)
        elif name == "nonattained_limit_zero":
            require(exact["finite_limit_discrepancy"] and exact["limit_answer"] == "yes")
        elif name == "contradiction_absorbing":
            require(result["first_contradiction_stage"] == 1 and
                    result["stages"][-1]["status"] == "contradictory")
        rows.append({"name": name, "query": query, "status": result["status"],
                     "first_contradiction_stage": result["first_contradiction_stage"],
                     "limit": result["limit"], "evolution": result["evolution"]})
    shuffled = geometric_query(0, 1, Fraction(1, 2), 1)
    shuffled["universe"].reverse()
    shuffled["initial_certificates"][0]["compatible"].reverse()
    shuffled["initial_certificates"][0]["sources"].reverse()
    require(canonical_bytes(build(shuffled)) == canonical_bytes(
        build(geometric_query(0, 1, Fraction(1, 2), 1))))
    empty = make_stream((0,), Fraction(1, 2))
    empty["increments"] = [[], []]
    empty_result = build(empty)
    require([row["new_certificate_ids"] for row in empty_result["stages"]] ==
            [[certificate_pool()[0]["id"]], [], []])
    return {"rows": rows, "row_count": len(rows),
            "universe_and_certificate_list_permutation_invariant": True,
            "increment_order_is_semantic_and_not_permuted": True,
            "empty_increments_preserve_state": True,
            "rows_sha256": sha256(canonical_bytes(rows))}


def invalid_input_audit():
    valid = geometric_query(0, 1, Fraction(1, 2), 1)
    invalid = [dict(valid, schema="wrong"), dict(valid, extra=0), dict(valid, universe=[]),
        dict(valid, initial_certificates=[]), dict(valid, increments={}), dict(valid, increments=[{}]),
        dict(valid, level="-1"), dict(valid, tail={"kind": "unknown"}),
        dict(valid, tail={"kind": "constant", "extra": 0}),
        dict(valid, tail={"kind": "geometric", "lower_limit": "0", "upper_limit": "1"}),
        dict(valid, tail={"kind": "geometric", "lower_limit": "0", "upper_limit": "1", "ratio": "1"}),
        dict(valid, tail={"kind": "geometric", "lower_limit": "0", "upper_limit": "1", "ratio": "-1/2"}),
        dict(valid, tail={"kind": "geometric", "lower_limit": "2", "upper_limit": "1", "ratio": "1/2"}),
        dict(valid, tail={"kind": "geometric", "lower_limit": "0", "upper_limit": "3", "ratio": "1/2"}),
        dict(valid, tail={"kind": "geometric", "lower_limit": "3", "upper_limit": "3", "ratio": "1/2"})]
    duplicate = geometric_query(0, 1, Fraction(1, 2), 1)
    duplicate["increments"] = [[duplicate["initial_certificates"][0]]]
    invalid.append(duplicate)
    infinite_upper = make_stream((4,), Fraction(1))
    infinite_upper["tail"] = {"kind": "geometric", "lower_limit": "1/2",
                              "upper_limit": "2", "ratio": "1/2"}
    invalid.append(infinite_upper)
    rows = []
    for index, query in enumerate(invalid):
        try:
            build(query)
        except ValueError:
            rows.append({"index": index, "kind": "structured", "rejected": True})
        else:
            raise AssertionError(("accepted invalid structured input", index))
    raw = canonical_bytes(valid)
    malformed = [raw.replace(b'"level":"1"', b'"level":"1","level":"1"'),
        raw.replace(b'"lower":"0"', b'"lower":"0","lower":"0"'),
        raw.replace(b'"level":"1"', b'"level":1.0'), b"\xff", b'{"schema":NaN}', b"[]"]
    for value in malformed:
        try:
            build_bytes(value)
        except ValueError:
            rows.append({"index": len(rows), "kind": "bytes", "rejected": True})
        else:
            raise AssertionError("accepted invalid byte input")
    return {"invalid_input_count": len(rows), "rows": rows,
            "all_rejected": True, "violation_count": 0}


def general_laws():
    return {"B01-T206": {
        "consistent_finite_prefixes_imply_infinite_limit_model_on_finite_universe": True,
        "definite_answers_absorbing_under_consistent_refinement": True,
        "contradiction_absorbing": True,
        "eventual_nonmember_iff_limit_lower_strictly_above_level": True,
        "eventual_member_iff_upper_strictly_below_or_attained_at_level": True,
        "persistent_undetermined_iff_limit_undetermined_or_nonattained_limit_member": True,
        "exact_zero_nonattainment_analogue_proved": True,
        "fixed_actual_function_semantics_inferred": False},
        "B01-T207": {"strict_incremental_schema": True, "constant_and_geometric_tails_exact": True,
            "geometric_resolution_stage_exact_integer_search": True,
            "independent_pointwise_stream_construction": True,
            "arbitrary_infinite_tail_algorithm_claimed": False,
            "finite_audit_replaces_general_proof": False, "integrated_round080_gateway": False}}


def build_audit():
    finite = finite_prefix_stream_census()
    geometric = geometric_tail_census()
    examples = external_examples()
    invalid = invalid_input_audit()
    result = {"schema": AUDIT_SCHEMA, "round": 83, "direct_previous_round": 82,
        "title": "增量观测与多前缀细化", "status": "PASS", "claims": CLAIM_IDS,
        "general_laws": general_laws(), "finite_prefix_stream_census": finite,
        "geometric_tail_census": geometric, "external_examples": examples,
        "invalid_input_audit": invalid,
        "construction": {"reads_saved_round083_target": False, "solver_used": False,
            "ordinary_analysis_reads_repository_files": False,
            "main_analysis_enumerates_arbitrary_infinite_tail": False,
            "finite_enumeration_audit_separately_named": True,
            "geometric_resolution_uses_exact_integer_search": True,
            "independent_iteration_is_not_main_algorithm": True},
        "boundaries": {"round066_formal_objects_created": False,
            "previous_witnesses_modified": False,
            "persistent_undetermined_called_limit_undetermined": False,
            "nonattained_limit_member_called_finite_member": False,
            "contradiction_called_undetermined_or_no": False,
            "fixed_actual_extrema_inferred": False,
            "arbitrary_infinite_stream_algorithm_claimed": False,
            "round080_gateway_modified": False, "round082_composition_module_modified": False,
            "finite_audit_replaces_general_proof": False, "next_round_authorized": False,
            "remote_upload_performed": False, "package_created": False},
        "previous_round": {"round": 82, "witness_sha256": PREVIOUS_WITNESS_SHA256,
            "seal_status_at_round083_start": "FINAL_READONLY_SEAL_OK"},
        "violation_count": finite["violation_count"] + geometric["violation_count"] + invalid["violation_count"]}
    require(result["violation_count"] == 0)
    return result


def audit_payload(audit):
    finite, geometric = audit["finite_prefix_stream_census"], audit["geometric_tail_census"]
    raw = canonical_bytes(audit)
    return {"schema": AUDIT_SCHEMA, "round": 83, "claims": CLAIM_IDS, "status": audit["status"],
        "history_count": finite["counts"]["history_count"],
        "finite_query_count": finite["counts"]["query_count"],
        "stage_result_count": finite["counts"]["stage_result_count"],
        "geometric_query_count": geometric["counts"]["query_count"],
        "tail_formula_step_count": geometric["counts"]["tail_formula_step_count"],
        "finite_limit_discrepancy_count": geometric["counts"]["finite_limit_discrepancy_count"],
        "nonattained_member_discrepancy_count": geometric["counts"]["nonattained_member_discrepancy_count"],
        "nonattained_zero_discrepancy_count": geometric["counts"]["nonattained_zero_discrepancy_count"],
        "invalid_input_count": audit["invalid_input_audit"]["invalid_input_count"],
        "finite_rows_sha256": finite["rows_sha256"], "geometric_rows_sha256": geometric["rows_sha256"],
        "violation_count": audit["violation_count"], "construction_reads_saved_target": False,
        "solver_used": False, "previous_witness_sha256": PREVIOUS_WITNESS_SHA256,
        "witness": str(WITNESS.relative_to(ROOT)), "witness_bytes": len(raw),
        "witness_sha256": sha256(raw)}


def read_witness(path=None):
    path = WITNESS if path is None else Path(path)
    raw = path.read_bytes()
    saved = parse_json(raw)
    require(type(saved) is dict and saved.get("schema") == AUDIT_SCHEMA)
    require(canonical_bytes(saved) == raw)
    return saved


def verify(saved):
    require(saved["schema"] == AUDIT_SCHEMA and saved["round"] == 83 and
            saved["claims"] == CLAIM_IDS and saved["status"] == "PASS")
    fresh = build_audit()
    require(canonical_bytes(saved) == canonical_bytes(fresh))
    return audit_payload(fresh)


def replay(saved):
    require(canonical_bytes(saved) == canonical_bytes(build_audit()))
    return audit_payload(saved)


def main(argv=None):
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--audit", action="store_true")
    parser.add_argument("--verify", action="store_true")
    parser.add_argument("--replay-read-only", action="store_true")
    parser.add_argument("--witness", type=Path, default=WITNESS)
    parser.add_argument("--analyze", type=Path)
    args = parser.parse_args(argv)
    require(sum(bool(value) for value in (args.verify, args.replay_read_only,
                args.analyze is not None)) <= 1)
    if args.verify:
        print(canonical_bytes(verify(read_witness(args.witness))).decode())
    elif args.replay_read_only:
        print(canonical_bytes(replay(read_witness(args.witness))).decode())
    elif args.analyze is not None:
        raw = sys.stdin.buffer.read() if str(args.analyze) == "-" else args.analyze.read_bytes()
        print(canonical_bytes(build_bytes(raw)).decode())
    else:
        print(canonical_bytes(audit_payload(build_audit())).decode())
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
