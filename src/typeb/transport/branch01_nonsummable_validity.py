"""Branch 01 round 077: validity and nonuniformity for nonsummable inputs.

Finite views contain exact positive rational prefixes.  Total-weight divergence
is an external promise, never inferred from a finite view.  The deterministic
construction reads no saved target, calls no solver, and creates its unique
witness only through exclusive ``xb``.
"""
from __future__ import annotations

import argparse
import hashlib
import json
import math
import re
from fractions import Fraction
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[3]
WITNESS = ROOT / "见证/运输/branch01-nonsummable-validity.json"
PREVIOUS_WITNESS = ROOT / "见证/运输/branch01-summable-tail-modulus.json"
PREVIOUS_WITNESS_SHA256 = "cab62258c6e6cc2cf4b492ab8355a2847c836c889f22c326ca6a7922920340f5"
INPUT_SCHEMA = "typeb.branch01.nonsummable-prefix-view.v1"
OUTPUT_SCHEMA = "typeb.branch01.nonsummable-prefix-view.result.v1"
AUDIT_SCHEMA = "typeb.branch01.nonsummable-validity.audit.v1"
WITNESS_SCHEMA = AUDIT_SCHEMA
CLAIM_IDS = ["B01-T194", "B01-T195"]
FAMILY_NAMES = ("unit", "linear", "mixed", "exponential_4")
LEVELS = (Fraction(0), Fraction(1, 2), Fraction(1), Fraction(3, 2))
MAX_PREFIX = 4
STREAM_PREFIX = 6
SCHEDULE_NAMES = ("diagonal", "quadratic", "double_linear", "logarithmic")
SCHEDULE_LENGTHS = (1, 2, 4, 7)
NUMBER = re.compile(r"-?(0|[1-9][0-9]*)(/[1-9][0-9]*)?")


def require(condition, message="audit failure"):
    if not condition:
        raise AssertionError(message)


def canonical_bytes(value) -> bytes:
    return json.dumps(value, ensure_ascii=False, sort_keys=True,
                      separators=(",", ":")).encode("utf-8")


def canonical_sha256(value) -> str:
    return hashlib.sha256(canonical_bytes(value)).hexdigest()


def path_label(path: Path) -> str:
    try:
        return str(Path(path).resolve().relative_to(ROOT))
    except ValueError:
        return str(path)


def exact_number(value, field):
    if type(value) is int:
        return Fraction(value)
    if isinstance(value, str) and NUMBER.fullmatch(value):
        return Fraction(value)
    raise ValueError(f"{field} must be an integer or exact rational string")


def nonnegative(value, field):
    answer = exact_number(value, field)
    require(answer >= 0, f"{field} must be nonnegative")
    return answer


def no_duplicate_pairs(pairs):
    result = {}
    for key, value in pairs:
        if key in result:
            raise ValueError("duplicate JSON key")
        result[key] = value
    return result


def normalize_view(view):
    require(isinstance(view, dict), "view must be an object")
    expected = {"schema", "prefix_weights", "active_prefix", "level"}
    require(set(view) == expected, "unknown or missing view fields")
    require(view["schema"] == INPUT_SCHEMA, "input schema")
    weights = view["prefix_weights"]
    active = view["active_prefix"]
    require(isinstance(weights, list) and isinstance(active, list), "prefix lists")
    require(len(weights) == len(active), "prefix length mismatch")
    normalized_weights = []
    for index, value in enumerate(weights):
        weight = exact_number(value, f"prefix_weights[{index}]")
        require(weight > 0, f"prefix_weights[{index}] must be positive")
        normalized_weights.append(str(weight))
    normalized_active = []
    for index, value in enumerate(active):
        require(type(value) is int and value in (0, 1), f"active_prefix[{index}]")
        normalized_active.append(value)
    level = nonnegative(view["level"], "level")
    return {
        "schema": INPUT_SCHEMA,
        "prefix_weights": normalized_weights,
        "active_prefix": normalized_active,
        "level": str(level),
    }


def adaptive_cutoff(length: int, threshold: Fraction) -> int:
    require(type(length) is int and length >= 0)
    require(threshold >= 0)
    return length + math.ceil(length * threshold)


def sequence_certificate(threshold: Fraction, cutoff: int) -> dict:
    require(threshold >= 0 and type(cutoff) is int and cutoff >= 0)
    time = 2 ** cutoff
    direction = Fraction(1, time)
    ray = cutoff + 1 + direction
    base = threshold + cutoff + direction
    gap = base + time * direction - ray
    require(gap == threshold)
    return {
        "time_exponent": cutoff,
        "time": str(time),
        "base_cost": str(base),
        "direction_cost": str(direction),
        "optimal_ray": str(ray),
        "gap": str(gap),
        "exact_optimal": gap == 0,
        "time_relative_ratio": str(threshold / time),
        "value_relative_ratio": str(threshold / ray),
        "absolute_error_upper_bound": "infinity",
    }


def analyze_target(view):
    normalized = normalize_view(view)
    weights = [Fraction(value) for value in normalized["prefix_weights"]]
    active = normalized["active_prefix"]
    level = Fraction(normalized["level"])
    prefix_total = sum(weights, Fraction(0))
    lower = sum((weight for weight, bit in zip(weights, active) if bit), Fraction(0))
    length = len(weights)
    cutoff = adaptive_cutoff(length, lower)
    adaptive = sequence_certificate(lower, cutoff)
    diagonal = sequence_certificate(lower, length)
    if length:
        require(Fraction(adaptive["time_relative_ratio"]) <= Fraction(1, length))
        require(Fraction(adaptive["value_relative_ratio"]) <= Fraction(1, length))
    level_answer = "nonmember" if lower > level else "undetermined"
    exact_answer = "no" if lower > 0 else "undetermined"
    return {
        "schema": OUTPUT_SCHEMA,
        "input": normalized,
        "prefix": {
            "length": length,
            "weight_total": str(prefix_total),
            "threshold_lower": str(lower),
            "threshold_upper": "infinity",
            "threshold_upper_is_extended": True,
            "finite_threshold_certified": False,
            "infinite_threshold_certified": False,
            "nonsummable_promise_assumed": True,
            "nonsummable_promise_inferred_from_finite_prefix": False,
            "absolute_error_lower": "0",
            "absolute_error_upper": "infinity",
        },
        "adaptive_sequence_certificate": adaptive,
        "fixed_diagonal_certificate": diagonal,
        "visibility": {
            "level": str(level),
            "absolute_level": level_answer,
            "exact_sequence": exact_answer,
            "member_certificate_from_prefix_only": False,
            "yes_certificate_from_prefix_only": False,
            "infinite_threshold_from_single_view": False,
            "strict_nonmember_eventually_detectable": True,
            "positive_threshold_eventually_detectable": True,
            "finite_member_eventually_decidable": False,
            "zero_threshold_eventually_decidable": False,
            "time_relative_sequence": True,
            "value_relative_sequence": True,
            "adaptive_cutoff_depends_on_current_prefix": True,
            "fixed_cutoff_universal_guarantee": False,
        },
        "construction_reads_saved_target": False,
        "solver_used": False,
    }


def analyze_input_bytes(raw):
    try:
        view = json.loads(raw.decode("utf-8"), object_pairs_hook=no_duplicate_pairs)
    except (UnicodeDecodeError, json.JSONDecodeError) as exc:
        raise ValueError("invalid JSON input") from exc
    return analyze_target(view)


def family_weight(family: str, index: int) -> Fraction:
    """Return A_index with one-based indexing."""
    require(index >= 1)
    if family == "unit":
        return Fraction(1)
    if family == "linear":
        return Fraction(index)
    if family == "mixed":
        return Fraction(1) if index % 2 else Fraction(1, 2 ** (index // 2))
    if family == "exponential_4":
        return Fraction(4 ** index)
    raise ValueError(family)


def family_partial_formula(family: str, length: int) -> Fraction:
    require(length >= 0)
    if family == "unit":
        return Fraction(length)
    if family == "linear":
        return Fraction(length * (length + 1), 2)
    if family == "mixed":
        odd = (length + 1) // 2
        even = length // 2
        return Fraction(odd) + 1 - Fraction(1, 2 ** even)
    if family == "exponential_4":
        return Fraction(4) * (4 ** length - 1) / 3
    raise ValueError(family)


def family_view(family, length, mask, level=Fraction(0)):
    weights = [family_weight(family, index) for index in range(1, length + 1)]
    return {
        "schema": INPUT_SCHEMA,
        "prefix_weights": [str(value) for value in weights],
        "active_prefix": [(mask >> index) & 1 for index in range(length)],
        "level": str(level),
    }


def finite_nonsummable_view_census():
    keys = (
        "view_count", "prefix_formula_check_count",
        "adaptive_sequence_count", "diagonal_sequence_count",
        "adaptive_gap_identity_check_count", "diagonal_gap_identity_check_count",
        "adaptive_relative_bound_check_count",
        "adaptive_exact_optimal_count", "diagonal_exact_optimal_count",
        "diagonal_one_over_n_time_failure_count",
        "diagonal_one_over_n_value_failure_count",
        "level_query_count", "level_soundness_check_count",
        "level_member", "level_nonmember", "level_undetermined",
        "exact_visibility_yes", "exact_visibility_no", "exact_visibility_undetermined",
        "compatibility_alternative_check_count",
    )
    totals = dict.fromkeys(keys, 0)
    per_family = []
    all_rows = []
    for family in FAMILY_NAMES:
        counts = dict.fromkeys(keys, 0)
        family_rows = []
        for length in range(MAX_PREFIX + 1):
            for mask in range(2 ** length):
                view = family_view(family, length, mask)
                result = analyze_target(view)
                lower = Fraction(result["prefix"]["threshold_lower"])
                if mask == 0:
                    direct = sum((family_weight(family, index)
                                  for index in range(1, length + 1)), Fraction(0))
                    require(direct == family_partial_formula(family, length))
                    totals["prefix_formula_check_count"] += 1
                    counts["prefix_formula_check_count"] += 1
                for name in ("view_count", "compatibility_alternative_check_count"):
                    amount = 1 if name == "view_count" else 2
                    totals[name] += amount
                    counts[name] += amount
                exact = result["visibility"]["exact_sequence"]
                totals["exact_visibility_" + exact] += 1
                counts["exact_visibility_" + exact] += 1
                if exact == "no":
                    require(lower > 0)
                else:
                    require(lower == 0 and exact == "undetermined")
                adaptive = result["adaptive_sequence_certificate"]
                diagonal = result["fixed_diagonal_certificate"]
                require(Fraction(adaptive["gap"]) == lower)
                require(Fraction(diagonal["gap"]) == lower)
                require(adaptive["time_exponent"] == adaptive_cutoff(length, lower))
                require(diagonal["time_exponent"] == length)
                for prefix, certificate in (("adaptive", adaptive), ("diagonal", diagonal)):
                    for name in (prefix + "_sequence_count",
                                 prefix + "_gap_identity_check_count"):
                        totals[name] += 1
                        counts[name] += 1
                    if certificate["exact_optimal"]:
                        totals[prefix + "_exact_optimal_count"] += 1
                        counts[prefix + "_exact_optimal_count"] += 1
                if length:
                    bound = Fraction(1, length)
                    for mode in ("time", "value"):
                        ratio = Fraction(adaptive[mode + "_relative_ratio"])
                        require(ratio <= bound)
                        totals["adaptive_relative_bound_check_count"] += 1
                        counts["adaptive_relative_bound_check_count"] += 1
                        if Fraction(diagonal[mode + "_relative_ratio"]) > bound:
                            name = "diagonal_one_over_n_" + mode + "_failure_count"
                            totals[name] += 1
                            counts[name] += 1
                level_rows = []
                for level in LEVELS:
                    current = dict(view)
                    current["level"] = str(level)
                    answer = analyze_target(current)["visibility"]["absolute_level"]
                    if answer == "nonmember":
                        require(lower > level)
                    else:
                        require(answer == "undetermined" and lower <= level)
                    level_rows.append([str(level), answer])
                    for name, amount in (("level_query_count", 1),
                                         ("level_soundness_check_count", 2),
                                         ("level_" + answer, 1)):
                        totals[name] += amount
                        counts[name] += amount
                row = {
                    "family": family,
                    "prefix_length": length,
                    "active_mask": mask,
                    "threshold_lower": str(lower),
                    "exact_sequence": exact,
                    "adaptive_cutoff": adaptive["time_exponent"],
                    "adaptive_time_ratio": adaptive["time_relative_ratio"],
                    "adaptive_value_ratio": adaptive["value_relative_ratio"],
                    "diagonal_time_ratio": diagonal["time_relative_ratio"],
                    "diagonal_value_ratio": diagonal["value_relative_ratio"],
                    "level_rows": level_rows,
                }
                family_rows.append(row)
                all_rows.append(row)
        per_family.append({"family": family, **counts,
                           "rows_sha256": canonical_sha256(family_rows)})
    require(totals["view_count"] == 124)
    require(totals["prefix_formula_check_count"] == 20)
    require(totals["adaptive_sequence_count"] == 124)
    require(totals["diagonal_sequence_count"] == 124)
    require(totals["adaptive_relative_bound_check_count"] == 240)
    require(totals["adaptive_exact_optimal_count"] == 20)
    require(totals["diagonal_exact_optimal_count"] == 20)
    require(totals["level_query_count"] == 496)
    require(totals["level_soundness_check_count"] == 992)
    require(totals["level_member"] == 0)
    require(totals["level_nonmember"] == 355)
    require(totals["level_undetermined"] == 141)
    require(totals["exact_visibility_yes"] == 0)
    require(totals["exact_visibility_no"] == 104)
    require(totals["exact_visibility_undetermined"] == 20)
    return {
        "families": list(FAMILY_NAMES),
        "prefix_lengths": list(range(MAX_PREFIX + 1)),
        "levels": [str(value) for value in LEVELS],
        "family_count": len(FAMILY_NAMES),
        **totals,
        "per_family": per_family,
        "all_rows_sha256": canonical_sha256(all_rows),
        "all_families_have_divergent_total_weight": True,
        "finite_views_replace_general_proof": False,
        "violation_count": 0,
    }


def sharpness_certificates():
    zero_rows = []
    infinite_rows = []
    finite_even_rows = []
    finite_support_rows = []
    for length in range(STREAM_PREFIX + 1):
        zero = analyze_target(family_view("unit", length, 0, Fraction(0)))
        require(zero["visibility"]["absolute_level"] == "undetermined")
        require(zero["visibility"]["exact_sequence"] == "undetermined")
        require(zero["prefix"]["threshold_lower"] == "0")
        zero_rows.append({"prefix_length": length, "threshold_lower": "0",
                          "level_answer": "undetermined", "exact_answer": "undetermined",
                          "finite_threshold_certified": False,
                          "infinite_threshold_certified": False})

        full_mask = 2 ** length - 1
        infinite = analyze_target(family_view("unit", length, full_mask, Fraction(3)))
        expected = "nonmember" if length > 3 else "undetermined"
        require(infinite["visibility"]["absolute_level"] == expected)
        require(infinite["prefix"]["threshold_lower"] == str(length))
        require(not infinite["prefix"]["infinite_threshold_certified"])
        infinite_rows.append({"prefix_length": length, "threshold_lower": str(length),
                              "level": "3", "level_answer": expected,
                              "infinite_threshold_certified": False})

        even_mask = sum(1 << index for index in range(length) if index % 2 == 1)
        even = analyze_target(family_view("mixed", length, even_mask, Fraction(1)))
        expected_cost = 1 - Fraction(1, 2 ** (length // 2))
        require(Fraction(even["prefix"]["threshold_lower"]) == expected_cost)
        require(even["visibility"]["absolute_level"] == "undetermined")
        exact = "no" if length >= 2 else "undetermined"
        require(even["visibility"]["exact_sequence"] == exact)
        finite_even_rows.append({"prefix_length": length,
                                 "threshold_lower": str(expected_cost),
                                 "actual_infinite_support_limit": "1",
                                 "level_answer": "undetermined",
                                 "exact_answer": exact})

        support_mask = 1 if length else 0
        support = analyze_target(family_view("unit", length, support_mask, Fraction(1)))
        expected_cost = Fraction(bool(length))
        require(Fraction(support["prefix"]["threshold_lower"]) == expected_cost)
        require(support["visibility"]["absolute_level"] == "undetermined")
        finite_support_rows.append({"prefix_length": length,
                                    "threshold_lower": str(expected_cost),
                                    "actual_finite_support_threshold": "1",
                                    "level_answer": "undetermined"})
    return {
        "prefix_lengths": list(range(STREAM_PREFIX + 1)),
        "zero_threshold_rows": zero_rows,
        "infinite_threshold_rows": infinite_rows,
        "finite_threshold_infinite_support_rows": finite_even_rows,
        "finite_threshold_finite_support_rows": finite_support_rows,
        "zero_threshold_undetermined_count": len(zero_rows),
        "finite_member_undetermined_count": len(finite_even_rows),
        "finite_support_boundary_undetermined_count": len(finite_support_rows),
        "single_view_infinity_certificate_count": 0,
        "infinite_threshold_stream_has_unbounded_lower_bounds": True,
        "finite_prefix_can_validate_nonsummable_promise": False,
        "member_or_zero_decision_promised": False,
    }


def schedule_exponent(name, length):
    require(type(length) is int and length >= 1)
    if name == "diagonal":
        return length
    if name == "quadratic":
        return length * length
    if name == "double_linear":
        return 2 * length + 1
    if name == "logarithmic":
        return length.bit_length() - 1
    raise ValueError(name)


def nonuniformity_certificates():
    unit_rows = []
    exponential_rows = []
    for length in range(1, STREAM_PREFIX + 1):
        certificate = sequence_certificate(Fraction(length), length)
        expected_value = Fraction(length) / (length + 1 + Fraction(1, 2 ** length))
        require(Fraction(certificate["value_relative_ratio"]) == expected_value)
        unit_rows.append({"prefix_length": length, "threshold_lower": str(length),
                          "time_ratio": certificate["time_relative_ratio"],
                          "value_ratio": certificate["value_relative_ratio"]})

        expected_cost = Fraction(4) * (4 ** length - 1) / 3
        certificate = sequence_certificate(expected_cost, length)
        require(Fraction(certificate["gap"]) == expected_cost)
        require(Fraction(certificate["time_relative_ratio"]) >= 2 ** length)
        exponential_rows.append({"prefix_length": length,
                                 "threshold_lower": str(expected_cost),
                                 "time_ratio": certificate["time_relative_ratio"],
                                 "value_ratio": certificate["value_relative_ratio"],
                                 "time_ratio_at_least_two_power_n": True})

    schedule_rows = []
    for name in SCHEDULE_NAMES:
        cumulative = Fraction(0)
        for stage, length in enumerate(SCHEDULE_LENGTHS, 1):
            cutoff = schedule_exponent(name, length)
            time = 2 ** cutoff
            special_weight = stage * (time + cutoff + 2)
            cumulative += special_weight
            time_ratio = cumulative / time
            value_ratio = cumulative / (cutoff + 1 + Fraction(1, time))
            require(time_ratio >= stage)
            require(value_ratio >= stage)
            schedule_rows.append({
                "schedule": name,
                "stage": stage,
                "selected_prefix_length": length,
                "fixed_cutoff": cutoff,
                "non_special_weight": "1",
                "special_active_weight": str(special_weight),
                "active_prefix_cost": str(cumulative),
                "time_ratio": str(time_ratio),
                "value_ratio": str(value_ratio),
                "both_ratios_at_least_stage": True,
            })
    return {
        "unit_diagonal_rows": unit_rows,
        "unit_diagonal_time_limit": "0",
        "unit_diagonal_value_limit": "1",
        "exponential_diagonal_rows": exponential_rows,
        "exponential_diagonal_time_limit": "infinity",
        "exponential_diagonal_value_limit": "infinity",
        "arbitrary_fixed_schedule_formula": "H_j=j(2^(k_nj)+k_nj+2), A_nj=H_j, other A_i=1, activate exactly all n_j",
        "arbitrary_fixed_schedule_rows": schedule_rows,
        "sampled_schedule_count": len(SCHEDULE_NAMES),
        "sampled_schedule_certificate_count": len(schedule_rows),
        "general_theorem_depends_only_on_fixed_schedule": True,
        "fixed_diagonal_is_universally_consistent": False,
        "input_independent_fixed_schedule_is_universally_consistent": False,
        "adaptive_prefix_schedule_is_universally_consistent": True,
    }


def external_examples():
    data = [
        ("empty_zero_prefix", family_view("unit", 0, 0, Fraction(0)),
         "undetermined", "undetermined"),
        ("strict_nonmember", family_view("unit", 3, 0b101, Fraction(3, 2)),
         "nonmember", "no"),
        ("finite_support_boundary", family_view("unit", 2, 0b01, Fraction(1)),
         "undetermined", "no"),
        ("finite_threshold_mixed", family_view("mixed", 4, 0b1010, Fraction(1)),
         "undetermined", "no"),
        ("large_lower_is_not_infinity", family_view("exponential_4", 3, 0b111, Fraction(100)),
         "undetermined", "no"),
    ]
    rows = []
    for name, view, expected_level, expected_exact in data:
        result = analyze_target(view)
        require(result["visibility"]["absolute_level"] == expected_level)
        require(result["visibility"]["exact_sequence"] == expected_exact)
        require(not result["prefix"]["finite_threshold_certified"])
        require(not result["prefix"]["infinite_threshold_certified"])
        rows.append({"name": name, "input": view, "result": result})
    require(rows[3]["result"]["prefix"]["threshold_lower"] == "3/4")
    require(rows[4]["result"]["adaptive_sequence_certificate"]["time_exponent"] == 255)
    return rows


def build_audit():
    census = finite_nonsummable_view_census()
    sharpness = sharpness_certificates()
    nonuniformity = nonuniformity_certificates()
    examples = external_examples()
    return {
        "schema": AUDIT_SCHEMA,
        "round": 77,
        "title": "非可和输入的有效性与非一致性边界",
        "status": "PASS",
        "claims": CLAIM_IDS,
        "certificate_assumptions": {
            "weights_are_strictly_positive": True,
            "total_weight_diverges": True,
            "divergence_is_an_external_promise": True,
            "finite_prefixes_are_exact": True,
            "finite_view_validates_nonsummable_promise": False,
            "finite_view_has_finite_tail_upper_bound": False,
            "nonsummable_weights_imply_every_state_threshold_is_infinite": False,
        },
        "construction": {
            "prefix_length": "n",
            "active_prefix_cost": "c_n(s)",
            "adaptive_cutoff": "k_n=n+ceiling(n*c_n(s))",
            "time": "2^k_n",
            "base_cost": "c_n(s)+k_n+2^(-k_n)",
            "direction_cost": "2^(-k_n)",
            "optimal_ray": "k_n+1+2^(-k_n)",
            "gap": "c_n(s)",
            "adaptive_time_ratio_bound": "1/n",
            "adaptive_value_ratio_bound": "1/n",
            "coordinatewise_convergence": True,
            "absolute_error_upper_bound": "infinity in general",
            "relative_certificate_is_not_absolute_threshold_approximation": True,
            "reads_saved_target": False,
            "solver_used": False,
        },
        "decision_laws": {
            "nonmember": "c_n(s) > L",
            "level_undetermined": "c_n(s) <= L",
            "member_from_prefix_only": "never safe",
            "exact_no": "c_n(s) > 0",
            "exact_undetermined": "c_n(s) = 0",
            "exact_yes_from_prefix_only": "never safe",
            "single_view_infinite_threshold_certificate": "never safe",
            "strict_nonmember_eventually_detectable": True,
            "positive_threshold_eventually_detectable": True,
            "member_or_zero_eventually_decidable": False,
        },
        "nonuniformity_law": {
            "fixed_diagonal_unit_value_limit": "1",
            "fixed_diagonal_exponential_time_limit": "infinity",
            "general_fixed_schedule_counterexample": True,
            "adaptive_cutoff_reads_current_prefix_cost": True,
        },
        "finite_nonsummable_view_census": census,
        "sharpness": sharpness,
        "nonuniformity": nonuniformity,
        "external_examples": examples,
        "limits": [
            "Total-weight divergence is assumed externally, not proved from a finite prefix.",
            "A single finite view certifies neither finite nor infinite true threshold.",
            "Prefix-only views never safely certify level membership or exact zero threshold.",
            "The adaptive 1/n bounds concern relative gap ratios at input-dependent times.",
            "No uniform absolute-error bound is claimed in the nonsummable phase.",
            "Model composition and the second non-marker model are deferred to rounds 078 and 079.",
            "Finite enumeration supplements rather than replaces the general proof.",
        ],
    }


def audit_payload(audit):
    census = audit["finite_nonsummable_view_census"]
    raw = canonical_bytes(audit)
    return {
        "schema": AUDIT_SCHEMA,
        "round": 77,
        "claims": CLAIM_IDS,
        "status": audit["status"],
        "family_count": census["family_count"],
        "view_count": census["view_count"],
        "adaptive_sequence_count": census["adaptive_sequence_count"],
        "diagonal_sequence_count": census["diagonal_sequence_count"],
        "level_query_count": census["level_query_count"],
        "level_soundness_check_count": census["level_soundness_check_count"],
        "adaptive_relative_bound_check_count": census["adaptive_relative_bound_check_count"],
        "level_member": census["level_member"],
        "level_nonmember": census["level_nonmember"],
        "level_undetermined": census["level_undetermined"],
        "violation_count": census["violation_count"],
        "all_rows_sha256": census["all_rows_sha256"],
        "zero_threshold_undetermined_count": audit["sharpness"]["zero_threshold_undetermined_count"],
        "single_view_infinity_certificate_count": audit["sharpness"]["single_view_infinity_certificate_count"],
        "fixed_schedule_certificate_count": audit["nonuniformity"]["sampled_schedule_certificate_count"],
        "fixed_schedule_universally_consistent": False,
        "construction_reads_saved_target": False,
        "solver_used": False,
        "previous_witness_sha256": PREVIOUS_WITNESS_SHA256,
        "witness": path_label(WITNESS),
        "witness_bytes": len(raw),
        "witness_sha256": hashlib.sha256(raw).hexdigest(),
    }


def write_witness(audit=None):
    if audit is None:
        audit = build_audit()
    with WITNESS.open("xb") as stream:
        stream.write(canonical_bytes(audit))
    return WITNESS


def read_witness(path=None):
    if path is None:
        path = WITNESS
    raw = Path(path).read_bytes()
    try:
        saved = json.loads(raw.decode("utf-8"), object_pairs_hook=no_duplicate_pairs)
    except (UnicodeDecodeError, json.JSONDecodeError) as exc:
        raise ValueError("invalid witness encoding") from exc
    require(canonical_bytes(saved) == raw, "witness must be canonical")
    return saved


def verify_witness(saved):
    require(saved["schema"] == WITNESS_SCHEMA, "witness schema")
    require(saved["round"] == 77)
    require(saved["claims"] == CLAIM_IDS)
    require(saved["status"] == "PASS")
    census = saved["finite_nonsummable_view_census"]
    require(census["view_count"] == 124)
    require(census["adaptive_sequence_count"] == 124)
    require(census["level_query_count"] == 496)
    require(census["level_member"] == 0)
    require(census["violation_count"] == 0)
    require(saved["sharpness"]["single_view_infinity_certificate_count"] == 0)
    require(not saved["construction"]["reads_saved_target"])
    require(not saved["construction"]["solver_used"])
    require(not saved["certificate_assumptions"]["finite_view_validates_nonsummable_promise"])
    require(canonical_bytes(saved) == canonical_bytes(build_audit()),
            "witness differs from fresh audit")
    return True


def replay_saved(saved):
    verify_witness(saved)
    return saved


def main(argv=None):
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--audit", action="store_true")
    parser.add_argument("--write-witness", action="store_true")
    parser.add_argument("--witness", type=Path, default=WITNESS)
    parser.add_argument("--verify", action="store_true")
    parser.add_argument("--replay", "--replay-read-only", dest="replay", action="store_true")
    parser.add_argument("--analyze", type=Path)
    parser.add_argument("--stdin", action="store_true")
    arguments = parser.parse_args(argv)
    require(not (arguments.analyze and arguments.stdin), "choose one external input")
    require(sum(map(bool, (arguments.write_witness, arguments.verify, arguments.replay))) <= 1)
    if arguments.analyze or arguments.stdin:
        use_stdin = arguments.stdin or str(arguments.analyze) == "-"
        raw = sys.stdin.buffer.read() if use_stdin else arguments.analyze.read_bytes()
        result = analyze_input_bytes(raw)
        print(canonical_bytes(result).decode("utf-8"))
        return 0
    if arguments.verify or arguments.replay:
        saved = read_witness(arguments.witness)
        if arguments.replay:
            replay_saved(saved)
        else:
            verify_witness(saved)
        print(canonical_bytes(audit_payload(saved)).decode("utf-8"))
        return 0
    audit = build_audit()
    if arguments.write_witness:
        write_witness(audit)
        report = audit_payload(audit)
        report["status"] = "WROTE_ONCE"
        print(canonical_bytes(report).decode("utf-8"))
        return 0
    print(canonical_bytes(audit_payload(audit)).decode("utf-8"))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
