"""Branch 01 round 076: summable inputs with a certified tail modulus.

Finite views contain exact rational prefixes and an externally certified tail
bound.  The construction is deterministic, reads no saved target, uses no
solver, and creates its unique witness only through exclusive ``xb``.
"""
from __future__ import annotations

import argparse
import hashlib
import json
import re
from fractions import Fraction
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[3]
WITNESS = ROOT / "见证/运输/branch01-summable-tail-modulus.json"
PREVIOUS_WITNESS = ROOT / "见证/运输/branch01-finite-coordinate-sequence.json"
PREVIOUS_WITNESS_SHA256 = "07fe3c69a49e999652281d4546a7a31eba29f8666b3c17c754b20c29dc6d9285"
INPUT_SCHEMA = "typeb.branch01.summable-tail-view.v1"
OUTPUT_SCHEMA = "typeb.branch01.summable-tail-view.result.v1"
# The unique witness is the canonical audit object itself, without a wrapper.
WITNESS_SCHEMA = "typeb.branch01.summable-tail-modulus.audit.v1"
AUDIT_SCHEMA = "typeb.branch01.summable-tail-modulus.audit.v1"
CLAIM_IDS = ["B01-T192", "B01-T193"]
CUTOFFS = (0, 1, 2, 4)
LEVELS = (Fraction(0), Fraction(1, 2), Fraction(1), Fraction(3, 2))
GEOMETRIC_BASES = (2, 3, 4)
MAX_PREFIX = 4
SHARPNESS_PREFIX = 6
NUMBER = re.compile(r"-?(0|[1-9][0-9]*)(/[1-9][0-9]*)?")
FAMILY_NAMES = ("geometric_base_2", "geometric_base_3", "geometric_base_4", "zero_tail")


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
        answer = Fraction(value)
    elif isinstance(value, str) and NUMBER.fullmatch(value):
        answer = Fraction(value)
    else:
        raise ValueError(f"{field} must be an integer or exact rational string")
    return answer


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
    expected = {"schema", "prefix_weights", "active_prefix", "tail_bound",
                "level", "time_exponent"}
    require(set(view) == expected, "unknown or missing view fields")
    require(view["schema"] == INPUT_SCHEMA, "input schema")
    weights = view["prefix_weights"]
    active = view["active_prefix"]
    require(isinstance(weights, list) and isinstance(active, list), "prefix lists")
    require(len(weights) == len(active), "prefix length mismatch")
    normalized_weights = []
    for index, value in enumerate(weights):
        normalized_weights.append(str(nonnegative(value, f"prefix_weights[{index}]")))
    normalized_active = []
    for index, value in enumerate(active):
        require(type(value) is int and value in (0, 1), f"active_prefix[{index}]")
        normalized_active.append(value)
    tail = nonnegative(view["tail_bound"], "tail_bound")
    level = nonnegative(view["level"], "level")
    cutoff = view["time_exponent"]
    require(type(cutoff) is int and cutoff >= 0, "time_exponent")
    return {
        "schema": INPUT_SCHEMA,
        "prefix_weights": normalized_weights,
        "active_prefix": normalized_active,
        "tail_bound": str(tail),
        "level": str(level),
        "time_exponent": cutoff,
    }


def sequence_certificate(threshold, prefix_total, tail_bound, cutoff):
    time = 2 ** cutoff
    direction = Fraction(1, time)
    tail_base = cutoff + direction
    ray = cutoff + 1 + direction
    weight = threshold + tail_base
    gap = weight + time * direction - ray
    require(gap == threshold)
    time_ratio = threshold / time
    value_ratio = threshold / ray
    require(0 <= time_ratio <= prefix_total / time)
    require(0 <= value_ratio <= prefix_total / ray)
    require(ray > 0)
    return {
        "time_exponent": cutoff,
        "time": str(time),
        "base_cost": str(weight),
        "direction_cost": str(direction),
        "optimal_ray": str(ray),
        "gap": str(gap),
        "exact_optimal": gap == 0,
        "threshold_minus_gap_absolute_bound": str(tail_bound),
        "time_relative_ratio": str(time_ratio),
        "value_relative_ratio": str(value_ratio),
        "time_ratio_prefix_bound": str(prefix_total / time),
        "value_ratio_prefix_bound": str(prefix_total / ray),
    }


def analyze_target(view):
    normalized = normalize_view(view)
    weights = [Fraction(value) for value in normalized["prefix_weights"]]
    active = normalized["active_prefix"]
    tail = Fraction(normalized["tail_bound"])
    level = Fraction(normalized["level"])
    cutoff = normalized["time_exponent"]
    prefix_total = sum(weights, Fraction(0))
    lower = sum((weight for weight, bit in zip(weights, active) if bit), Fraction(0))
    upper = lower + tail
    if upper <= level:
        level_answer = "member"
    elif lower > level:
        level_answer = "nonmember"
    else:
        level_answer = "undetermined"
    if lower > 0:
        exact_answer = "no"
    elif tail == 0:
        exact_answer = "yes"
    else:
        exact_answer = "undetermined"
    return {
        "schema": OUTPUT_SCHEMA,
        "input": normalized,
        "prefix": {
            "length": len(weights),
            "weight_total": str(prefix_total),
            "threshold_lower": str(lower),
            "threshold_upper": str(upper),
            "threshold_interval_width": str(tail),
            "tail_bound_certificate_assumed": True,
            "tail_bound_inferred_from_finite_prefix": False,
            "stream_approximation_requires_tail_bounds_tend_to_zero": True,
        },
        "sequence_certificate": sequence_certificate(lower, prefix_total, tail, cutoff),
        "visibility": {
            "level": str(level),
            "absolute_level": level_answer,
            "exact_sequence": exact_answer,
            "time_relative_sequence": True,
            "value_relative_sequence": True,
            "off_boundary_eventually_decidable": True,
            "boundary_decision_promised": False,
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


def geometric_view(base, length, mask, level=Fraction(0), cutoff=0, slack=1):
    weights = [Fraction(1, base ** index) for index in range(length)]
    total = Fraction(base, base - 1)
    tail = total * Fraction(1, base ** length) * slack
    active = [(mask >> index) & 1 for index in range(length)]
    return {
        "schema": INPUT_SCHEMA,
        "prefix_weights": [str(value) for value in weights],
        "active_prefix": active,
        "tail_bound": str(tail),
        "level": str(level),
        "time_exponent": cutoff,
    }


def zero_tail_view(length, mask, level=Fraction(0), cutoff=0):
    return {
        "schema": INPUT_SCHEMA,
        "prefix_weights": ["1"] * length,
        "active_prefix": [(mask >> index) & 1 for index in range(length)],
        "tail_bound": "0",
        "level": str(level),
        "time_exponent": cutoff,
    }


def family_view(family, length, mask, level=Fraction(0), cutoff=0):
    if family.startswith("geometric_base_"):
        return geometric_view(int(family.rsplit("_", 1)[1]), length, mask, level, cutoff)
    require(family == "zero_tail")
    return zero_tail_view(length, mask, level, cutoff)


def finite_tail_view_census():
    per_family = []
    detailed_rows = []
    global_counts = {
        "view_count": 0,
        "sequence_certificate_count": 0,
        "exact_optimal_certificate_count": 0,
        "relative_bound_check_count": 0,
        "level_query_count": 0,
        "level_endpoint_check_count": 0,
        "threshold_endpoint_check_count": 0,
        "exact_visibility_endpoint_check_count": 0,
        "exact_visibility_yes": 0,
        "exact_visibility_no": 0,
        "exact_visibility_undetermined": 0,
        "level_member": 0,
        "level_nonmember": 0,
        "level_undetermined": 0,
    }
    for family in FAMILY_NAMES:
        family_rows = []
        family_counts = {key: 0 for key in global_counts}
        for length in range(MAX_PREFIX + 1):
            for mask in range(2 ** length):
                view = family_view(family, length, mask)
                result = analyze_target(view)
                lower = Fraction(result["prefix"]["threshold_lower"])
                tail = Fraction(result["prefix"]["threshold_interval_width"])
                upper = lower + tail
                require(Fraction(result["prefix"]["threshold_upper"]) == upper)
                require(0 <= lower <= upper)
                global_counts["view_count"] += 1
                family_counts["view_count"] += 1
                global_counts["threshold_endpoint_check_count"] += 2
                family_counts["threshold_endpoint_check_count"] += 2
                exact = result["visibility"]["exact_sequence"]
                global_counts["exact_visibility_" + exact] += 1
                family_counts["exact_visibility_" + exact] += 1
                if exact == "yes":
                    require(lower == 0 and tail == 0 and upper == 0)
                elif exact == "no":
                    require(lower > 0 and upper > 0)
                else:
                    require(lower == 0 and tail > 0 and upper > 0)
                global_counts["exact_visibility_endpoint_check_count"] += 2
                family_counts["exact_visibility_endpoint_check_count"] += 2
                sequence_gaps = []
                for cutoff in CUTOFFS:
                    current = dict(view)
                    current["time_exponent"] = cutoff
                    certificate = analyze_target(current)["sequence_certificate"]
                    require(Fraction(certificate["gap"]) == lower)
                    require(Fraction(certificate["threshold_minus_gap_absolute_bound"]) == tail)
                    sequence_gaps.append(certificate["gap"])
                    global_counts["sequence_certificate_count"] += 1
                    family_counts["sequence_certificate_count"] += 1
                    global_counts["relative_bound_check_count"] += 2
                    family_counts["relative_bound_check_count"] += 2
                    if certificate["exact_optimal"]:
                        global_counts["exact_optimal_certificate_count"] += 1
                        family_counts["exact_optimal_certificate_count"] += 1
                level_rows = []
                for level in LEVELS:
                    current = dict(view)
                    current["level"] = str(level)
                    answer = analyze_target(current)["visibility"]["absolute_level"]
                    global_counts["level_query_count"] += 1
                    family_counts["level_query_count"] += 1
                    global_counts["level_" + answer] += 1
                    family_counts["level_" + answer] += 1
                    lower_member = lower <= level
                    upper_member = upper <= level
                    if answer == "member":
                        require(lower_member and upper_member)
                    elif answer == "nonmember":
                        require(not lower_member and not upper_member)
                    else:
                        require(lower_member and not upper_member)
                        require(lower <= level < upper)
                    level_rows.append([str(level), answer])
                    global_counts["level_endpoint_check_count"] += 2
                    family_counts["level_endpoint_check_count"] += 2
                row = {
                    "family": family,
                    "prefix_length": length,
                    "active_mask": mask,
                    "threshold_lower": str(lower),
                    "threshold_upper": str(upper),
                    "exact_sequence": exact,
                    "sequence_gaps": sequence_gaps,
                    "level_rows": level_rows,
                }
                family_rows.append(row)
                detailed_rows.append(row)
        family_summary = {"family": family, **family_counts,
                          "rows_sha256": canonical_sha256(family_rows)}
        per_family.append(family_summary)
    require(global_counts["view_count"] == 124)
    require(global_counts["sequence_certificate_count"] == 496)
    require(global_counts["exact_optimal_certificate_count"] == 80)
    require(global_counts["relative_bound_check_count"] == 992)
    require(global_counts["level_query_count"] == 496)
    require(global_counts["level_endpoint_check_count"] == 992)
    require(global_counts["threshold_endpoint_check_count"] == 248)
    require(global_counts["exact_visibility_endpoint_check_count"] == 248)
    require(global_counts["exact_visibility_yes"] == 5)
    require(global_counts["exact_visibility_no"] == 104)
    require(global_counts["exact_visibility_undetermined"] == 15)
    return {
        "families": list(FAMILY_NAMES),
        "prefix_lengths": list(range(MAX_PREFIX + 1)),
        "cutoffs": list(CUTOFFS),
        "levels": [str(value) for value in LEVELS],
        "family_count": len(FAMILY_NAMES),
        **global_counts,
        "per_family": per_family,
        "all_rows_sha256": canonical_sha256(detailed_rows),
        "finite_views_replace_general_proof": False,
        "violation_count": 0,
    }


def sharpness_certificates():
    zero_limit = []
    nonzero_detection = []
    boundary = []
    below_boundary = []
    above_boundary = []
    for length in range(SHARPNESS_PREFIX + 1):
        cutoff = min(length, 4)
        zero = analyze_target(geometric_view(2, length, 0, Fraction(0), cutoff))
        require(zero["visibility"]["exact_sequence"] == "undetermined")
        require(zero["prefix"]["threshold_lower"] == "0")
        zero_limit.append({"prefix_length": length, **zero["prefix"],
                           "exact_sequence": "undetermined"})
        positive = analyze_target(geometric_view(2, length, 1, Fraction(0), cutoff))
        expected = "undetermined" if length == 0 else "no"
        require(positive["visibility"]["exact_sequence"] == expected)
        nonzero_detection.append({"prefix_length": length,
                                  "threshold_lower": positive["prefix"]["threshold_lower"],
                                  "exact_sequence": expected})
        at = analyze_target(geometric_view(2, length, 1, Fraction(1), cutoff))
        require(at["visibility"]["absolute_level"] == "undetermined")
        boundary.append({"prefix_length": length,
                         "threshold_interval": [at["prefix"]["threshold_lower"],
                                                at["prefix"]["threshold_upper"]],
                         "answer": "undetermined"})
        below = analyze_target(geometric_view(2, length, 1, Fraction(3, 2), cutoff))
        expected = "undetermined" if length < 2 else "member"
        require(below["visibility"]["absolute_level"] == expected)
        below_boundary.append({"prefix_length": length, "answer": expected})
        above = analyze_target(geometric_view(2, length, 1, Fraction(1, 2), cutoff))
        expected = "undetermined" if length == 0 else "nonmember"
        require(above["visibility"]["absolute_level"] == expected)
        above_boundary.append({"prefix_length": length, "answer": expected})
    no_modulus = []
    for mass in (Fraction(1), Fraction(5), Fraction(25)):
        view = {
            "schema": INPUT_SCHEMA, "prefix_weights": [], "active_prefix": [],
            "tail_bound": str(mass), "level": "0", "time_exponent": 0,
        }
        result = analyze_target(view)
        require(result["prefix"]["threshold_lower"] == "0")
        require(Fraction(result["prefix"]["threshold_upper"]) == mass)
        require(result["visibility"]["exact_sequence"] == "undetermined")
        no_modulus.append({
            "empty_prefix": True,
            "inactive_tail_state_threshold": "0",
            "active_tail_state_threshold": str(mass),
            "both_states_summable": True,
            "tail_bound_used_for_illustration": str(mass),
        })
    return {
        "geometric_base": 2,
        "prefix_lengths": list(range(SHARPNESS_PREFIX + 1)),
        "zero_limit_rows": zero_limit,
        "nonzero_detection_rows": nonzero_detection,
        "boundary_rows": boundary,
        "below_boundary_rows": below_boundary,
        "above_boundary_rows": above_boundary,
        "zero_limit_undetermined_count": len(zero_limit),
        "boundary_undetermined_count": len(boundary),
        "no_tail_modulus_rows": no_modulus,
        "unbounded_error_without_tail_modulus": True,
        "zero_threshold_decision_promised": False,
        "boundary_decision_promised": False,
        "finite_prefix_can_certify_infinite_tail_bound": False,
    }


def external_examples():
    examples = [
        ("boundary", geometric_view(2, 3, 0b101, Fraction(5, 4), 2), "undetermined"),
        ("member", geometric_view(2, 3, 0b101, Fraction(3, 2), 2), "member"),
        ("nonmember", geometric_view(2, 3, 0b101, Fraction(1), 2), "nonmember"),
        ("zero_tail", zero_tail_view(2, 0, Fraction(0), 4), "member"),
        ("zero_tail_positive", zero_tail_view(2, 0b10, Fraction(1, 2), 4), "nonmember"),
        ("slack_tail", geometric_view(3, 2, 0, Fraction(1, 4), 1, slack=2), "undetermined"),
    ]
    rows = []
    for name, view, expected in examples:
        result = analyze_target(view)
        require(result["visibility"]["absolute_level"] == expected)
        rows.append({"name": name, "input": view, "result": result})
    require(rows[3]["result"]["visibility"]["exact_sequence"] == "yes")
    require(rows[4]["result"]["visibility"]["exact_sequence"] == "no")
    require(rows[5]["result"]["prefix"]["threshold_interval_width"] == "1/3")
    return rows


def build_audit():
    census = finite_tail_view_census()
    sharpness = sharpness_certificates()
    examples = external_examples()
    return {
        "schema": AUDIT_SCHEMA,
        "round": 76,
        "title": "带已知尾界模的可和输入",
        "status": "PASS",
        "claims": CLAIM_IDS,
        "certificate_assumptions": {
            "weights_are_nonnegative_and_summable": True,
            "finite_prefixes_are_exact": True,
            "certified_tail_bound_inequality": "sum_{i>n} A_i <= R_n",
            "vanishing_modulus_for_stream": "R_n decreases to 0",
            "single_view_uses_only_tail_inequality": True,
            "finite_view_validates_infinite_tail_certificate": False,
        },
        "construction": {
            "prefix_length": "n",
            "geometric_cutoff": "k",
            "time": "2^k",
            "active_prefix_cost": "c_n(s)",
            "base_cost": "c_n(s)+k+2^{-k}",
            "direction_cost": "2^{-k}",
            "optimal_ray": "k+1+2^{-k}",
            "gap": "c_n(s)",
            "threshold_bracket": "c_n(s) <= c(s) <= c_n(s)+R_n",
            "absolute_error": "0 <= c(s)-d_{2^k}(S_{n,k}) <= R_n",
            "prefix_and_cutoff_decoupled": True,
            "diagonal_time_ratio_bound": "prefix_weight_total/2^k",
            "diagonal_value_ratio_bound": "prefix_weight_total/(k+1+2^{-k})",
            "coordinatewise_convergence": True,
            "reads_saved_target": False,
            "solver_used": False,
        },
        "decision_laws": {
            "member": "c_n(s)+R_n <= L",
            "nonmember": "c_n(s) > L",
            "undetermined": "c_n(s) <= L < c_n(s)+R_n",
            "exact_no": "c_n(s) > 0",
            "exact_yes": "c_n(s) = R_n = 0",
            "exact_undetermined": "c_n(s) = 0 < R_n",
            "off_boundary_eventual_decision": True,
            "zero_and_boundary_decision_promised": False,
        },
        "finite_tail_view_census": census,
        "sharpness": sharpness,
        "external_examples": examples,
        "limits": [
            "The external tail certificate is assumed, not proved from a finite prefix.",
            "Off-boundary level queries eventually stabilize; boundary queries need not.",
            "Time-relative and value-relative claims are ordinary-sequence claims.",
            "Nonsummable inputs and nonuniformity are deferred to round 077.",
            "Finite enumeration supplements rather than replaces the general proof.",
        ],
    }


def audit_payload(audit):
    census = audit["finite_tail_view_census"]
    raw = canonical_bytes(audit)
    return {
        "schema": AUDIT_SCHEMA,
        "round": 76,
        "claims": CLAIM_IDS,
        "status": audit["status"],
        "family_count": census["family_count"],
        "view_count": census["view_count"],
        "sequence_certificate_count": census["sequence_certificate_count"],
        "level_query_count": census["level_query_count"],
        "level_endpoint_check_count": census["level_endpoint_check_count"],
        "exact_visibility_endpoint_check_count": census["exact_visibility_endpoint_check_count"],
        "relative_bound_check_count": census["relative_bound_check_count"],
        "violation_count": census["violation_count"],
        "all_rows_sha256": census["all_rows_sha256"],
        "zero_limit_undetermined_count": audit["sharpness"]["zero_limit_undetermined_count"],
        "boundary_undetermined_count": audit["sharpness"]["boundary_undetermined_count"],
        "unbounded_error_without_tail_modulus": audit["sharpness"]["unbounded_error_without_tail_modulus"],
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
    path = Path(path)
    raw = path.read_bytes()
    try:
        saved = json.loads(raw.decode("utf-8"), object_pairs_hook=no_duplicate_pairs)
    except (UnicodeDecodeError, json.JSONDecodeError) as exc:
        raise ValueError("invalid witness encoding") from exc
    require(canonical_bytes(saved) == raw, "witness must be canonical")
    return saved


def verify_witness(saved):
    require(saved["schema"] == WITNESS_SCHEMA, "witness schema")
    require(saved["round"] == 76)
    require(saved["claims"] == CLAIM_IDS)
    require(saved["status"] == "PASS")
    census = saved["finite_tail_view_census"]
    require(census["view_count"] == 124)
    require(census["sequence_certificate_count"] == 496)
    require(census["level_query_count"] == 496)
    require(census["violation_count"] == 0)
    require(saved["sharpness"]["unbounded_error_without_tail_modulus"])
    require(not saved["construction"]["reads_saved_target"])
    require(not saved["construction"]["solver_used"])
    require(not saved["certificate_assumptions"]["finite_view_validates_infinite_tail_certificate"])
    require(canonical_bytes(saved) == canonical_bytes(build_audit()), "witness differs from fresh audit")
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
