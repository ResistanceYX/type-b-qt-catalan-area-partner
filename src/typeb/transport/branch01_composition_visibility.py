"""Branch 01, round 078: finite model composition and synchronized visibility transport."""
from __future__ import annotations

import argparse
from fractions import Fraction
import hashlib
import json
import math
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[3]
WITNESS = ROOT / "见证/运输/branch01-composition-visibility.json"
INPUT_SCHEMA = "typeb.branch01.composition-prefix-view.v1"
OUTPUT_SCHEMA = "typeb.branch01.composition-prefix-view.result.v1"
AUDIT_SCHEMA = "typeb.branch01.composition-visibility.audit.v1"
WITNESS_SCHEMA = AUDIT_SCHEMA
CLAIM_IDS = ["B01-T196", "B01-T197"]
PREVIOUS_WITNESS_SHA256 = "46ae9068cabd8e5aa55f331ead374f21d27a001cff8f75125c9987c5f8d931a3"
FAMILY_NAMES = ("unit", "linear", "binary", "mixed", "exponential_4")
LEVELS = (Fraction(0), Fraction(1, 2), Fraction(1), Fraction(3, 2))
MAX_PREFIX = 3
STALE_MAX_PREFIX = 5


def require(condition, message="invalid input"):
    if not condition:
        raise ValueError(message)


def no_duplicate_pairs(pairs):
    result = {}
    for key, value in pairs:
        require(key not in result, "duplicate JSON key")
        result[key] = value
    return result


def canonical_bytes(value):
    return json.dumps(value, ensure_ascii=False, sort_keys=True, separators=(",", ":")).encode("utf-8")


def path_label(path):
    try:
        return str(Path(path).resolve().relative_to(ROOT))
    except ValueError:
        return str(path)


def exact_rational(value, field):
    require(type(value) is int or type(value) is str, field)
    try:
        answer = Fraction(value)
    except (ValueError, ZeroDivisionError) as exc:
        raise ValueError(field) from exc
    return answer


def normalize_view(view):
    require(type(view) is dict, "view must be an object")
    require(set(view) == {"schema", "components", "level"}, "view fields")
    require(view["schema"] == INPUT_SCHEMA, "input schema")
    require(type(view["components"]) is list and view["components"], "components")
    components = []
    common_length = None
    for component in view["components"]:
        require(type(component) is dict, "component must be an object")
        require(set(component) == {"prefix_weights", "active_prefix"}, "component fields")
        weights_raw = component["prefix_weights"]
        active = component["active_prefix"]
        require(type(weights_raw) is list and type(active) is list, "prefix arrays")
        require(len(weights_raw) == len(active), "prefix length mismatch")
        if common_length is None:
            common_length = len(weights_raw)
        require(len(weights_raw) == common_length, "components must have equal prefix lengths")
        weights = []
        for value in weights_raw:
            weight = exact_rational(value, "weight")
            require(weight >= 0, "weights must be nonnegative")
            weights.append(str(weight))
        require(all(type(bit) is int and bit in (0, 1) for bit in active), "active bits")
        components.append({"prefix_weights": weights, "active_prefix": list(active)})
    level = exact_rational(view["level"], "level")
    require(level >= 0, "level must be nonnegative")
    return {"schema": INPUT_SCHEMA, "components": components, "level": str(level)}


def common_cutoff(length: int, threshold: Fraction) -> int:
    require(type(length) is int and length >= 0)
    require(threshold >= 0)
    return length + math.ceil(length * threshold)


def composition_certificate(component_costs, cutoff: int):
    costs = list(component_costs)
    require(costs and all(type(cost) is Fraction and cost >= 0 for cost in costs))
    require(type(cutoff) is int and cutoff >= 0)
    count = len(costs)
    total = sum(costs, Fraction(0))
    time = 2 ** cutoff
    direction_unit = Fraction(1, time)
    ray_unit = cutoff + 1 + direction_unit
    base = total + count * (cutoff + direction_unit)
    direction = count * direction_unit
    ray = count * ray_unit
    gap = base + time * direction - ray
    require(gap == total)
    return {
        "component_count": count,
        "time_exponent": cutoff,
        "time": str(time),
        "prefix_cost": str(total),
        "base_cost": str(base),
        "direction_cost": str(direction),
        "optimal_ray": str(ray),
        "gap": str(gap),
        "exact_optimal": gap == 0,
        "time_relative_ratio": str(total / time),
        "value_relative_ratio": str(total / ray),
        "absolute_error_upper_bound": "infinity",
        "common_time": True,
        "common_cutoff": True,
    }


def analyze_target(view):
    normalized = normalize_view(view)
    components = normalized["components"]
    level = Fraction(normalized["level"])
    length = len(components[0]["prefix_weights"])
    costs = []
    weight_total = Fraction(0)
    for component in components:
        weights = [Fraction(value) for value in component["prefix_weights"]]
        active = component["active_prefix"]
        weight_total += sum(weights, Fraction(0))
        costs.append(sum((weight for weight, bit in zip(weights, active) if bit), Fraction(0)))
    total = sum(costs, Fraction(0))
    cutoff = common_cutoff(length, total)
    certificate = composition_certificate(costs, cutoff)
    if length:
        require(Fraction(certificate["time_relative_ratio"]) <= Fraction(1, length))
        require(Fraction(certificate["value_relative_ratio"]) <= Fraction(1, len(components) * length))
    level_answer = "nonmember" if total > level else "undetermined"
    exact_answer = "no" if total > 0 else "undetermined"
    return {
        "schema": OUTPUT_SCHEMA,
        "input": normalized,
        "component_costs": [str(cost) for cost in costs],
        "prefix": {
            "component_count": len(components),
            "length": length,
            "weight_total": str(weight_total),
            "threshold_lower": str(total),
            "threshold_upper": "infinity",
            "threshold_upper_is_extended": True,
            "finite_threshold_certified": False,
            "infinite_threshold_certified": False,
            "tail_information_available": False,
        },
        "synchronized_certificate": certificate,
        "visibility": {
            "level": str(level),
            "absolute_level": level_answer,
            "exact_sequence": exact_answer,
            "member_certificate_from_prefix_only": False,
            "yes_certificate_from_prefix_only": False,
            "strict_nonmember_eventually_detectable": True,
            "positive_threshold_eventually_detectable": True,
            "finite_member_eventually_decidable": False,
            "zero_threshold_eventually_decidable_from_prefix_only": False,
            "common_time_transport": True,
            "independent_cutoffs_reused": False,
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
    if family == "binary":
        return Fraction(1, 2 ** (index - 1))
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
    if family == "binary":
        return Fraction(2) - Fraction(2, 2 ** length)
    if family == "mixed":
        return Fraction((length + 1) // 2) + 1 - Fraction(1, 2 ** (length // 2))
    if family == "exponential_4":
        return Fraction(4) * (4 ** length - 1) / 3
    raise ValueError(family)


def family_view(family: str, length: int, mask: int):
    return {
        "prefix_weights": [str(family_weight(family, index)) for index in range(1, length + 1)],
        "active_prefix": [(mask >> index) & 1 for index in range(length)],
    }


def make_view(left_family, right_family, length, left_mask, right_mask, level=Fraction(0)):
    return {
        "schema": INPUT_SCHEMA,
        "components": [family_view(left_family, length, left_mask),
                       family_view(right_family, length, right_mask)],
        "level": str(level),
    }


def finite_composition_census():
    keys = (
        "view_count", "component_count", "prefix_formula_check_count",
        "component_gap_identity_check_count", "composite_gap_identity_check_count",
        "relative_bound_check_count", "permutation_invariance_check_count",
        "level_query_count", "level_soundness_check_count",
        "level_member", "level_nonmember", "level_undetermined",
        "exact_visibility_yes", "exact_visibility_no", "exact_visibility_undetermined",
        "exact_optimal_certificate_count",
    )
    totals = dict.fromkeys(keys, 0)
    pair_summaries = []
    all_rows = []
    for left_family in FAMILY_NAMES:
        for right_family in FAMILY_NAMES:
            counts = dict.fromkeys(keys, 0)
            pair_rows = []
            for length in range(MAX_PREFIX + 1):
                for left_mask in range(2 ** length):
                    for right_mask in range(2 ** length):
                        view = make_view(left_family, right_family, length, left_mask, right_mask)
                        result = analyze_target(view)
                        certificate = result["synchronized_certificate"]
                        costs = [Fraction(value) for value in result["component_costs"]]
                        total = sum(costs, Fraction(0))
                        cutoff = certificate["time_exponent"]
                        time = Fraction(certificate["time"])
                        direction_unit = Fraction(1) / time
                        ray_unit = cutoff + 1 + direction_unit
                        for family, component, cost in zip(
                                (left_family, right_family), view["components"], costs):
                            weights = [Fraction(value) for value in component["prefix_weights"]]
                            require(sum(weights, Fraction(0)) == family_partial_formula(family, length))
                            counts["prefix_formula_check_count"] += 1
                            require(cost + cutoff + direction_unit + time * direction_unit - ray_unit == cost)
                            counts["component_gap_identity_check_count"] += 1
                        require(Fraction(certificate["gap"]) == total)
                        counts["composite_gap_identity_check_count"] += 1
                        if length:
                            require(Fraction(certificate["time_relative_ratio"]) <= Fraction(1, length))
                            counts["relative_bound_check_count"] += 1
                            require(Fraction(certificate["value_relative_ratio"]) <= Fraction(1, 2 * length))
                            counts["relative_bound_check_count"] += 1
                        swapped = analyze_target(make_view(
                            right_family, left_family, length, right_mask, left_mask))
                        require([Fraction(value) for value in swapped["component_costs"]] == list(reversed(costs)))
                        require(swapped["synchronized_certificate"] == certificate)
                        require(swapped["visibility"] == result["visibility"])
                        counts["permutation_invariance_check_count"] += 1
                        level_answers = []
                        for level in LEVELS:
                            leveled = dict(view)
                            leveled["level"] = str(level)
                            answer = analyze_target(leveled)["visibility"]["absolute_level"]
                            level_answers.append(answer)
                            counts["level_query_count"] += 1
                            counts["level_" + answer] += 1
                            require((answer == "nonmember") == (total > level))
                            require(answer != "member")
                            counts["level_soundness_check_count"] += 1
                        exact_answer = result["visibility"]["exact_sequence"]
                        counts["exact_visibility_" + exact_answer] += 1
                        require((exact_answer == "no") == (total > 0))
                        counts["exact_optimal_certificate_count"] += int(certificate["exact_optimal"])
                        counts["view_count"] += 1
                        counts["component_count"] += 2
                        row = {
                            "left_family": left_family, "right_family": right_family,
                            "length": length, "left_mask": left_mask, "right_mask": right_mask,
                            "component_costs": result["component_costs"],
                            "total_cost": str(total), "cutoff": cutoff,
                            "time_relative_ratio": certificate["time_relative_ratio"],
                            "value_relative_ratio": certificate["value_relative_ratio"],
                            "level_answers": level_answers, "exact_answer": exact_answer,
                        }
                        pair_rows.append(row)
                        all_rows.append(row)
            pair_summaries.append({
                "left_family": left_family, "right_family": right_family,
                "counts": counts, "rows_sha256": hashlib.sha256(canonical_bytes(pair_rows)).hexdigest(),
            })
            for key in keys:
                totals[key] += counts[key]
    require(totals["view_count"] == 2125)
    require(totals["component_count"] == 4250)
    require(totals["level_query_count"] == 8500)
    require(totals["level_member"] == 0 and totals["exact_visibility_yes"] == 0)
    require(totals["exact_optimal_certificate_count"] == 100)
    totals.update({
        "family_pair_count": len(pair_summaries),
        "violation_count": 0,
        "per_family_pairs": pair_summaries,
        "all_rows_sha256": hashlib.sha256(canonical_bytes(all_rows)).hexdigest(),
    })
    return totals


def geometric_ray(cutoff: int):
    require(type(cutoff) is int and cutoff >= 0)
    return cutoff + 1 + Fraction(1, 2 ** cutoff)


def evaluate_at_common_time(cost: Fraction, cutoff: int, common_exponent: int):
    require(cost >= 0 and 0 <= cutoff <= common_exponent)
    time = 2 ** common_exponent
    base = cost + cutoff + Fraction(1, 2 ** cutoff)
    direction = Fraction(1, 2 ** cutoff)
    ray = geometric_ray(common_exponent)
    gap = base + time * direction - ray
    return {
        "prefix_cost": str(cost), "cutoff": cutoff, "common_exponent": common_exponent,
        "base_cost": str(base), "direction_cost": str(direction),
        "optimal_ray": str(ray), "gap": str(gap),
    }


def synchronization_certificates():
    rows = []
    stale_time_preserved = 0
    stale_value_failures = 0
    repaired_bounds = 0
    stale_gap_checks = 0
    for length in range(1, STALE_MAX_PREFIX + 1):
        zero = Fraction(0)
        exponential = Fraction(4) * (4 ** length - 1) / 3
        first_cutoff = common_cutoff(length, zero)
        second_cutoff = common_cutoff(length, exponential)
        common_exponent = max(first_cutoff, second_cutoff)
        shift = common_exponent - first_cutoff
        require(first_cutoff == length)
        require(second_cutoff == common_exponent)
        require(shift == math.ceil(length * exponential))
        first = evaluate_at_common_time(zero, first_cutoff, common_exponent)
        second = evaluate_at_common_time(exponential, second_cutoff, common_exponent)
        expected_first = (Fraction(2 ** shift) - 1 - shift
                          + Fraction(1, 2 ** length) - Fraction(1, 2 ** common_exponent))
        require(Fraction(first["gap"]) == expected_first)
        require(Fraction(second["gap"]) == exponential)
        stale_gap_checks += 2
        stale_gap = Fraction(first["gap"]) + Fraction(second["gap"])
        time = Fraction(2 ** common_exponent)
        ray = 2 * geometric_ray(common_exponent)
        stale_time_ratio = stale_gap / time
        stale_value_ratio = stale_gap / ray
        require(stale_time_ratio <= Fraction(1, length))
        stale_time_preserved += 1
        require(stale_value_ratio > Fraction(1, length))
        stale_value_failures += 1
        repaired = composition_certificate([zero, exponential], common_exponent)
        require(Fraction(repaired["gap"]) == exponential)
        require(Fraction(repaired["time_relative_ratio"]) <= Fraction(1, length))
        repaired_bounds += 1
        require(Fraction(repaired["value_relative_ratio"]) <= Fraction(1, 2 * length))
        repaired_bounds += 1
        rows.append({
            "length": length,
            "first_cost": str(zero), "second_cost": str(exponential),
            "first_independent_cutoff": first_cutoff,
            "second_independent_cutoff": second_cutoff,
            "common_exponent": common_exponent, "shift": shift,
            "first_stale": first, "second_at_own_cutoff": second,
            "stale_gap": str(stale_gap),
            "stale_time_relative_ratio": str(stale_time_ratio),
            "stale_value_relative_ratio": str(stale_value_ratio),
            "repaired_certificate": repaired,
        })
    return {
        "sample_count": len(rows),
        "stale_gap_identity_check_count": stale_gap_checks,
        "stale_time_bound_preserved_count": stale_time_preserved,
        "stale_value_one_over_n_failure_count": stale_value_failures,
        "repaired_relative_bound_check_count": repaired_bounds,
        "symbolic_zero_cost": "0",
        "symbolic_exponential_cost": "4(4^n-1)/3",
        "symbolic_shift": "ceiling(n*c_2n)",
        "symbolic_stale_first_gap": "2^r-1-r+2^-n-2^-(n+r)",
        "stale_time_limit": "0",
        "stale_value_limit": "infinity",
        "repaired_value_bound": "1/(2n)",
        "rows": rows,
    }


def external_examples():
    views = [
        {"schema": INPUT_SCHEMA, "level": "0", "components": [
            {"prefix_weights": [], "active_prefix": []},
            {"prefix_weights": [], "active_prefix": []},
        ]},
        {"schema": INPUT_SCHEMA, "level": "3/2", "components": [
            {"prefix_weights": ["1/2", "2"], "active_prefix": [1, 0]},
            {"prefix_weights": ["1", "1/4"], "active_prefix": [1, 1]},
        ]},
        {"schema": INPUT_SCHEMA, "level": "1", "components": [
            {"prefix_weights": ["1", "1"], "active_prefix": [0, 1]},
            {"prefix_weights": ["1/2", "1/4"], "active_prefix": [0, 1]},
            {"prefix_weights": ["2", "3"], "active_prefix": [0, 0]},
        ]},
        {"schema": INPUT_SCHEMA, "level": "0", "components": [
            {"prefix_weights": ["0", "2"], "active_prefix": [1, 0]},
            {"prefix_weights": ["1", "0"], "active_prefix": [0, 1]},
        ]},
    ]
    return [analyze_target(view) for view in views]


def build_audit():
    census = finite_composition_census()
    synchronization = synchronization_certificates()
    examples = external_examples()
    require(census["violation_count"] == 0)
    require(synchronization["stale_value_one_over_n_failure_count"] == STALE_MAX_PREFIX)
    return {
        "schema": AUDIT_SCHEMA,
        "round": 78,
        "title": "模型复合与可见性输运",
        "status": "PASS",
        "claims": CLAIM_IDS,
        "certificate_assumptions": {
            "finite_component_family": True,
            "component_edge_sets_are_disjoint": True,
            "common_time_certificates": True,
            "prefixes_are_exact": True,
            "components_have_equal_prefix_lengths": True,
            "finite_prefix_validates_tail_claim": False,
            "independent_visibility_sequences_automatically_synchronize": False,
        },
        "abstract_composition_laws": {
            "transversals": "cartesian product under disjoint union",
            "base_cost": "sum of component base costs",
            "direction_cost": "sum of component direction costs",
            "optimal_ray_at_common_time": "sum of component optimal ray values",
            "gap_at_common_time": "sum of component gaps",
            "fixed_time_exact_optima": "cartesian product when finite",
            "exact_transport": "sum of eventually zero gaps is eventually zero",
            "absolute_transport": "limsup of sum <= sum of limsups",
            "time_relative_transport": "sum of ratios tends to zero",
            "value_relative_transport": "sum/sum is at most the maximum component ratio for positive denominators",
            "visible_sets_are_unconditionally_product_for_independent_times": False,
        },
        "synchronized_construction": {
            "prefix_length": "common n",
            "total_prefix_cost": "c_n=sum_alpha c_alpha,n",
            "common_cutoff": "k_n=n+ceiling(n*c_n)",
            "common_time": "t_n=2^k_n",
            "base_cost": "c_n+p(k_n+2^-k_n)",
            "direction_cost": "p*2^-k_n",
            "optimal_ray": "p(k_n+1+2^-k_n)",
            "gap": "c_n",
            "time_relative_bound": "1/n",
            "value_relative_bound": "1/(p*n)",
            "extended_threshold": "sum of component thresholds",
            "exact_visible_locus": "all component thresholds are zero",
            "time_and_value_visible_locus": "all target product states",
            "absolute_error_upper_bound_without_tail_information": "infinity in general",
        },
        "finite_composition_census": census,
        "synchronization": synchronization,
        "external_examples": examples,
        "construction": {
            "reads_saved_target": False,
            "solver_used": False,
            "common_cutoff_reads_total_prefix_cost": True,
            "finite_audit_is_separate": True,
        },
        "limits": [
            "Only finite disjoint-union composition is classified here.",
            "Common-time transport is not a theorem that arbitrary independent visibility times synchronize.",
            "The fixed-time product of exact optima is not an unconditional product formula for visible loci.",
            "No uniform absolute-error bound is inferred from prefix-only composite views.",
            "Arbitrary non-marker composition and the second non-marker independent model remain outside this round.",
            "Finite enumeration supplements rather than replaces the general proof.",
        ],
    }


def audit_payload(audit):
    census = audit["finite_composition_census"]
    synchronization = audit["synchronization"]
    raw = canonical_bytes(audit)
    return {
        "schema": AUDIT_SCHEMA,
        "round": 78,
        "claims": CLAIM_IDS,
        "status": audit["status"],
        "family_pair_count": census["family_pair_count"],
        "view_count": census["view_count"],
        "component_count": census["component_count"],
        "level_query_count": census["level_query_count"],
        "level_soundness_check_count": census["level_soundness_check_count"],
        "relative_bound_check_count": census["relative_bound_check_count"],
        "permutation_invariance_check_count": census["permutation_invariance_check_count"],
        "level_member": census["level_member"],
        "level_nonmember": census["level_nonmember"],
        "level_undetermined": census["level_undetermined"],
        "exact_optimal_certificate_count": census["exact_optimal_certificate_count"],
        "violation_count": census["violation_count"],
        "all_rows_sha256": census["all_rows_sha256"],
        "stale_value_failure_count": synchronization["stale_value_one_over_n_failure_count"],
        "stale_time_limit": synchronization["stale_time_limit"],
        "stale_value_limit": synchronization["stale_value_limit"],
        "repaired_relative_bound_check_count": synchronization["repaired_relative_bound_check_count"],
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
    require(saved["round"] == 78)
    require(saved["claims"] == CLAIM_IDS)
    require(saved["status"] == "PASS")
    census = saved["finite_composition_census"]
    require(census["view_count"] == 2125)
    require(census["component_count"] == 4250)
    require(census["level_query_count"] == 8500)
    require(census["level_member"] == 0)
    require(census["violation_count"] == 0)
    require(saved["synchronization"]["stale_value_one_over_n_failure_count"] == STALE_MAX_PREFIX)
    require(saved["synchronization"]["stale_value_limit"] == "infinity")
    require(not saved["construction"]["reads_saved_target"])
    require(not saved["construction"]["solver_used"])
    require(not saved["certificate_assumptions"]["independent_visibility_sequences_automatically_synchronize"])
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
        print(canonical_bytes(analyze_input_bytes(raw)).decode("utf-8"))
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
