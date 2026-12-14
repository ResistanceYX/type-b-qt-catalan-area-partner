"""Independent standard-library verifier for branch 01, round 078."""
from __future__ import annotations

import argparse
from fractions import Fraction
import hashlib
import json
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[1]
WITNESS = ROOT / "见证/运输/branch01-composition-visibility.json"
IN_SCHEMA = "typeb.branch01.composition-prefix-view.v1"
OUT_SCHEMA = "typeb.branch01.composition-prefix-view.result.v1"
AUDIT_SCHEMA = "typeb.branch01.composition-visibility.audit.v1"
CLAIMS = ["B01-T196", "B01-T197"]
PREVIOUS_SHA256 = "46ae9068cabd8e5aa55f331ead374f21d27a001cff8f75125c9987c5f8d931a3"
FAMILIES = ("unit", "linear", "binary", "mixed", "exponential_4")
LEVELS = (Fraction(0), Fraction(1, 2), Fraction(1), Fraction(3, 2))
MAX_PREFIX = 3
STALE_MAX_PREFIX = 5


def check(condition, message="verification failed"):
    if not condition:
        raise ValueError(message)


def pairs_without_duplicates(pairs):
    answer = {}
    for key, value in pairs:
        check(key not in answer, "duplicate JSON key")
        answer[key] = value
    return answer


def packed(value):
    return json.dumps(value, ensure_ascii=False, sort_keys=True, separators=(",", ":")).encode()


def digest(value):
    return hashlib.sha256(packed(value)).hexdigest()


def label(path):
    try:
        return str(Path(path).resolve().relative_to(ROOT))
    except ValueError:
        return str(path)


def rational(value, field="rational"):
    check(type(value) is int or type(value) is str, field)
    try:
        return Fraction(value)
    except (ValueError, ZeroDivisionError) as error:
        raise ValueError(field) from error


def normalize(view):
    check(type(view) is dict and set(view) == {"schema", "components", "level"})
    check(view["schema"] == IN_SCHEMA)
    check(type(view["components"]) is list and len(view["components"]) > 0)
    clean = []
    expected_length = None
    for source in view["components"]:
        check(type(source) is dict and set(source) == {"prefix_weights", "active_prefix"})
        weights_raw, bits = source["prefix_weights"], source["active_prefix"]
        check(type(weights_raw) is list and type(bits) is list)
        check(len(weights_raw) == len(bits))
        if expected_length is None:
            expected_length = len(weights_raw)
        check(len(weights_raw) == expected_length, "equal component prefix lengths required")
        weights = []
        for raw in reversed(weights_raw):
            weight = rational(raw, "weight")
            check(weight >= 0)
            weights.insert(0, str(weight))
        check(all(type(bit) is int and bit in (0, 1) for bit in bits))
        clean.append({"prefix_weights": weights, "active_prefix": list(bits)})
    level = rational(view["level"], "level")
    check(level >= 0)
    return {"schema": IN_SCHEMA, "components": clean, "level": str(level)}


def cutoff(n, cost):
    check(type(n) is int and n >= 0 and cost >= 0)
    scaled = n * cost
    return n + (scaled.numerator + scaled.denominator - 1) // scaled.denominator


def certificate(costs, k):
    costs = list(costs)
    check(costs and all(type(cost) is Fraction and cost >= 0 for cost in costs))
    check(type(k) is int and k >= 0)
    p = len(costs)
    total = sum(reversed(costs), Fraction(0))
    t = 1 << k
    q = Fraction(1, t)
    base = total + p * (k + q)
    direction = p * q
    ray = p * (k + 1 + q)
    gap = base + t * direction - ray
    check(gap == total)
    return {
        "component_count": p, "time_exponent": k, "time": str(t),
        "prefix_cost": str(total), "base_cost": str(base),
        "direction_cost": str(direction), "optimal_ray": str(ray), "gap": str(gap),
        "exact_optimal": gap == 0, "time_relative_ratio": str(total / t),
        "value_relative_ratio": str(total / ray), "absolute_error_upper_bound": "infinity",
        "common_time": True, "common_cutoff": True,
    }


def evaluate(view):
    clean = normalize(view)
    components = clean["components"]
    n = len(components[0]["prefix_weights"])
    level = Fraction(clean["level"])
    costs = []
    weight_total = Fraction(0)
    for component in reversed(components):
        weights = list(map(Fraction, component["prefix_weights"]))
        bits = component["active_prefix"]
        cost = sum((weights[index] for index in range(len(weights) - 1, -1, -1)
                    if bits[index] == 1), Fraction(0))
        costs.insert(0, cost)
        weight_total += sum(reversed(weights), Fraction(0))
    total = sum(reversed(costs), Fraction(0))
    k = cutoff(n, total)
    cert = certificate(costs, k)
    if n:
        check(Fraction(cert["time_relative_ratio"]) <= Fraction(1, n))
        check(Fraction(cert["value_relative_ratio"]) <= Fraction(1, len(components) * n))
    level_answer = "nonmember" if total > level else "undetermined"
    exact_answer = "no" if total > 0 else "undetermined"
    return {
        "schema": OUT_SCHEMA, "input": clean,
        "component_costs": list(map(str, costs)),
        "prefix": {
            "component_count": len(components), "length": n,
            "weight_total": str(weight_total), "threshold_lower": str(total),
            "threshold_upper": "infinity", "threshold_upper_is_extended": True,
            "finite_threshold_certified": False, "infinite_threshold_certified": False,
            "tail_information_available": False,
        },
        "synchronized_certificate": cert,
        "visibility": {
            "level": str(level), "absolute_level": level_answer, "exact_sequence": exact_answer,
            "member_certificate_from_prefix_only": False, "yes_certificate_from_prefix_only": False,
            "strict_nonmember_eventually_detectable": True,
            "positive_threshold_eventually_detectable": True,
            "finite_member_eventually_decidable": False,
            "zero_threshold_eventually_decidable_from_prefix_only": False,
            "common_time_transport": True, "independent_cutoffs_reused": False,
        },
        "construction_reads_saved_target": False, "solver_used": False,
    }


def weights_for(family, n):
    if family == "unit":
        return [Fraction(1)] * n
    answer = []
    if family == "linear":
        for _ in range(n):
            answer.append(Fraction(1) if not answer else answer[-1] + 1)
        return answer
    if family == "binary":
        value = Fraction(1)
        for _ in range(n):
            answer.append(value)
            value /= 2
        return answer
    if family == "mixed":
        even = Fraction(1)
        for index in range(1, n + 1):
            if index % 2:
                answer.append(Fraction(1))
            else:
                even = even / 2 if len(answer) > 2 else Fraction(1, 2)
                answer.append(even)
        return answer
    check(family == "exponential_4")
    for _ in range(n):
        answer.append(Fraction(4) if not answer else 4 * answer[-1])
    return answer


def partial_formula(family, n):
    check(n >= 0)
    if family == "unit":
        return Fraction(n)
    if family == "linear":
        return Fraction(n * (n + 1), 2)
    if family == "binary":
        return Fraction(0) if n == 0 else Fraction((1 << n) - 1, 1 << (n - 1))
    if family == "mixed":
        return Fraction((n + 1) // 2 + 1) - Fraction(1, 1 << (n // 2))
    check(family == "exponential_4")
    return Fraction(4) * ((1 << (2 * n)) - 1) / 3


def component(family, n, mask):
    return {"prefix_weights": list(map(str, weights_for(family, n))),
            "active_prefix": [1 if mask & (1 << index) else 0 for index in range(n)]}


def view_for(left, right, n, left_mask, right_mask, level=Fraction(0)):
    return {"schema": IN_SCHEMA,
            "components": [component(left, n, left_mask), component(right, n, right_mask)],
            "level": str(level)}


def census():
    keys = (
        "view_count", "component_count", "prefix_formula_check_count",
        "component_gap_identity_check_count", "composite_gap_identity_check_count",
        "relative_bound_check_count", "permutation_invariance_check_count",
        "level_query_count", "level_soundness_check_count", "level_member",
        "level_nonmember", "level_undetermined", "exact_visibility_yes",
        "exact_visibility_no", "exact_visibility_undetermined", "exact_optimal_certificate_count",
    )
    pair_summaries = []
    rows_by_pair = {}
    for left in reversed(FAMILIES):
        for right in reversed(FAMILIES):
            counts = dict.fromkeys(keys, 0)
            rows = []
            for n in range(MAX_PREFIX, -1, -1):
                for left_gray in range(1 << n):
                    left_mask = left_gray ^ (left_gray >> 1)
                    for right_gray in range(1 << n):
                        right_mask = right_gray ^ (right_gray >> 1)
                        view = view_for(left, right, n, left_mask, right_mask)
                        result = evaluate(view)
                        cert = result["synchronized_certificate"]
                        costs = list(map(Fraction, result["component_costs"]))
                        total = sum(reversed(costs), Fraction(0))
                        k = cert["time_exponent"]
                        t = Fraction(cert["time"])
                        q = 1 / t
                        ray = k + 1 + q
                        for family, source, cost in zip(
                                (left, right), view["components"], costs):
                            weights = list(map(Fraction, source["prefix_weights"]))
                            check(sum(reversed(weights), Fraction(0)) == partial_formula(family, n))
                            counts["prefix_formula_check_count"] += 1
                            check(cost + k + q + t * q - ray == cost)
                            counts["component_gap_identity_check_count"] += 1
                        check(Fraction(cert["gap"]) == total)
                        counts["composite_gap_identity_check_count"] += 1
                        if n:
                            check(Fraction(cert["time_relative_ratio"]) <= Fraction(1, n))
                            counts["relative_bound_check_count"] += 1
                            check(Fraction(cert["value_relative_ratio"]) <= Fraction(1, 2 * n))
                            counts["relative_bound_check_count"] += 1
                        swapped = evaluate(view_for(right, left, n, right_mask, left_mask))
                        check(list(map(Fraction, swapped["component_costs"])) == costs[::-1])
                        check(swapped["synchronized_certificate"] == cert)
                        check(swapped["visibility"] == result["visibility"])
                        counts["permutation_invariance_check_count"] += 1
                        answers = []
                        for level in LEVELS:
                            changed = dict(view)
                            changed["level"] = str(level)
                            answer = evaluate(changed)["visibility"]["absolute_level"]
                            answers.append(answer)
                            counts["level_query_count"] += 1
                            counts["level_" + answer] += 1
                            check((answer == "nonmember") == (total > level))
                            check(answer != "member")
                            counts["level_soundness_check_count"] += 1
                        exact = result["visibility"]["exact_sequence"]
                        counts["exact_visibility_" + exact] += 1
                        check((exact == "no") == (total > 0))
                        counts["exact_optimal_certificate_count"] += int(cert["exact_optimal"])
                        counts["view_count"] += 1
                        counts["component_count"] += 2
                        rows.append({
                            "left_family": left, "right_family": right, "length": n,
                            "left_mask": left_mask, "right_mask": right_mask,
                            "component_costs": result["component_costs"],
                            "total_cost": str(total), "cutoff": k,
                            "time_relative_ratio": cert["time_relative_ratio"],
                            "value_relative_ratio": cert["value_relative_ratio"],
                            "level_answers": answers, "exact_answer": exact,
                        })
            rows.sort(key=lambda row: (row["length"], row["left_mask"], row["right_mask"]))
            rows_by_pair[(left, right)] = rows
            pair_summaries.append({
                "left_family": left, "right_family": right, "counts": counts,
                "rows_sha256": digest(rows),
            })
    order = {family: index for index, family in enumerate(FAMILIES)}
    pair_summaries.sort(key=lambda row: (order[row["left_family"]], order[row["right_family"]]))
    totals = dict.fromkeys(keys, 0)
    for summary in pair_summaries:
        for key in keys:
            totals[key] += summary["counts"][key]
    check(totals["view_count"] == 2125 and totals["component_count"] == 4250)
    check(totals["level_query_count"] == 8500)
    check(totals["level_member"] == 0 and totals["exact_visibility_yes"] == 0)
    check(totals["exact_optimal_certificate_count"] == 100)
    all_rows = [row for left in FAMILIES for right in FAMILIES
                for row in rows_by_pair[(left, right)]]
    totals.update({
        "family_pair_count": len(pair_summaries), "violation_count": 0,
        "per_family_pairs": pair_summaries, "all_rows_sha256": digest(all_rows),
    })
    return totals


def ray(k):
    check(type(k) is int and k >= 0)
    return k + 1 + Fraction(1, 1 << k)


def common_time_gap(cost, k, common):
    check(cost >= 0 and 0 <= k <= common)
    t = 1 << common
    base = cost + k + Fraction(1, 1 << k)
    direction = Fraction(1, 1 << k)
    optimal = ray(common)
    shift = common - k
    gap = (cost + Fraction(1 << shift) - 1 - shift
           + Fraction(1, 1 << k) - Fraction(1, 1 << common))
    check(gap == base + t * direction - optimal)
    return {
        "prefix_cost": str(cost), "cutoff": k, "common_exponent": common,
        "base_cost": str(base), "direction_cost": str(direction),
        "optimal_ray": str(optimal), "gap": str(gap),
    }


def synchronization():
    rows = []
    time_preserved = value_failures = repaired_bounds = gap_checks = 0
    for n in range(1, STALE_MAX_PREFIX + 1):
        zero = Fraction(0)
        exponential = Fraction(4) * ((1 << (2 * n)) - 1) / 3
        first_k = cutoff(n, zero)
        second_k = cutoff(n, exponential)
        common = max(first_k, second_k)
        shift = common - first_k
        scaled = n * exponential
        check(first_k == n and second_k == common)
        check(shift == (scaled.numerator + scaled.denominator - 1) // scaled.denominator)
        first = common_time_gap(zero, first_k, common)
        second = common_time_gap(exponential, second_k, common)
        expected = (Fraction(1 << shift) - 1 - shift
                    + Fraction(1, 1 << n) - Fraction(1, 1 << common))
        check(Fraction(first["gap"]) == expected and Fraction(second["gap"]) == exponential)
        gap_checks += 2
        stale_gap = Fraction(second["gap"]) + Fraction(first["gap"])
        t = Fraction(1 << common)
        optimal = 2 * ray(common)
        time_ratio = stale_gap / t
        value_ratio = stale_gap / optimal
        check(time_ratio <= Fraction(1, n))
        time_preserved += 1
        check(value_ratio > Fraction(1, n))
        value_failures += 1
        repaired = certificate([zero, exponential], common)
        check(Fraction(repaired["gap"]) == exponential)
        check(Fraction(repaired["time_relative_ratio"]) <= Fraction(1, n))
        repaired_bounds += 1
        check(Fraction(repaired["value_relative_ratio"]) <= Fraction(1, 2 * n))
        repaired_bounds += 1
        rows.append({
            "length": n, "first_cost": str(zero), "second_cost": str(exponential),
            "first_independent_cutoff": first_k, "second_independent_cutoff": second_k,
            "common_exponent": common, "shift": shift,
            "first_stale": first, "second_at_own_cutoff": second,
            "stale_gap": str(stale_gap), "stale_time_relative_ratio": str(time_ratio),
            "stale_value_relative_ratio": str(value_ratio), "repaired_certificate": repaired,
        })
    return {
        "sample_count": len(rows), "stale_gap_identity_check_count": gap_checks,
        "stale_time_bound_preserved_count": time_preserved,
        "stale_value_one_over_n_failure_count": value_failures,
        "repaired_relative_bound_check_count": repaired_bounds,
        "symbolic_zero_cost": "0", "symbolic_exponential_cost": "4(4^n-1)/3",
        "symbolic_shift": "ceiling(n*c_2n)",
        "symbolic_stale_first_gap": "2^r-1-r+2^-n-2^-(n+r)",
        "stale_time_limit": "0", "stale_value_limit": "infinity",
        "repaired_value_bound": "1/(2n)", "rows": rows,
    }


def examples():
    views = [
        {"schema": IN_SCHEMA, "level": "0", "components": [
            {"prefix_weights": [], "active_prefix": []},
            {"prefix_weights": [], "active_prefix": []},
        ]},
        {"schema": IN_SCHEMA, "level": "3/2", "components": [
            {"prefix_weights": ["1/2", "2"], "active_prefix": [1, 0]},
            {"prefix_weights": ["1", "1/4"], "active_prefix": [1, 1]},
        ]},
        {"schema": IN_SCHEMA, "level": "1", "components": [
            {"prefix_weights": ["1", "1"], "active_prefix": [0, 1]},
            {"prefix_weights": ["1/2", "1/4"], "active_prefix": [0, 1]},
            {"prefix_weights": ["2", "3"], "active_prefix": [0, 0]},
        ]},
        {"schema": IN_SCHEMA, "level": "0", "components": [
            {"prefix_weights": ["0", "2"], "active_prefix": [1, 0]},
            {"prefix_weights": ["1", "0"], "active_prefix": [0, 1]},
        ]},
    ]
    return list(map(evaluate, views))


def build():
    finite = census()
    sync = synchronization()
    external = examples()
    check(finite["violation_count"] == 0)
    check(sync["stale_value_one_over_n_failure_count"] == STALE_MAX_PREFIX)
    return {
        "schema": AUDIT_SCHEMA, "round": 78, "title": "模型复合与可见性输运",
        "status": "PASS", "claims": CLAIMS,
        "certificate_assumptions": {
            "finite_component_family": True, "component_edge_sets_are_disjoint": True,
            "common_time_certificates": True, "prefixes_are_exact": True,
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
            "prefix_length": "common n", "total_prefix_cost": "c_n=sum_alpha c_alpha,n",
            "common_cutoff": "k_n=n+ceiling(n*c_n)", "common_time": "t_n=2^k_n",
            "base_cost": "c_n+p(k_n+2^-k_n)", "direction_cost": "p*2^-k_n",
            "optimal_ray": "p(k_n+1+2^-k_n)", "gap": "c_n",
            "time_relative_bound": "1/n", "value_relative_bound": "1/(p*n)",
            "extended_threshold": "sum of component thresholds",
            "exact_visible_locus": "all component thresholds are zero",
            "time_and_value_visible_locus": "all target product states",
            "absolute_error_upper_bound_without_tail_information": "infinity in general",
        },
        "finite_composition_census": finite, "synchronization": sync,
        "external_examples": external,
        "construction": {
            "reads_saved_target": False, "solver_used": False,
            "common_cutoff_reads_total_prefix_cost": True, "finite_audit_is_separate": True,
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


def payload(audit):
    finite = audit["finite_composition_census"]
    sync = audit["synchronization"]
    raw = packed(audit)
    return {
        "schema": AUDIT_SCHEMA, "round": 78, "claims": CLAIMS, "status": audit["status"],
        "family_pair_count": finite["family_pair_count"], "view_count": finite["view_count"],
        "component_count": finite["component_count"], "level_query_count": finite["level_query_count"],
        "level_soundness_check_count": finite["level_soundness_check_count"],
        "relative_bound_check_count": finite["relative_bound_check_count"],
        "permutation_invariance_check_count": finite["permutation_invariance_check_count"],
        "level_member": finite["level_member"], "level_nonmember": finite["level_nonmember"],
        "level_undetermined": finite["level_undetermined"],
        "exact_optimal_certificate_count": finite["exact_optimal_certificate_count"],
        "violation_count": finite["violation_count"], "all_rows_sha256": finite["all_rows_sha256"],
        "stale_value_failure_count": sync["stale_value_one_over_n_failure_count"],
        "stale_time_limit": sync["stale_time_limit"], "stale_value_limit": sync["stale_value_limit"],
        "repaired_relative_bound_check_count": sync["repaired_relative_bound_check_count"],
        "construction_reads_saved_target": False, "solver_used": False,
        "previous_witness_sha256": PREVIOUS_SHA256, "witness": label(WITNESS),
        "witness_bytes": len(raw), "witness_sha256": hashlib.sha256(raw).hexdigest(),
    }


def verify(saved):
    check(saved["schema"] == AUDIT_SCHEMA and saved["round"] == 78)
    check(saved["claims"] == CLAIMS and saved["status"] == "PASS")
    finite = saved["finite_composition_census"]
    check(finite["view_count"] == 2125 and finite["component_count"] == 4250)
    check(finite["level_query_count"] == 8500 and finite["level_member"] == 0)
    check(finite["violation_count"] == 0)
    check(saved["synchronization"]["stale_value_one_over_n_failure_count"] == STALE_MAX_PREFIX)
    check(saved["synchronization"]["stale_value_limit"] == "infinity")
    check(not saved["construction"]["reads_saved_target"])
    check(not saved["construction"]["solver_used"])
    check(not saved["certificate_assumptions"]["independent_visibility_sequences_automatically_synchronize"])
    check(packed(saved) == packed(build()), "independent witness mismatch")
    return True


def analyze_bytes(raw):
    try:
        view = json.loads(raw.decode("utf-8"), object_pairs_hook=pairs_without_duplicates)
    except (UnicodeDecodeError, json.JSONDecodeError) as error:
        raise ValueError("invalid JSON input") from error
    return evaluate(view)


def read_witness(path=WITNESS):
    raw = Path(path).read_bytes()
    try:
        saved = json.loads(raw.decode("utf-8"), object_pairs_hook=pairs_without_duplicates)
    except (UnicodeDecodeError, json.JSONDecodeError) as error:
        raise ValueError("invalid witness encoding") from error
    check(packed(saved) == raw, "witness must be canonical")
    return saved


def main(argv=None):
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--audit", action="store_true")
    parser.add_argument("--verify", action="store_true")
    parser.add_argument("--replay", "--replay-read-only", dest="replay", action="store_true")
    parser.add_argument("--witness", type=Path, default=WITNESS)
    parser.add_argument("--analyze", type=Path)
    parser.add_argument("--stdin", action="store_true")
    args = parser.parse_args(argv)
    check(not (args.analyze and args.stdin), "choose one external input")
    if args.analyze or args.stdin:
        use_stdin = args.stdin or str(args.analyze) == "-"
        raw = sys.stdin.buffer.read() if use_stdin else args.analyze.read_bytes()
        print(packed(analyze_bytes(raw)).decode())
        return 0
    if args.verify or args.replay:
        saved = read_witness(args.witness)
        verify(saved)
        print(packed(payload(saved)).decode())
        return 0
    audit = build()
    print(packed(payload(audit)).decode())
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
