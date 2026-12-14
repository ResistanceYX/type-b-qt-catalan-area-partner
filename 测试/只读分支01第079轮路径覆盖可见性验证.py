"""Independent standard-library verifier for branch 01, round 079."""
from __future__ import annotations

import argparse
from fractions import Fraction
import hashlib
import json
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[1]
WITNESS = ROOT / "见证/运输/branch01-path-cover-visibility.json"
IN_SCHEMA = "typeb.branch01.path-cover-prefix-view.v1"
OUT_SCHEMA = "typeb.branch01.path-cover-prefix-view.result.v1"
AUDIT_SCHEMA = "typeb.branch01.path-cover-visibility.audit.v1"
CLAIMS = ["B01-T198", "B01-T199"]
PREVIOUS_SHA256 = "65387189390cd08e6346a4fd262a593f8dd9bd58920eb18e5febf6d83cc98aae"
SHARED = ("zero", "geometric_half", "geometric_quarter")
INCREMENTS = ("unit", "linear", "summable_half", "mixed", "exponential_4")
LEVELS = (Fraction(0), Fraction(1, 2), Fraction(1), Fraction(3, 2))
MAX_PREFIX = 4
MIXED_MAX_PREFIX = 4
COVER_COUNTS = (1, 3, 8, 21, 55)
STATES = ((1, 0), (0, 1), (1, 1))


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
    fields = {"schema", "shared_prefix", "increment_prefix", "a_prefix", "b_prefix", "level"}
    check(type(view) is dict and set(view) == fields)
    check(view["schema"] == IN_SCHEMA)
    for name in fields - {"schema", "level"}:
        check(type(view[name]) is list)
    n = len(view["a_prefix"])
    check(all(len(view[name]) == n for name in fields - {"schema", "level"}))
    a = view["a_prefix"]
    b = view["b_prefix"]
    check(all(type(bit) is int and bit in (0, 1) for bit in a + b))
    for index in range(n - 1, -1, -1):
        check(a[index] == 1 or b[index] == 1, "uncovered internal edge")
        if index < n - 1:
            check(b[index] == 1 or a[index + 1] == 1, "uncovered boundary")
    shared = []
    increments = []
    for raw in reversed(view["shared_prefix"]):
        value = rational(raw, "shared weight")
        check(value >= 0)
        shared.insert(0, str(value))
    for raw in reversed(view["increment_prefix"]):
        value = rational(raw, "increment weight")
        check(value >= 0)
        increments.insert(0, str(value))
    level = rational(view["level"], "level")
    check(level >= 0)
    return {
        "schema": IN_SCHEMA, "shared_prefix": shared, "increment_prefix": increments,
        "a_prefix": list(a), "b_prefix": list(b), "level": str(level),
    }


def gap_for(c, d, a, b):
    check(type(c) is Fraction and type(d) is Fraction and c >= 0 and d >= 0)
    check(type(a) is int and type(b) is int and a in (0, 1) and b in (0, 1))
    check(a + b > 0)
    if b == 0:
        return Fraction(0)
    return c + d if a == 1 else d


def cutoff(n, cost):
    check(type(n) is int and n >= 0 and type(cost) is Fraction and cost >= 0)
    scaled = n * cost
    return n + (scaled.numerator + scaled.denominator - 1) // scaled.denominator


def path_cert(cost, k):
    check(type(cost) is Fraction and cost >= 0 and type(k) is int and k >= 0)
    t = 1 << k
    q = Fraction(1, t)
    base = cost + k + q
    ray = k + 1 + q
    check(base + t * q - ray == cost)
    return {
        "time_exponent": k, "time": str(t), "prefix_cost": str(cost),
        "base_cost_offset": str(base), "direction_cost": str(q),
        "optimal_ray_offset": str(ray), "gap": str(cost), "exact_optimal": cost == 0,
        "time_relative_ratio": str(cost / t),
        "value_relative_upper_bound": str(cost / ray),
        "common_time": True, "common_cutoff": True,
    }


def evaluate(view):
    clean = normalize(view)
    c = list(map(Fraction, clean["shared_prefix"]))
    d = list(map(Fraction, clean["increment_prefix"]))
    a = clean["a_prefix"]
    b = clean["b_prefix"]
    n = len(c)
    gaps = []
    for index in range(n - 1, -1, -1):
        gaps.insert(0, gap_for(c[index], d[index], a[index], b[index]))
    total = sum(reversed(gaps), Fraction(0))
    k = cutoff(n, total)
    cert = path_cert(total, k)
    if n:
        check(Fraction(cert["time_relative_ratio"]) <= Fraction(1, n))
        check(Fraction(cert["value_relative_upper_bound"]) <= Fraction(1, n))
    level = Fraction(clean["level"])
    level_answer = "nonmember" if total > level else "undetermined"
    exact_answer = "no" if total > 0 else "undetermined"
    return {
        "schema": OUT_SCHEMA, "input": clean, "local_gaps": list(map(str, gaps)),
        "prefix": {
            "length": n,
            "shared_prefix_sum": str(sum(reversed(c), Fraction(0))),
            "increment_prefix_sum": str(sum(reversed(d), Fraction(0))),
            "threshold_lower": str(total), "threshold_upper": "infinity",
            "threshold_upper_is_extended": True, "full_shared_sum_numeric": False,
            "full_shared_summability": "external_promise",
            "finite_threshold_certified": False, "infinite_threshold_certified": False,
            "tail_information_available": False, "baseline_extension_threshold": str(total),
            "positive_future_gap_can_force_infinite_threshold": True,
        },
        "path_certificate": cert,
        "visibility": {
            "level": str(level), "absolute_level": level_answer,
            "exact_sequence": exact_answer, "member_certificate_from_prefix_only": False,
            "yes_certificate_from_prefix_only": False,
            "strict_nonmember_eventually_detectable": True,
            "positive_threshold_eventually_detectable": True,
            "finite_member_eventually_decidable": False,
            "zero_threshold_eventually_decidable_from_prefix_only": False,
            "baseline_extension_preserves_prefix_cost": True,
            "future_blocks_can_add_arbitrary_cost": True,
        },
        "construction_reads_saved_target": False, "solver_used": False,
    }


def branch(sequence):
    check(all(type(bit) is int and bit in (0, 1) for bit in sequence))
    a = [1] * len(sequence)
    for index in range(len(sequence) - 1, 0, -1):
        if sequence[index - 1] == sequence[index] == 1:
            a[index] = 0
    return a, list(sequence)


def branch_view(shared, increments, sequence, level=Fraction(0)):
    check(len(shared) == len(increments) == len(sequence))
    a, b = branch(sequence)
    return {
        "schema": IN_SCHEMA, "shared_prefix": list(map(str, shared)),
        "increment_prefix": list(map(str, increments)), "a_prefix": a,
        "b_prefix": b, "level": str(level),
    }


def mixed_cert(costs, k, baseline):
    costs = list(costs)
    check(costs and all(type(value) is Fraction and value >= 0 for value in costs))
    check(type(k) is int and k >= 0 and type(baseline) is Fraction and baseline >= 0)
    p = len(costs)
    total = sum(reversed(costs), Fraction(0))
    t = 1 << k
    q = Fraction(1, t)
    base_offset = total + p * (k + q)
    ray_offset = p * (k + 1 + q)
    base = baseline + base_offset
    ray = baseline + ray_offset
    direction = p * q
    check(base + t * direction - ray == total)
    return {
        "component_count": p, "baseline_sum": str(baseline),
        "time_exponent": k, "time": str(t), "prefix_cost": str(total),
        "base_cost_offset": str(base_offset), "base_cost": str(base),
        "direction_cost": str(direction), "optimal_ray_offset": str(ray_offset),
        "optimal_ray": str(ray), "gap": str(total), "exact_optimal": total == 0,
        "time_relative_ratio": str(total / t),
        "value_relative_ratio": str(total / ray),
        "common_time": True, "common_cutoff": True,
    }


def weights_for(family, n):
    check(type(n) is int and n >= 0)
    if family == "zero":
        return [Fraction(0)] * n
    if family == "unit":
        return [Fraction(1)] * n
    answer = []
    if family == "linear":
        for _ in range(n):
            answer.append(Fraction(1) if not answer else answer[-1] + 1)
        return answer
    if family in ("geometric_half", "summable_half"):
        value = Fraction(1, 2)
        for _ in range(n):
            answer.append(value)
            value /= 2
        return answer
    if family == "geometric_quarter":
        value = Fraction(1, 4)
        for _ in range(n):
            answer.append(value)
            value /= 4
        return answer
    if family == "mixed":
        even = Fraction(1)
        for index in range(1, n + 1):
            if index % 2:
                answer.append(Fraction(1))
            else:
                even = Fraction(1, 2) if index == 2 else even / 2
                answer.append(even)
        return answer
    check(family == "exponential_4")
    value = Fraction(4)
    for _ in range(n):
        answer.append(value)
        value *= 4
    return answer


def partial_formula(family, n):
    check(n >= 0)
    if family == "zero":
        return Fraction(0)
    if family in ("geometric_half", "summable_half"):
        return Fraction((1 << n) - 1, 1 << n)
    if family == "geometric_quarter":
        return Fraction((1 << (2 * n)) - 1, 3 * (1 << (2 * n)))
    if family == "unit":
        return Fraction(n)
    if family == "linear":
        return Fraction(n * (n + 1), 2)
    if family == "mixed":
        return Fraction((n + 1) // 2 + 1) - Fraction(1, 1 << (n // 2))
    check(family == "exponential_4")
    return Fraction(4) * ((1 << (2 * n)) - 1) / 3


def covers(n):
    """Generate covers from right to left; return (states, base-three code)."""
    check(type(n) is int and n >= 0)
    current = [([], 0)]
    for position in range(n - 1, -1, -1):
        following = current
        current = []
        for suffix, suffix_code in following:
            for state in (2, 0, 1):
                a, b = STATES[state]
                if suffix:
                    next_a, _ = STATES[suffix[0]]
                    if not (b or next_a):
                        continue
                current.append(([state] + suffix, suffix_code + state * 3 ** position))
    check(len(current) == COVER_COUNTS[n])
    return current


def view_for(shared_family, increment_family, n, states, code, level=Fraction(0)):
    a = [STATES[state][0] for state in states]
    b = [STATES[state][1] for state in states]
    return {
        "schema": IN_SCHEMA, "shared_prefix": list(map(str, weights_for(shared_family, n))),
        "increment_prefix": list(map(str, weights_for(increment_family, n))),
        "a_prefix": a, "b_prefix": b, "level": str(level),
    }


def census():
    keys = (
        "view_count", "nonempty_view_count", "weight_prefix_formula_check_count",
        "local_gap_identity_check_count", "path_gap_identity_check_count",
        "relative_bound_check_count", "baseline_extension_check_count",
        "level_query_count", "level_soundness_check_count", "level_member",
        "level_nonmember", "level_undetermined", "exact_visibility_yes",
        "exact_visibility_no", "exact_visibility_undetermined",
        "exact_optimal_certificate_count",
    )
    pair_summaries = []
    rows_by_pair = {}
    for shared_family in reversed(SHARED):
        for increment_family in reversed(INCREMENTS):
            counts = dict.fromkeys(keys, 0)
            rows = []
            for n in range(MAX_PREFIX, -1, -1):
                generated = list(reversed(covers(n)))
                for states, code in generated:
                    view = view_for(shared_family, increment_family, n, states, code)
                    result = evaluate(view)
                    cert = result["path_certificate"]
                    gaps = list(map(Fraction, result["local_gaps"]))
                    total = sum(reversed(gaps), Fraction(0))
                    c = list(map(Fraction, view["shared_prefix"]))
                    d = list(map(Fraction, view["increment_prefix"]))
                    a = view["a_prefix"]
                    b = view["b_prefix"]
                    check(sum(reversed(c), Fraction(0)) == partial_formula(shared_family, n))
                    check(sum(reversed(d), Fraction(0)) == partial_formula(increment_family, n))
                    counts["weight_prefix_formula_check_count"] += 2
                    direct = Fraction(0)
                    for index in range(n - 1, -1, -1):
                        direct += c[index] * (a[index] - 1) + (c[index] + d[index]) * b[index]
                    check(direct == total)
                    counts["local_gap_identity_check_count"] += 1
                    check(Fraction(cert["gap"]) == total)
                    counts["path_gap_identity_check_count"] += 1
                    if n:
                        check(Fraction(cert["time_relative_ratio"]) <= Fraction(1, n))
                        counts["relative_bound_check_count"] += 1
                        check(Fraction(cert["value_relative_upper_bound"]) <= Fraction(1, n))
                        counts["relative_bound_check_count"] += 1
                    extended = {
                        "schema": IN_SCHEMA,
                        "shared_prefix": view["shared_prefix"] + list(map(
                            str, weights_for(shared_family, n + 2)[n:])),
                        "increment_prefix": view["increment_prefix"] + list(map(
                            str, weights_for(increment_family, n + 2)[n:])),
                        "a_prefix": a + [1, 1], "b_prefix": b + [0, 0], "level": "0",
                    }
                    check(evaluate(extended)["prefix"]["threshold_lower"] == str(total))
                    counts["baseline_extension_check_count"] += 1
                    answers = []
                    for level in reversed(LEVELS):
                        changed = dict(view)
                        changed["level"] = str(level)
                        answer = evaluate(changed)["visibility"]["absolute_level"]
                        answers.insert(0, answer)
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
                    counts["nonempty_view_count"] += int(n > 0)
                    rows.append({
                        "shared_family": shared_family, "increment_family": increment_family,
                        "length": n, "cover_code": code, "a_prefix": a, "b_prefix": b,
                        "local_gaps": result["local_gaps"], "total_cost": str(total),
                        "cutoff": cert["time_exponent"],
                        "time_relative_ratio": cert["time_relative_ratio"],
                        "value_relative_upper_bound": cert["value_relative_upper_bound"],
                        "level_answers": answers, "exact_answer": exact,
                    })
            rows.sort(key=lambda row: (row["length"], row["cover_code"]))
            rows_by_pair[(shared_family, increment_family)] = rows
            pair_summaries.append({
                "shared_family": shared_family, "increment_family": increment_family,
                "counts": counts, "rows_sha256": digest(rows),
            })
    shared_order = {family: index for index, family in enumerate(SHARED)}
    increment_order = {family: index for index, family in enumerate(INCREMENTS)}
    pair_summaries.sort(key=lambda row: (
        shared_order[row["shared_family"]], increment_order[row["increment_family"]]))
    totals = dict.fromkeys(keys, 0)
    for summary in pair_summaries:
        for key in keys:
            totals[key] += summary["counts"][key]
    check(totals["view_count"] == 1320 and totals["nonempty_view_count"] == 1305)
    check(totals["level_query_count"] == 5280)
    check(totals["relative_bound_check_count"] == 2610)
    check(totals["level_member"] == 0 and totals["exact_visibility_yes"] == 0)
    all_rows = [row for shared_family in SHARED for increment_family in INCREMENTS
                for row in rows_by_pair[(shared_family, increment_family)]]
    totals.update({
        "family_pair_count": len(pair_summaries),
        "distinct_cover_prefix_count": sum(COVER_COUNTS),
        "cover_counts_by_length": list(COVER_COUNTS), "violation_count": 0,
        "per_family_pairs": pair_summaries, "all_rows_sha256": digest(all_rows),
    })
    return totals


def binary_census():
    keys = ("view_count", "cover_validity_check_count", "cost_formula_check_count")
    pair_summaries = []
    rows_by_pair = {}
    for shared_family in reversed(SHARED):
        for increment_family in reversed(INCREMENTS):
            counts = dict.fromkeys(keys, 0)
            rows = []
            for n in range(MAX_PREFIX, -1, -1):
                for gray in range(1 << n):
                    sequence_code = gray ^ (gray >> 1)
                    sequence = [(sequence_code >> index) & 1 for index in range(n)]
                    c = weights_for(shared_family, n)
                    d = weights_for(increment_family, n)
                    result = evaluate(branch_view(c, d, sequence))
                    formula = Fraction(0)
                    run_starts = []
                    for index in range(n - 1, -1, -1):
                        if sequence[index]:
                            previous = sequence[index - 1] if index else 0
                            formula += d[index] + (1 - previous) * c[index]
                            if not previous:
                                run_starts.insert(0, index + 1)
                    check(result["prefix"]["threshold_lower"] == str(formula))
                    counts["cost_formula_check_count"] += 1
                    a, b = branch(sequence)
                    for index in range(n - 1, -1, -1):
                        check(a[index] or b[index])
                        if index + 1 < n:
                            check(b[index] or a[index + 1])
                    counts["cover_validity_check_count"] += 1
                    counts["view_count"] += 1
                    rows.append({
                        "shared_family": shared_family, "increment_family": increment_family,
                        "length": n, "sequence_code": sequence_code,
                        "sequence": "".join(map(str, sequence)),
                        "a_prefix": a, "b_prefix": b, "run_starts": run_starts,
                        "total_cost": str(formula),
                    })
            rows.sort(key=lambda row: (row["length"], row["sequence_code"]))
            rows_by_pair[(shared_family, increment_family)] = rows
            pair_summaries.append({
                "shared_family": shared_family, "increment_family": increment_family,
                "counts": counts, "rows_sha256": digest(rows),
            })
    shared_order = {family: index for index, family in enumerate(SHARED)}
    increment_order = {family: index for index, family in enumerate(INCREMENTS)}
    pair_summaries.sort(key=lambda row: (
        shared_order[row["shared_family"]], increment_order[row["increment_family"]]))
    totals = dict.fromkeys(keys, 0)
    for summary in pair_summaries:
        for key in keys:
            totals[key] += summary["counts"][key]
    check(totals["view_count"] == 465)
    all_rows = [row for shared_family in SHARED for increment_family in INCREMENTS
                for row in rows_by_pair[(shared_family, increment_family)]]
    totals.update({
        "family_pair_count": len(pair_summaries), "violation_count": 0,
        "per_family_pairs": pair_summaries, "all_rows_sha256": digest(all_rows),
    })
    return totals


def coupling():
    c = weights_for("geometric_half", 4)
    d = [Fraction(0)] * 4
    expected = {"0101": Fraction(5, 16), "0011": Fraction(1, 8)}
    rows = []
    for text in ("0011", "0101"):
        sequence = [int(character) for character in text]
        result = evaluate(branch_view(c, d, sequence))
        check(Fraction(result["prefix"]["threshold_lower"]) == expected[text])
        starts = []
        for index in range(len(sequence) - 1, -1, -1):
            if sequence[index] and (index == 0 or sequence[index - 1] == 0):
                starts.insert(0, index + 1)
        rows.append({
            "sequence": text, "active_count": sum(sequence),
            "b_prefix": list(sequence), "run_starts": starts,
            "local_gaps": result["local_gaps"],
            "threshold": result["prefix"]["threshold_lower"],
        })
    rows.sort(key=lambda row: 0 if row["sequence"] == "0101" else 1)
    check(rows[0]["active_count"] == rows[1]["active_count"] == 2)
    check(rows[0]["threshold"] != rows[1]["threshold"])
    return {
        "shared_weights": "C_i=2^-i", "increment_weights": "D_i=0",
        "same_activation_count": True, "costs_differ": True,
        "encoding": "y_i=s_i; x_i=0 iff s_(i-1)=s_i=1", "rows": rows,
    }


def mixed_samples():
    rows = []
    gap_checks = relative_checks = 0
    for n in range(MIXED_MAX_PREFIX, 0, -1):
        c = weights_for("geometric_half", n)
        d = weights_for("exponential_4", n)
        path = evaluate(branch_view(c, d, [1] * n))
        path_cost = Fraction(path["prefix"]["threshold_lower"])
        marker_cost = partial_formula("linear", n)
        total = path_cost + marker_cost
        k = cutoff(n, total)
        cert = mixed_cert([path_cost, marker_cost], k, Fraction(1))
        check(Fraction(cert["gap"]) == total)
        gap_checks += 1
        check(Fraction(cert["time_relative_ratio"]) <= Fraction(1, n))
        relative_checks += 1
        check(Fraction(cert["value_relative_ratio"]) <= Fraction(1, 2 * n))
        relative_checks += 1
        rows.insert(0, {
            "length": n, "path_sequence": "1" * n,
            "path_cost": str(path_cost), "marker_cost": str(marker_cost),
            "total_cost": str(total), "path_baseline_sum": "1",
            "marker_baseline_sum": "0", "certificate": cert,
        })
    return {
        "sample_count": len(rows), "gap_identity_check_count": gap_checks,
        "relative_bound_check_count": relative_checks,
        "component_types": ["non_marker_path_cover", "independent_marker_edges"],
        "common_cutoff": "k_n=n+ceiling(n*(c_path,n+c_marker,n))",
        "time_relative_bound": "1/n", "value_relative_bound": "1/(p*n)", "rows": rows,
    }


def examples():
    empty = {
        "schema": IN_SCHEMA, "shared_prefix": [], "increment_prefix": [],
        "a_prefix": [], "b_prefix": [], "level": "0",
    }
    sample = {
        "schema": IN_SCHEMA, "shared_prefix": ["1", "1/2", "1/4"],
        "increment_prefix": ["0", "1", "1/2"],
        "a_prefix": [1, 1, 0], "b_prefix": [0, 1, 1], "level": "3/2",
    }
    at_level = dict(sample)
    at_level["level"] = "2"
    zero = {
        "schema": IN_SCHEMA, "shared_prefix": ["0", "0"],
        "increment_prefix": ["0", "0"], "a_prefix": [1, 0],
        "b_prefix": [1, 1], "level": "0",
    }
    results = list(map(evaluate, (empty, sample, at_level, zero)))
    cert = results[1]["path_certificate"]
    check(results[1]["local_gaps"] == ["0", "3/2", "1/2"])
    check(results[1]["prefix"]["threshold_lower"] == "2")
    check(cert["time_exponent"] == 9 and cert["time"] == "512")
    check(cert["base_cost_offset"] == "5633/512")
    check(cert["optimal_ray_offset"] == "5121/512")
    check(cert["time_relative_ratio"] == "1/256")
    check(cert["value_relative_upper_bound"] == "1024/5121")
    check(results[1]["visibility"]["absolute_level"] == "nonmember")
    check(results[2]["visibility"]["absolute_level"] == "undetermined")
    check(results[3]["visibility"]["exact_sequence"] == "undetermined")
    return results


def build():
    finite = census()
    binary = binary_census()
    coupled = coupling()
    mixed = mixed_samples()
    external = examples()
    check(finite["violation_count"] == 0 and binary["violation_count"] == 0)
    check(mixed["relative_bound_check_count"] == 2 * MIXED_MAX_PREFIX)
    return {
        "schema": AUDIT_SCHEMA, "round": 79, "title": "非标记路径覆盖与混合复合",
        "status": "PASS", "claims": CLAIMS,
        "certificate_assumptions": {
            "shared_weights_are_summable": "external_promise",
            "increment_weights_are_arbitrary_nonnegative": True,
            "path_nodes_are_shared_by_adjacent_edges": True, "prefixes_are_exact": True,
            "last_prefix_boundary_can_use_baseline_suffix": True,
            "finite_prefix_validates_tail_claim": False,
            "finite_prefix_determines_full_shared_sum": False,
            "independent_marker_support_argument_reused": False,
        },
        "path_cover_laws": {
            "local_gap": "h_i=0 if y_i=0; C_i+D_i if x_i=y_i=1; D_i if x_i=0,y_i=1",
            "path_cost_identity": "w(R)-C=sum_i h_i", "optimal_ray": "F(t)=C+G(t)",
            "common_cutoff": "k_n=n+ceiling(n*c_n)", "gap_at_common_time": "c_n",
            "extended_threshold": "sum_i h_i", "absolute_level": "c(R)<=L",
            "exact_visible_locus": "c(R)=0",
            "time_and_value_visible_locus": "all zero-direction path covers",
            "left_germ": "c<L or (c=L and infinitely many positive local-gap blocks)",
            "lower_bound_method": "finite path-prefix cylinders plus nonnegative local gaps",
        },
        "binary_branch_laws": {
            "encoding": "y_i=s_i; x_i=0 iff s_(i-1)=s_i=1",
            "continuous": True, "injective": True,
            "cost": "sum_i s_i*(D_i+(1-s_(i-1))*C_i)",
            "run_start_pays_shared_weight": True,
            "position_independent_marker_cost": False,
        },
        "finite_path_cover_census": finite, "binary_branch_census": binary,
        "coupling_examples": coupled, "mixed_composition_certificates": mixed,
        "external_examples": external,
        "construction": {
            "reads_saved_target": False, "solver_used": False,
            "common_cutoff_reads_total_prefix_cost": True, "finite_audit_is_separate": True,
            "full_shared_sum_fabricated": False,
        },
        "limits": [
            "Only the shared-node infinite path-cover model is classified here.",
            "Mixed composition is limited to finitely many known marker and path-cover components.",
            "No classification of arbitrary connected hypergraphs or arbitrary non-marker models is claimed.",
            "Finite prefixes do not certify membership, exact visibility, or finite versus infinite threshold.",
            "The full shared sum is an external summability promise, not a computed prefix value.",
            "Finite enumeration supplements rather than replaces the general proof.",
            "Round 080 unification and final acceptance are outside this round.",
        ],
    }


def payload(audit):
    finite = audit["finite_path_cover_census"]
    binary = audit["binary_branch_census"]
    mixed = audit["mixed_composition_certificates"]
    raw = packed(audit)
    return {
        "schema": AUDIT_SCHEMA, "round": 79, "claims": CLAIMS, "status": audit["status"],
        "family_pair_count": finite["family_pair_count"],
        "distinct_cover_prefix_count": finite["distinct_cover_prefix_count"],
        "view_count": finite["view_count"], "nonempty_view_count": finite["nonempty_view_count"],
        "level_query_count": finite["level_query_count"],
        "level_soundness_check_count": finite["level_soundness_check_count"],
        "relative_bound_check_count": finite["relative_bound_check_count"],
        "baseline_extension_check_count": finite["baseline_extension_check_count"],
        "level_member": finite["level_member"], "level_nonmember": finite["level_nonmember"],
        "level_undetermined": finite["level_undetermined"],
        "exact_visibility_yes": finite["exact_visibility_yes"],
        "exact_visibility_no": finite["exact_visibility_no"],
        "exact_visibility_undetermined": finite["exact_visibility_undetermined"],
        "exact_optimal_certificate_count": finite["exact_optimal_certificate_count"],
        "violation_count": finite["violation_count"], "all_rows_sha256": finite["all_rows_sha256"],
        "binary_branch_view_count": binary["view_count"],
        "binary_branch_rows_sha256": binary["all_rows_sha256"],
        "mixed_sample_count": mixed["sample_count"],
        "mixed_relative_bound_check_count": mixed["relative_bound_check_count"],
        "construction_reads_saved_target": False, "solver_used": False,
        "previous_witness_sha256": PREVIOUS_SHA256, "witness": label(WITNESS),
        "witness_bytes": len(raw), "witness_sha256": hashlib.sha256(raw).hexdigest(),
    }


def verify(saved):
    check(saved["schema"] == AUDIT_SCHEMA and saved["round"] == 79)
    check(saved["claims"] == CLAIMS and saved["status"] == "PASS")
    finite = saved["finite_path_cover_census"]
    check(finite["view_count"] == 1320 and finite["nonempty_view_count"] == 1305)
    check(finite["level_query_count"] == 5280 and finite["relative_bound_check_count"] == 2610)
    check(finite["level_member"] == 0 and finite["violation_count"] == 0)
    check(saved["binary_branch_census"]["view_count"] == 465)
    check(saved["mixed_composition_certificates"]["relative_bound_check_count"] == 8)
    check(not saved["construction"]["reads_saved_target"])
    check(not saved["construction"]["solver_used"])
    check(not saved["construction"]["full_shared_sum_fabricated"])
    check(not saved["certificate_assumptions"]["independent_marker_support_argument_reused"])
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
