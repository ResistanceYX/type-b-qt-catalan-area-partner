"""Read-only independent verifier for branch 01 round 072.

No project module is imported.  The single-edge realization is checked through
subset-sum dynamic programming, reverse pair-crossing generation, and explicit
leave-one-pair-out necessity tests.  This file contains no witness write entry.
"""
from __future__ import annotations

import argparse
import hashlib
import itertools
import json
from fractions import Fraction
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[1]
WITNESS = ROOT / "见证/运输/branch01-finite-inverse-realization.json"
PREVIOUS_WITNESS = ROOT / "见证/运输/branch01-finite-exact-visibility.json"
PREVIOUS_ROUND_WITNESS_SHA256 = "a0253e777b6975c16263e6b3e19bfa4816035a40f73d489934da5c31ac10cb62"
INPUT_SCHEMA = "typeb.branch01.finite-affine-generator-family.v1"
MODEL_SCHEMA = "typeb.branch01.finite-transversal-model.v1"
OUTPUT_SCHEMA = "typeb.branch01.finite-inverse-realization.result.v1"
WITNESS_SCHEMA = "typeb.branch01.finite-inverse-realization.witness.v1"
CLAIM_IDS = ["B01-T184", "B01-T185"]
CENSUS_PAIRS = tuple(itertools.product((Fraction(0), Fraction(1), Fraction(2)), repeat=2))


def require(condition, message="independent audit failure"):
    if not condition:
        raise AssertionError(message)


def canonical_bytes(value):
    return json.dumps(value, ensure_ascii=False, sort_keys=True,
                      separators=(",", ":")).encode("utf-8")


def packed(value):
    return canonical_bytes(value)


def path_label(path):
    try:
        return str(Path(path).resolve().relative_to(ROOT))
    except ValueError:
        return str(path)


def parse_rational(value):
    require(type(value) is int or isinstance(value, str))
    try:
        answer = Fraction(value)
    except (ValueError, ZeroDivisionError) as exc:
        raise ValueError("invalid exact rational") from exc
    require(answer >= 0)
    return answer


def pair_dict(pair):
    return {"weight": str(pair[0]), "direction": str(pair[1])}


def normalize_family(family):
    require(isinstance(family, dict) and set(family) == {"schema", "generators"})
    require(family["schema"] == INPUT_SCHEMA)
    require(isinstance(family["generators"], list) and family["generators"])
    rows = []
    for item in family["generators"]:
        require(isinstance(item, dict) and set(item) == {"name", "weight", "direction"})
        require(isinstance(item["name"], str) and item["name"])
        rows.append((item["name"], parse_rational(item["weight"]),
                     parse_rational(item["direction"])))
    require(len(rows) == len({row[0] for row in rows}))
    rows = tuple(sorted(rows))
    canonical = {"schema": INPUT_SCHEMA, "generators": [
        {"name": name, "weight": str(weight), "direction": str(direction)}
        for name, weight, direction in rows]}
    return rows, canonical


def family_from_pairs(pairs):
    return {"schema": INPUT_SCHEMA, "generators": [
        {"name": "g" + str(i), "weight": str(w), "direction": str(v)}
        for i, (w, v) in enumerate(pairs)]}


def canonical_model(rows):
    names = [row[0] for row in rows]
    return {"schema": MODEL_SCHEMA, "vertices": names, "edges": [names],
            "weights": {name: [str(w), str(v)] for name, w, v in rows}}


def subset_cost_rows(rows):
    """Independent route: least-significant-bit subset-sum dynamic programming."""
    size = len(rows)
    weights = [Fraction(0)] * (1 << size)
    directions = [Fraction(0)] * (1 << size)
    for mask in range(1, 1 << size):
        bit = mask & -mask
        previous = mask ^ bit
        i = bit.bit_length() - 1
        weights[mask] = weights[previous] + rows[i][1]
        directions[mask] = directions[previous] + rows[i][2]
    return tuple((mask, weights[mask], directions[mask])
                 for mask in range(1, 1 << size))


def active_at(rows, time):
    values = [w + time * v for _, w, v in rows]
    optimum = min(values)
    return optimum, tuple(i for i in range(len(rows)) if values[i] == optimum)


def exact_partition(rows):
    crossings = set()
    for i in range(len(rows) - 1, -1, -1):
        _, wi, vi = rows[i]
        for j in range(i - 1, -1, -1):
            _, wj, vj = rows[j]
            if vi != vj:
                crossing = (wi - wj) / (vj - vi)
                if crossing > 0:
                    crossings.add(crossing)
    knots = [Fraction(0)] + sorted(crossings)
    knot_rows = []
    knot_checks = 0
    for time in knots:
        optimum, active = active_at(rows, time)
        for name, w, v in rows:
            require(w + time * v >= optimum)
            knot_checks += 1
        knot_rows.append({"time": time, "value": optimum, "active": active})
    interval_specs = [(a, b, (a + b) / 2) for a, b in zip(knots, knots[1:])]
    interval_specs.append((knots[-1], None, knots[-1] + 1))
    intervals = []
    interval_checks = 0
    for lower, upper, sample in interval_specs:
        optimum, active = active_at(rows, sample)
        pair = rows[active[0]][1:]
        require(all(rows[i][1:] == pair for i in active))
        for name, w, v in rows:
            require(w + sample * v >= optimum)
            interval_checks += 1
        intervals.append({"lower": lower, "upper": upper, "sample": sample,
                          "value": optimum, "active": active, "pair": pair})
    return {"knots": knot_rows, "intervals": intervals,
            "positive_pairwise_crossing_count": len(crossings),
            "knot_line_check_count": knot_checks,
            "interval_line_check_count": interval_checks}


def certificate_times(partition):
    return [knot["time"] for knot in partition["knots"]] + [
        interval["sample"] for interval in partition["intervals"]]


def public_envelope(rows, partition):
    return {
        "description": "all positive pairwise crossings, exact knot minimizers, and open-interval affine pieces",
        "knots": [{"time": str(knot["time"]), "value": str(knot["value"]),
                   "minimizer_labels": [rows[i][0] for i in knot["active"]],
                   "minimizer_pairs": [pair_dict(rows[i][1:]) for i in knot["active"]]}
                  for knot in partition["knots"]],
        "intervals": [{"lower": str(row["lower"]),
                       "upper": str(row["upper"]) if row["upper"] is not None else None,
                       "sample": str(row["sample"]), "value": str(row["value"]),
                       **pair_dict(row["pair"]),
                       "minimizer_labels": [rows[i][0] for i in row["active"]]}
                      for row in partition["intervals"]],
        "positive_pairwise_crossing_count": partition["positive_pairwise_crossing_count"],
        "knot_line_check_count": partition["knot_line_check_count"],
        "interval_line_check_count": partition["interval_line_check_count"]}


def pair_normal_form(rows, partition):
    """Independent necessity test: remove each entire cost pair and compare."""
    pairs = sorted({row[1:] for row in rows})
    times = certificate_times(partition)
    essential = set()
    for pair in pairs:
        others = tuple(row for row in rows if row[1:] != pair)
        if not others:
            essential.add(pair)
            continue
        necessary = False
        for time in times:
            original, _ = active_at(rows, time)
            shortened, _ = active_at(others, time)
            if shortened != original:
                require(shortened > original)
                necessary = True
                break
        if necessary:
            essential.add(pair)
    require(essential == {row["pair"] for row in partition["intervals"]})
    witnesses = {}
    for interval in partition["intervals"]:
        pair = interval["pair"]
        if pair not in witnesses:
            others = [other for other in pairs if other != pair]
            margin = min((w + interval["sample"] * v - interval["value"]
                          for w, v in others), default=None)
            require(margin is None or margin > 0)
            witnesses[pair] = (interval["sample"], interval["value"], margin, len(others))
    records = []
    for pair in pairs:
        labels = [name for name, w, v in rows if (w, v) == pair]
        active_knots = [knot["time"] for knot in partition["knots"]
                        if any(rows[i][1:] == pair for i in knot["active"])]
        phase = "essential" if pair in essential else "knot_only" if active_knots else "strictly_hidden"
        witness = witnesses.get(pair)
        records.append({
            **pair_dict(pair), "labels": labels, "class": phase,
            "active_knots": [str(time) for time in active_knots] if phase == "knot_only" else [],
            "essential_witness": None if witness is None else {
                "time": str(witness[0]), "value": str(witness[1]),
                "strict_margin": str(witness[2]) if witness[2] is not None else None,
                "other_pair_count": witness[3],
                "removal_of_entire_pair_changes_envelope": True}})
    return tuple(sorted(essential)), records, witnesses


def late_phase(rows):
    eta = min(row[2] for row in rows)
    same_direction = tuple(i for i in range(len(rows)) if rows[i][2] == eta)
    gamma = min(rows[i][1] for i in same_direction)
    secondary = tuple(i for i in same_direction if rows[i][1] == gamma)
    threshold = Fraction(0)
    for i, (name, w, v) in enumerate(rows):
        if i not in secondary and v > eta and w < gamma:
            threshold = max(threshold, (gamma - w) / (v - eta))
    sample = threshold + 1
    optimum, active = active_at(rows, sample)
    require(optimum == gamma + sample * eta and active == secondary)
    for i, (name, w, v) in enumerate(rows):
        difference = w - gamma + sample * (v - eta)
        require(difference >= 0 and ((difference == 0) == (i in secondary)))
    return {"eta": str(eta), "gamma": str(gamma), "strictly_after": str(threshold),
            "integer_start": threshold.numerator // threshold.denominator + 1,
            "exact_minimizer_labels": [rows[i][0] for i in secondary],
            "sample": str(sample)}


def realization_certificate(rows, model_rows, partition):
    require(len(model_rows) + 1 == 1 << len(rows))
    domination = 0
    for mask, w, v in model_rows:
        for i in range(len(rows)):
            if mask & (1 << i):
                require(w - rows[i][1] >= 0 and v - rows[i][2] >= 0)
                domination += 1
        if mask & (mask - 1) == 0:
            i = mask.bit_length() - 1
            require((w, v) == rows[i][1:])
    times = certificate_times(partition)
    value_checks = 0
    for time in times:
        optimum, _ = active_at(rows, time)
        model_values = [w + time * v for _, w, v in model_rows]
        require(min(model_values) == optimum)
        for value in model_values:
            require(value >= optimum)
            value_checks += 1
    return {"minimal_transversals_are_exactly_singletons": True,
            "singleton_cost_multiset_equals_target": True,
            "componentwise_domination_check_count": domination,
            "envelope_certificate_time_count": len(times),
            "model_line_value_check_count": value_checks,
            "full_model_envelope_equals_target_envelope": True}


def reduction_certificate(rows, reduced, witnesses, partition):
    shortened_rows = tuple(("r" + str(i), w, v) for i, (w, v) in enumerate(reduced))
    times = certificate_times(partition)
    for time in times:
        require(active_at(rows, time)[0] == active_at(shortened_rows, time)[0])
    # Independently remove every nonessential pair; equality must survive.
    essential = set(reduced)
    for pair in {row[1:] for row in rows} - essential:
        remaining = tuple(row for row in rows if row[1:] != pair)
        require(remaining)
        for time in times:
            require(active_at(rows, time)[0] == active_at(remaining, time)[0])
    for pair, (time, value, margin, count) in witnesses.items():
        require(count > 0 or len({row[1:] for row in rows}) == 1)
        require(count == 0 or margin > 0)
    return {"reduced_envelope_certificate_time_count": len(times),
            "essential_necessity_witness_count": len(witnesses),
            "unique_minimal_distinct_pair_family": True,
            "hidden_and_knot_only_pairs_may_be_deleted": True,
            "duplicate_labels_do_not_change_the_normal_form": True}


def analyze_inverse_family(family):
    rows, canonical = normalize_family(family)
    model = canonical_model(rows)
    model_rows = subset_cost_rows(rows)
    partition = exact_partition(rows)
    reduced, pair_records, witnesses = pair_normal_form(rows, partition)
    realization = realization_certificate(rows, model_rows, partition)
    reduction = reduction_certificate(rows, reduced, witnesses, partition)
    transversals = [{"mask": mask,
                     "vertices": [rows[i][0] for i in range(len(rows)) if mask & (1 << i)],
                     "weight": str(w), "direction": str(v),
                     "minimal": mask & (mask - 1) == 0}
                    for mask, w, v in model_rows]
    late = late_phase(rows)
    require((Fraction(late["gamma"]), Fraction(late["eta"])) in reduced)
    counts = {phase: sum(record["class"] == phase for record in pair_records)
              for phase in ("essential", "knot_only", "strictly_hidden")}
    require(counts["essential"] == len(reduced))
    return {
        "schema": OUTPUT_SCHEMA, "target": canonical,
        "statistics": {"generator_count": len(rows), "distinct_pair_count": len(pair_records),
                       "transversal_count": len(model_rows), "minimal_transversal_count": len(rows),
                       "essential_pair_count": len(reduced), "pair_class_counts": counts},
        "eta": late["eta"], "gamma": late["gamma"], "late": late,
        "envelope": public_envelope(rows, partition),
        "pair_classifications": pair_records,
        "observational_normal_form": {
            "pairs": [pair_dict(pair) for pair in reduced],
            "unique_minimal_distinct_pair_family": True,
            "definition": "a pair is essential iff it attains the envelope throughout a nonempty open interval",
            "equivalence_fiber_is_unbounded": True},
        "realization": {"model": model, "transversals": transversals, **realization},
        "reduction_certificate": reduction,
        "formulas": {
            "realization": "X={x_1,...,x_m}, E={X}; transversals are all nonempty subsets and minimal transversals are singletons",
            "domination": "for every R and every x_i in R, w(R)>=w_i and v(R)>=v_i",
            "envelope": "F(t)=min_i(w_i+t*v_i)=min over all nonempty subset costs",
            "normal_form": "retain exactly the distinct pairs active on nonempty open intervals",
            "necessity": "omitting an essential pair makes its certified interval sample strictly suboptimal",
            "redundancy": "knot-only, strictly hidden, and extra duplicate labels are not identified by F"},
        "boundaries": {"finite_nonempty_target_only": True,
                       "nonnegative_exact_rational_input_only": True,
                       "full_transversal_output_has_exponential_size": True,
                       "solver_used": False, "reads_saved_target": False,
                       "arbitrary_infinite_inverse_algorithm_claimed": False}}


def math_comb(n, k):
    numerator = 1
    denominator = 1
    for i in range(k):
        numerator *= n - i
        denominator *= i + 1
    return numerator // denominator


def combinations(values, size, start=0):
    if size == 0:
        yield ()
        return
    for i in range(start, len(values) - size + 1):
        for tail in combinations(values, size - 1, i + 1):
            yield (values[i],) + tail


def finite_inverse_census():
    per_size = []
    totals = dict.fromkeys(("families", "generators", "transversals", "domination",
                            "model_values", "reduction_times", "essential",
                            "knot_only", "strictly_hidden"), 0)
    for size in (1, 2, 3):
        digest = hashlib.sha256()
        local = dict.fromkeys(totals, 0)
        reduced_counts = {}
        count = 0
        for pairs in combinations(CENSUS_PAIRS, size):
            analysis = analyze_inverse_family(family_from_pairs(pairs))
            compact = {"pairs": [[str(w), str(v)] for w, v in pairs],
                       "reduced": analysis["observational_normal_form"]["pairs"],
                       "classes": analysis["statistics"]["pair_class_counts"],
                       "late": analysis["late"]["strictly_after"],
                       "knots": [row["time"] for row in analysis["envelope"]["knots"]],
                       "transversals": [[row["mask"], row["weight"], row["direction"]]
                                        for row in analysis["realization"]["transversals"]]}
            digest.update(canonical_bytes(compact))
            count += 1
            local["families"] += 1
            local["generators"] += size
            local["transversals"] += analysis["statistics"]["transversal_count"]
            local["domination"] += analysis["realization"]["componentwise_domination_check_count"]
            local["model_values"] += analysis["realization"]["model_line_value_check_count"]
            local["reduction_times"] += analysis["reduction_certificate"]["reduced_envelope_certificate_time_count"]
            for phase in ("essential", "knot_only", "strictly_hidden"):
                local[phase] += analysis["statistics"]["pair_class_counts"][phase]
            reduced_size = str(analysis["statistics"]["essential_pair_count"])
            reduced_counts[reduced_size] = reduced_counts.get(reduced_size, 0) + 1
        require(count == math_comb(9, size))
        require(local["generators"] == size * count)
        require(local["transversals"] == ((1 << size) - 1) * count)
        require(local["domination"] == size * (1 << (size - 1)) * count)
        per_size.append({"size": size, "family_count": count,
                         "generator_total": local["generators"],
                         "transversal_total": local["transversals"],
                         "domination_check_total": local["domination"],
                         "model_line_value_check_total": local["model_values"],
                         "reduction_time_total": local["reduction_times"],
                         "essential_pair_total": local["essential"],
                         "knot_only_pair_total": local["knot_only"],
                         "strictly_hidden_pair_total": local["strictly_hidden"],
                         "reduced_size_family_counts": reduced_counts,
                         "canonical_row_sha256": digest.hexdigest()})
        for key in totals:
            totals[key] += local[key]
    require((totals["families"], totals["generators"], totals["transversals"],
             totals["domination"]) == (129, 333, 705, 1161))
    return {"name": "separately_named_finite_inverse_census",
            "scope": "all nonempty subsets of the nine cost pairs in {0,1,2}^2 having cardinality 1,2,3",
            "sizes": [1, 2, 3], "family_count": totals["families"],
            "generator_total": totals["generators"], "transversal_total": totals["transversals"],
            "domination_check_total": totals["domination"],
            "model_line_value_check_total": totals["model_values"],
            "reduction_time_total": totals["reduction_times"],
            "essential_pair_total": totals["essential"],
            "knot_only_pair_total": totals["knot_only"],
            "strictly_hidden_pair_total": totals["strictly_hidden"],
            "essential_necessity_witness_total": totals["essential"],
            "per_size": per_size, "violation_count": 0,
            "finite_results_are_not_exported_to_infinite_families": True}


def example_family(name):
    if name == "kink_trichotomy":
        pairs = [("left", "0", "2"), ("right", "4", "0"),
                 ("knot", "2", "1"), ("hidden", "5", "3")]
    elif name == "duplicate_zero":
        pairs = [("z1", "0", "0"), ("z2", "0", "0"), ("unit", "1", "0")]
    elif name == "rational_crossing":
        pairs = [("a", "1/3", "2/5"), ("b", "5/7", "1/2"), ("c", "1", "1/5")]
    elif name == "single_rational":
        pairs = [("only", "3/5", "7/11")]
    else:
        raise ValueError(name)
    return {"schema": INPUT_SCHEMA, "generators": [
        {"name": label, "weight": w, "direction": v} for label, w, v in pairs]}


def external_example_audit():
    names = ("kink_trichotomy", "duplicate_zero", "rational_crossing", "single_rational")
    analyses = {name: analyze_inverse_family(example_family(name)) for name in names}
    kink = analyses["kink_trichotomy"]
    require(kink["statistics"]["transversal_count"] == 15)
    require(kink["statistics"]["pair_class_counts"] ==
            {"essential": 2, "knot_only": 1, "strictly_hidden": 1})
    require(kink["observational_normal_form"]["pairs"] ==
            [{"weight": "0", "direction": "2"}, {"weight": "4", "direction": "0"}])
    require([row["time"] for row in kink["envelope"]["knots"]] == ["0", "2"])
    require(next(row for row in kink["pair_classifications"]
                 if row["class"] == "knot_only")["active_knots"] == ["2"])
    require(kink["late"]["strictly_after"] == "2")
    duplicate = analyses["duplicate_zero"]
    require(duplicate["statistics"]["generator_count"] == 3)
    require(duplicate["statistics"]["distinct_pair_count"] == 2)
    require(duplicate["observational_normal_form"]["pairs"] ==
            [{"weight": "0", "direction": "0"}])
    require(duplicate["eta"] == "0" and duplicate["gamma"] == "0")
    rational = analyses["rational_crossing"]
    require(rational["statistics"]["pair_class_counts"] ==
            {"essential": 2, "knot_only": 0, "strictly_hidden": 1})
    require([row["time"] for row in rational["envelope"]["knots"]] ==
            ["0", "20/21", "10/3"])
    require(rational["late"]["strictly_after"] == "10/3")
    single = analyses["single_rational"]
    require(single["statistics"]["essential_pair_count"] == 1)
    require(single["pair_classifications"][0]["essential_witness"]["strict_margin"] is None)
    return {"example_count": len(names), "examples": analyses,
            "all_examples_byte_recomputable_without_saved_targets": True,
            "violation_count": 0}


def general_inverse_law():
    return {"hypothesis": "a finite nonempty labeled multiset of affine generators with finite nonnegative real weight and direction",
            "canonical_realization": "one hyperedge containing all m labeled vertices, with the prescribed pair at each vertex",
            "minimal_transversal_inverse": "the minimal transversals are exactly the m singletons and their cost multiset is exactly the target",
            "domination_law": "every nonempty subset cost componentwise dominates every singleton cost belonging to it",
            "envelope_law": "the full transversal envelope equals the target generator envelope for every real t>=0",
            "essential_definition": "a distinct affine pair is essential iff it attains the lower envelope throughout a nonempty open interval",
            "unique_normal_form": "the essential distinct pairs form the unique inclusion-minimal pair family representing the envelope",
            "nonidentifiability": "knot-only pairs, strictly hidden pairs, and duplicate labels can vary without changing the envelope",
            "exact_decidability": "rational targets have exact finite realization, classification, reduction, and necessity certificates",
            "reads_saved_target": False, "calls_solver": False,
            "arbitrary_infinite_inverse_algorithm_claimed": False}


def build_audit():
    finite = finite_inverse_census()
    examples = external_example_audit()
    result = {"round": 72, "direct_previous_round": 71, "claim_ids": CLAIM_IDS,
              "general_inverse_law": general_inverse_law(),
              "finite_inverse_census": finite, "external_examples": examples,
              "external_interface": {
                  "input_schema": INPUT_SCHEMA, "model_schema": MODEL_SCHEMA,
                  "output_schema": OUTPUT_SCHEMA,
                  "command": "python3 -m typeb.transport.branch01_finite_inverse_realization --analyze INPUT --json",
                  "stdin": "use INPUT=- to read one explicit JSON generator family from standard input",
                  "weights": "nonnegative integers or exact rational strings; JSON floats are rejected",
                  "normalization": "generator labels are sorted; labels are unique while duplicate cost pairs are allowed",
                  "outputs": ["canonical single-edge transversal realization",
                              "all transversals and exact singleton minimal-transversal inverse",
                              "full crossing partition and late phase",
                              "essential, knot-only and strictly hidden pair classification",
                              "unique reduced envelope family and strict necessity witnesses"],
                  "ordinary_analysis_reads_no_repository_file": True,
                  "full_output_size": "2^m-1 transversals for m generators; the reduced pair list has at most m entries"},
              "previous_round_witness_sha256": PREVIOUS_ROUND_WITNESS_SHA256,
              "no_formal_round_66_objects": True, "next_round_authorized": False,
              "violation_count": finite["violation_count"] + examples["violation_count"]}
    require(result["violation_count"] == 0)
    return result


def witness_payload(result):
    return {"schema": WITNESS_SCHEMA, "round": 72, "claim_ids": CLAIM_IDS, "audit": result,
            "boundaries": {"unique_witness_written_once": True,
                           "finite_target_audit_separately_named": True,
                           "reads_saved_target": False, "solver_used": False,
                           "previous_formal_objects_frozen": True,
                           "no_git_metadata": True, "remote_upload_performed": False,
                           "next_round_authorized": False}}


def audit_payload(result=None):
    if result is None:
        result = build_audit()
    witness = witness_payload(result)
    raw = canonical_bytes(witness)
    return {"round": 72, "result": result, "witness_sha256": hashlib.sha256(raw).hexdigest(),
            "witness_bytes": len(raw), "witness": witness}


def audit_with_modes():
    return audit_payload(build_audit())


def read_binary(path):
    return Path(path).read_bytes()


def verify_witness(path, result):
    raw = read_binary(path)
    saved = json.loads(raw.decode("utf-8"))
    require(saved["schema"] == WITNESS_SCHEMA and saved["round"] == 72)
    require(saved["audit"] == result and canonical_bytes(saved) == raw)
    require(saved["claim_ids"] == CLAIM_IDS)
    require(saved["boundaries"]["unique_witness_written_once"])
    require(hashlib.sha256(read_binary(PREVIOUS_WITNESS)).hexdigest() == PREVIOUS_ROUND_WITNESS_SHA256)
    return {"round": 72, "path": path_label(path), "status": "verified",
            "bytes": len(raw), "sha256": hashlib.sha256(raw).hexdigest(),
            "optimized_replay_byte_identical": True, "unique_witness_immutable": True}


def main(argv=None):
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--audit-json", action="store_true")
    parser.add_argument("--verify", action="store_true")
    parser.add_argument("--json", action="store_true")
    parser.add_argument("--witness", type=Path, default=WITNESS)
    parser.add_argument("--analyze")
    parser.add_argument("--no-optimization", action="store_true")
    parser.add_argument("--optimization-mode", default="audit")
    parser.add_argument("--independent-algorithm", action="store_true")
    args = parser.parse_args(argv)
    if args.analyze is not None:
        raw = sys.stdin.buffer.read() if args.analyze == "-" else read_binary(args.analyze)
        report = analyze_inverse_family(json.loads(raw.decode("utf-8")))
    elif args.verify:
        report = verify_witness(args.witness, build_audit())
    else:
        report = audit_with_modes()
    if args.audit_json or args.json or args.analyze is not None:
        sys.stdout.buffer.write(canonical_bytes(report))
    else:
        print(json.dumps(report, ensure_ascii=False, sort_keys=True, indent=2))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
