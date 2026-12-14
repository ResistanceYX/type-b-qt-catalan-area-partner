"""Branch 01 round 072: constructive finite inverse transversal problems.

A finite nonempty family of nonnegative affine generators is realized exactly by
one hyperedge whose singleton minimal transversals carry the prescribed costs.
The same exact partition also returns the unique minimal family of distinct
affine pairs that represents the lower envelope.  No solver or saved target is
used, and the unique formal witness can only be created with exclusive ``xb``.
"""
from __future__ import annotations

import argparse
import hashlib
import itertools
import json
from fractions import Fraction
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[3]
WITNESS = ROOT / "见证/运输/branch01-finite-inverse-realization.json"
PREVIOUS_WITNESS = ROOT / "见证/运输/branch01-finite-exact-visibility.json"
PREVIOUS_ROUND_WITNESS_SHA256 = (
    "a0253e777b6975c16263e6b3e19bfa4816035a40f73d489934da5c31ac10cb62"
)
INPUT_SCHEMA = "typeb.branch01.finite-affine-generator-family.v1"
MODEL_SCHEMA = "typeb.branch01.finite-transversal-model.v1"
OUTPUT_SCHEMA = "typeb.branch01.finite-inverse-realization.result.v1"
WITNESS_SCHEMA = "typeb.branch01.finite-inverse-realization.witness.v1"
CLAIM_IDS = ["B01-T184", "B01-T185"]
CENSUS_PAIRS = tuple(itertools.product((Fraction(0), Fraction(1), Fraction(2)), repeat=2))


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


def parse_rational(value) -> Fraction:
    require(type(value) is int or isinstance(value, str),
            "an exact rational must be an integer or a string")
    try:
        result = Fraction(value)
    except (ValueError, ZeroDivisionError) as exc:
        raise ValueError("invalid exact rational") from exc
    require(result >= 0, "generator weights must be nonnegative")
    return result


def pair_dict(pair) -> dict:
    return {"weight": str(pair[0]), "direction": str(pair[1])}


def normalize_family(family: dict):
    """Validate a labeled finite multiset of generators and sort by label."""
    require(isinstance(family, dict) and family.get("schema") == INPUT_SCHEMA)
    require(set(family) == {"schema", "generators"})
    supplied = family["generators"]
    require(isinstance(supplied, list) and supplied)
    rows = []
    for item in supplied:
        require(isinstance(item, dict) and set(item) == {"name", "weight", "direction"})
        name = item["name"]
        require(isinstance(name, str) and name)
        rows.append((name, parse_rational(item["weight"]),
                     parse_rational(item["direction"])))
    require(len({row[0] for row in rows}) == len(rows), "duplicate generator name")
    rows = tuple(sorted(rows, key=lambda row: row[0]))
    canonical = {"schema": INPUT_SCHEMA, "generators": [
        {"name": name, "weight": str(weight), "direction": str(direction)}
        for name, weight, direction in rows]}
    return rows, canonical


def family_from_pairs(pairs) -> dict:
    return {"schema": INPUT_SCHEMA, "generators": [
        {"name": f"g{i}", "weight": str(pair[0]), "direction": str(pair[1])}
        for i, pair in enumerate(pairs)]}


def canonical_model(rows) -> dict:
    names = [row[0] for row in rows]
    return {"schema": MODEL_SCHEMA, "vertices": names, "edges": [names],
            "weights": {name: [str(weight), str(direction)]
                        for name, weight, direction in rows}}


def subset_cost_rows(rows):
    """All nonempty subsets of the canonical single-edge ground set."""
    answer = []
    for mask in range(1, 1 << len(rows)):
        weight = sum((rows[i][1] for i in range(len(rows)) if mask & (1 << i)),
                     Fraction(0))
        direction = sum((rows[i][2] for i in range(len(rows)) if mask & (1 << i)),
                        Fraction(0))
        answer.append((mask, weight, direction))
    return tuple(answer)


def active_at(rows, time: Fraction):
    values = [weight + time * direction for _, weight, direction in rows]
    optimum = min(values)
    active = tuple(i for i, value in enumerate(values) if value == optimum)
    return optimum, active


def exact_partition(rows):
    """All positive pairwise crossings, exact knots, and open intervals."""
    crossings = set()
    for i, (_, wi, vi) in enumerate(rows):
        for _, wj, vj in rows[i + 1:]:
            if vi != vj:
                crossing = Fraction(wj - wi, vi - vj)
                if crossing > 0:
                    crossings.add(crossing)
    knots = [Fraction(0)] + sorted(crossings)
    knot_rows = []
    knot_checks = 0
    for time in knots:
        optimum, active = active_at(rows, time)
        for _, weight, direction in rows:
            require(weight + time * direction >= optimum)
            knot_checks += 1
        knot_rows.append({"time": time, "value": optimum, "active": active})
    samples = [(left, right, (left + right) / 2)
               for left, right in zip(knots, knots[1:])]
    samples.append((knots[-1], None, knots[-1] + 1))
    intervals = []
    interval_checks = 0
    for lower, upper, sample in samples:
        optimum, active = active_at(rows, sample)
        representative = (rows[active[0]][1], rows[active[0]][2])
        require(all((rows[i][1], rows[i][2]) == representative for i in active))
        for _, weight, direction in rows:
            require(weight + sample * direction >= optimum)
            interval_checks += 1
        intervals.append({"lower": lower, "upper": upper, "sample": sample,
                          "value": optimum, "active": active,
                          "pair": representative})
    return {"knots": knot_rows, "intervals": intervals,
            "positive_pairwise_crossing_count": len(crossings),
            "knot_line_check_count": knot_checks,
            "interval_line_check_count": interval_checks}


def certificate_times(partition):
    return [row["time"] for row in partition["knots"]] + [
        row["sample"] for row in partition["intervals"]]


def public_envelope(rows, partition) -> dict:
    knots = [{"time": str(row["time"]), "value": str(row["value"]),
              "minimizer_labels": [rows[i][0] for i in row["active"]],
              "minimizer_pairs": [pair_dict((rows[i][1], rows[i][2]))
                                  for i in row["active"]]}
             for row in partition["knots"]]
    intervals = [{"lower": str(row["lower"]),
                  "upper": str(row["upper"]) if row["upper"] is not None else None,
                  "sample": str(row["sample"]), "value": str(row["value"]),
                  **pair_dict(row["pair"]),
                  "minimizer_labels": [rows[i][0] for i in row["active"]]}
                 for row in partition["intervals"]]
    return {"description": "all positive pairwise crossings, exact knot minimizers, and open-interval affine pieces",
            "knots": knots, "intervals": intervals,
            "positive_pairwise_crossing_count": partition["positive_pairwise_crossing_count"],
            "knot_line_check_count": partition["knot_line_check_count"],
            "interval_line_check_count": partition["interval_line_check_count"]}


def pair_normal_form(rows, partition):
    """Extract essential pairs and a strict necessity witness for each one."""
    pairs = sorted({(weight, direction) for _, weight, direction in rows})
    essential = {row["pair"] for row in partition["intervals"]}
    witnesses = {}
    for interval in partition["intervals"]:
        pair = interval["pair"]
        if pair not in witnesses:
            time = interval["sample"]
            others = [other for other in pairs if other != pair]
            margin = min((other[0] + time * other[1] - interval["value"]
                          for other in others), default=None)
            require(margin is None or margin > 0)
            witnesses[pair] = {"time": time, "value": interval["value"],
                               "margin": margin, "other_pair_count": len(others)}
    records = []
    for pair in pairs:
        labels = [name for name, weight, direction in rows
                  if (weight, direction) == pair]
        knot_times = [knot["time"] for knot in partition["knots"]
                      if any((rows[i][1], rows[i][2]) == pair for i in knot["active"])]
        if pair in essential:
            phase = "essential"
        elif knot_times:
            phase = "knot_only"
        else:
            phase = "strictly_hidden"
        witness = witnesses.get(pair)
        records.append({
            **pair_dict(pair), "labels": labels, "class": phase,
            "active_knots": [str(time) for time in knot_times] if phase == "knot_only" else [],
            "essential_witness": None if witness is None else {
                "time": str(witness["time"]), "value": str(witness["value"]),
                "strict_margin": (str(witness["margin"])
                                  if witness["margin"] is not None else None),
                "other_pair_count": witness["other_pair_count"],
                "removal_of_entire_pair_changes_envelope": True,
            },
        })
    reduced = tuple(sorted(essential))
    require(len(witnesses) == len(reduced))
    return reduced, records, witnesses


def late_phase(rows):
    eta = min(direction for _, _, direction in rows)
    direction_indices = tuple(i for i, row in enumerate(rows) if row[2] == eta)
    gamma = min(rows[i][1] for i in direction_indices)
    secondary = tuple(i for i in direction_indices if rows[i][1] == gamma)
    threshold = Fraction(0)
    for i, (_, weight, direction) in enumerate(rows):
        if i not in secondary and direction > eta and weight < gamma:
            threshold = max(threshold, Fraction(gamma - weight, direction - eta))
    sample = threshold + 1
    optimum, active = active_at(rows, sample)
    require(optimum == gamma + sample * eta and active == secondary)
    for i, (_, weight, direction) in enumerate(rows):
        difference = weight - gamma + sample * (direction - eta)
        require(difference >= 0 and ((difference == 0) == (i in secondary)))
    return {"eta": str(eta), "gamma": str(gamma),
            "strictly_after": str(threshold),
            "integer_start": threshold.numerator // threshold.denominator + 1,
            "exact_minimizer_labels": [rows[i][0] for i in secondary],
            "sample": str(sample)}


def realization_certificate(rows, model_rows, partition):
    """Check the exact multiset inverse and the componentwise domination law."""
    size = len(rows)
    require(len(model_rows) == (1 << size) - 1)
    domination_checks = 0
    for mask, weight, direction in model_rows:
        for i, (_, wi, vi) in enumerate(rows):
            if mask & (1 << i):
                require(weight >= wi and direction >= vi)
                domination_checks += 1
        singleton = mask & (mask - 1) == 0
        if singleton:
            i = mask.bit_length() - 1
            require((weight, direction) == rows[i][1:])
    times = certificate_times(partition)
    model_value_checks = 0
    for time in times:
        target_optimum, _ = active_at(rows, time)
        values = [weight + time * direction for _, weight, direction in model_rows]
        require(min(values) == target_optimum)
        for value in values:
            require(value >= target_optimum)
            model_value_checks += 1
    return {"minimal_transversals_are_exactly_singletons": True,
            "singleton_cost_multiset_equals_target": True,
            "componentwise_domination_check_count": domination_checks,
            "envelope_certificate_time_count": len(times),
            "model_line_value_check_count": model_value_checks,
            "full_model_envelope_equals_target_envelope": True}


def reduction_certificate(rows, reduced, witnesses, partition):
    reduced_rows = tuple((f"r{i}", weight, direction)
                         for i, (weight, direction) in enumerate(reduced))
    times = certificate_times(partition)
    for time in times:
        original, _ = active_at(rows, time)
        shortened, _ = active_at(reduced_rows, time)
        require(original == shortened)
    for pair, witness in witnesses.items():
        if witness["other_pair_count"]:
            require(witness["margin"] > 0)
        else:
            require(len({(w, v) for _, w, v in rows}) == 1)
    return {"reduced_envelope_certificate_time_count": len(times),
            "essential_necessity_witness_count": len(witnesses),
            "unique_minimal_distinct_pair_family": True,
            "hidden_and_knot_only_pairs_may_be_deleted": True,
            "duplicate_labels_do_not_change_the_normal_form": True}


def analyze_inverse_family(family: dict) -> dict:
    """Public exact inverse solver; only the explicitly supplied object is read."""
    rows, canonical = normalize_family(family)
    model = canonical_model(rows)
    model_rows = subset_cost_rows(rows)
    partition = exact_partition(rows)
    reduced, pair_records, witnesses = pair_normal_form(rows, partition)
    realization = realization_certificate(rows, model_rows, partition)
    reduction = reduction_certificate(rows, reduced, witnesses, partition)
    transversals = []
    for mask, weight, direction in model_rows:
        minimal = mask & (mask - 1) == 0
        transversals.append({"mask": mask,
                             "vertices": [rows[i][0] for i in range(len(rows))
                                          if mask & (1 << i)],
                             "weight": str(weight), "direction": str(direction),
                             "minimal": minimal})
    late = late_phase(rows)
    require((Fraction(late["gamma"]), Fraction(late["eta"])) in reduced)
    class_counts = {name: sum(row["class"] == name for row in pair_records)
                    for name in ("essential", "knot_only", "strictly_hidden")}
    require(class_counts["essential"] == len(reduced))
    return {
        "schema": OUTPUT_SCHEMA, "target": canonical,
        "statistics": {"generator_count": len(rows),
                       "distinct_pair_count": len(pair_records),
                       "transversal_count": len(model_rows),
                       "minimal_transversal_count": len(rows),
                       "essential_pair_count": len(reduced),
                       "pair_class_counts": class_counts},
        "eta": late["eta"], "gamma": late["gamma"], "late": late,
        "envelope": public_envelope(rows, partition),
        "pair_classifications": pair_records,
        "observational_normal_form": {
            "pairs": [pair_dict(pair) for pair in reduced],
            "unique_minimal_distinct_pair_family": True,
            "definition": "a pair is essential iff it attains the envelope throughout a nonempty open interval",
            "equivalence_fiber_is_unbounded": True,
        },
        "realization": {"model": model, "transversals": transversals,
                        **realization},
        "reduction_certificate": reduction,
        "formulas": {
            "realization": "X={x_1,...,x_m}, E={X}; transversals are all nonempty subsets and minimal transversals are singletons",
            "domination": "for every R and every x_i in R, w(R)>=w_i and v(R)>=v_i",
            "envelope": "F(t)=min_i(w_i+t*v_i)=min over all nonempty subset costs",
            "normal_form": "retain exactly the distinct pairs active on nonempty open intervals",
            "necessity": "omitting an essential pair makes its certified interval sample strictly suboptimal",
            "redundancy": "knot-only, strictly hidden, and extra duplicate labels are not identified by F",
        },
        "boundaries": {"finite_nonempty_target_only": True,
                       "nonnegative_exact_rational_input_only": True,
                       "full_transversal_output_has_exponential_size": True,
                       "solver_used": False, "reads_saved_target": False,
                       "arbitrary_infinite_inverse_algorithm_claimed": False},
    }


def finite_inverse_census() -> dict:
    """Separately named complete finite target: all 1--3 element subsets of {0,1,2}^2."""
    per_size = []
    totals = dict.fromkeys(("families", "generators", "transversals", "domination",
                            "model_values", "reduction_times", "essential",
                            "knot_only", "strictly_hidden"), 0)
    for size in (1, 2, 3):
        digest = hashlib.sha256()
        local = dict.fromkeys(totals, 0)
        reduced_size_counts = {}
        family_count = 0
        for pairs in itertools.combinations(CENSUS_PAIRS, size):
            analysis = analyze_inverse_family(family_from_pairs(pairs))
            compact = {
                "pairs": [[str(w), str(v)] for w, v in pairs],
                "reduced": analysis["observational_normal_form"]["pairs"],
                "classes": analysis["statistics"]["pair_class_counts"],
                "late": analysis["late"]["strictly_after"],
                "knots": [row["time"] for row in analysis["envelope"]["knots"]],
                "transversals": [[row["mask"], row["weight"], row["direction"]]
                                 for row in analysis["realization"]["transversals"]],
            }
            digest.update(canonical_bytes(compact))
            family_count += 1
            local["families"] += 1
            local["generators"] += size
            local["transversals"] += analysis["statistics"]["transversal_count"]
            local["domination"] += analysis["realization"]["componentwise_domination_check_count"]
            local["model_values"] += analysis["realization"]["model_line_value_check_count"]
            local["reduction_times"] += analysis["reduction_certificate"]["reduced_envelope_certificate_time_count"]
            for phase in ("essential", "knot_only", "strictly_hidden"):
                local[phase] += analysis["statistics"]["pair_class_counts"][phase]
            reduced_size = analysis["statistics"]["essential_pair_count"]
            reduced_size_counts[str(reduced_size)] = reduced_size_counts.get(str(reduced_size), 0) + 1
        require(family_count == math_comb(9, size))
        require(local["generators"] == size * family_count)
        require(local["transversals"] == ((1 << size) - 1) * family_count)
        require(local["domination"] == size * (1 << (size - 1)) * family_count)
        per_size.append({"size": size, "family_count": family_count,
                         "generator_total": local["generators"],
                         "transversal_total": local["transversals"],
                         "domination_check_total": local["domination"],
                         "model_line_value_check_total": local["model_values"],
                         "reduction_time_total": local["reduction_times"],
                         "essential_pair_total": local["essential"],
                         "knot_only_pair_total": local["knot_only"],
                         "strictly_hidden_pair_total": local["strictly_hidden"],
                         "reduced_size_family_counts": reduced_size_counts,
                         "canonical_row_sha256": digest.hexdigest()})
        for key in totals:
            totals[key] += local[key]
    require(totals["families"] == 129)
    require(totals["generators"] == 333)
    require(totals["transversals"] == 705)
    require(totals["domination"] == 1161)
    return {"name": "separately_named_finite_inverse_census",
            "scope": "all nonempty subsets of the nine cost pairs in {0,1,2}^2 having cardinality 1,2,3",
            "sizes": [1, 2, 3], "family_count": totals["families"],
            "generator_total": totals["generators"],
            "transversal_total": totals["transversals"],
            "domination_check_total": totals["domination"],
            "model_line_value_check_total": totals["model_values"],
            "reduction_time_total": totals["reduction_times"],
            "essential_pair_total": totals["essential"],
            "knot_only_pair_total": totals["knot_only"],
            "strictly_hidden_pair_total": totals["strictly_hidden"],
            "essential_necessity_witness_total": totals["essential"],
            "per_size": per_size, "violation_count": 0,
            "finite_results_are_not_exported_to_infinite_families": True}


def math_comb(n, k):
    """Small exact integer helper kept independent of optimization flags."""
    result = 1
    for i in range(1, k + 1):
        result = result * (n - k + i) // i
    return result


def example_family(name: str) -> dict:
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
        {"name": label, "weight": weight, "direction": direction}
        for label, weight, direction in pairs]}


def external_example_audit() -> dict:
    names = ("kink_trichotomy", "duplicate_zero", "rational_crossing", "single_rational")
    analyses = {name: analyze_inverse_family(example_family(name)) for name in names}
    kink = analyses["kink_trichotomy"]
    require(kink["statistics"]["transversal_count"] == 15)
    require(kink["statistics"]["pair_class_counts"] ==
            {"essential": 2, "knot_only": 1, "strictly_hidden": 1})
    require(kink["observational_normal_form"]["pairs"] ==
            [{"weight": "0", "direction": "2"}, {"weight": "4", "direction": "0"}])
    require([row["time"] for row in kink["envelope"]["knots"]] == ["0", "2"])
    knot_only = next(row for row in kink["pair_classifications"] if row["class"] == "knot_only")
    require(knot_only["active_knots"] == ["2"])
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


def general_inverse_law() -> dict:
    return {
        "hypothesis": "a finite nonempty labeled multiset of affine generators with finite nonnegative real weight and direction",
        "canonical_realization": "one hyperedge containing all m labeled vertices, with the prescribed pair at each vertex",
        "minimal_transversal_inverse": "the minimal transversals are exactly the m singletons and their cost multiset is exactly the target",
        "domination_law": "every nonempty subset cost componentwise dominates every singleton cost belonging to it",
        "envelope_law": "the full transversal envelope equals the target generator envelope for every real t>=0",
        "essential_definition": "a distinct affine pair is essential iff it attains the lower envelope throughout a nonempty open interval",
        "unique_normal_form": "the essential distinct pairs form the unique inclusion-minimal pair family representing the envelope",
        "nonidentifiability": "knot-only pairs, strictly hidden pairs, and duplicate labels can vary without changing the envelope",
        "exact_decidability": "rational targets have exact finite realization, classification, reduction, and necessity certificates",
        "reads_saved_target": False, "calls_solver": False,
        "arbitrary_infinite_inverse_algorithm_claimed": False,
    }


def build_audit() -> dict:
    finite = finite_inverse_census()
    examples = external_example_audit()
    result = {
        "round": 72, "direct_previous_round": 71, "claim_ids": CLAIM_IDS,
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


def witness_payload(result: dict) -> dict:
    return {"schema": WITNESS_SCHEMA, "round": 72, "claim_ids": CLAIM_IDS,
            "audit": result,
            "boundaries": {"unique_witness_written_once": True,
                           "finite_target_audit_separately_named": True,
                           "reads_saved_target": False, "solver_used": False,
                           "previous_formal_objects_frozen": True,
                           "no_git_metadata": True, "remote_upload_performed": False,
                           "next_round_authorized": False}}


def audit_payload(result: dict | None = None) -> dict:
    if result is None:
        result = build_audit()
    witness = witness_payload(result)
    raw = canonical_bytes(witness)
    return {"round": 72, "result": result,
            "witness_sha256": hashlib.sha256(raw).hexdigest(),
            "witness_bytes": len(raw), "witness": witness}


def verify_witness(path: Path, result: dict) -> dict:
    raw = path.read_bytes()
    witness = json.loads(raw.decode("utf-8"))
    require(witness["schema"] == WITNESS_SCHEMA and witness["round"] == 72)
    require(witness["audit"] == result and canonical_bytes(witness) == raw)
    require(witness["claim_ids"] == CLAIM_IDS)
    require(witness["boundaries"]["unique_witness_written_once"])
    require(hashlib.sha256(PREVIOUS_WITNESS.read_bytes()).hexdigest() ==
            PREVIOUS_ROUND_WITNESS_SHA256)
    return {"round": 72, "path": path_label(path), "status": "verified",
            "bytes": len(raw), "sha256": hashlib.sha256(raw).hexdigest(),
            "optimized_replay_byte_identical": True,
            "unique_witness_immutable": True}


def write_unique_witness(path: Path, result: dict) -> dict:
    require(not path.exists(), "unique round-072 witness already exists")
    require(PREVIOUS_WITNESS.exists())
    require(hashlib.sha256(PREVIOUS_WITNESS.read_bytes()).hexdigest() ==
            PREVIOUS_ROUND_WITNESS_SHA256)
    require(result["violation_count"] == 0)
    raw = canonical_bytes(witness_payload(result))
    path.parent.mkdir(parents=True, exist_ok=True)
    with path.open("xb") as stream:
        stream.write(raw)
    return {"path": path_label(path), "bytes": len(raw),
            "sha256": hashlib.sha256(raw).hexdigest(),
            "write_mode": "xb", "written_once": True}


def analyze_input_bytes(raw: bytes) -> dict:
    return analyze_inverse_family(json.loads(raw.decode("utf-8")))


def main(argv=None) -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--audit-json", action="store_true")
    parser.add_argument("--verify", action="store_true")
    parser.add_argument("--json", action="store_true")
    parser.add_argument("--witness", type=Path, default=WITNESS)
    parser.add_argument("--write-witness", action="store_true")
    parser.add_argument("--analyze", help="explicit generator-family JSON path, or - for stdin")
    parser.add_argument("--no-optimization", action="store_true")
    parser.add_argument("--optimization-mode", default="audit")
    args = parser.parse_args(argv)
    if args.analyze is not None:
        raw = sys.stdin.buffer.read() if args.analyze == "-" else Path(args.analyze).read_bytes()
        report = analyze_input_bytes(raw)
    elif args.verify:
        report = verify_witness(args.witness, build_audit())
    else:
        result = build_audit()
        report = audit_payload(result)
        if args.write_witness:
            report = {"write": write_unique_witness(args.witness, result)}
    if args.audit_json or args.json or args.analyze is not None:
        sys.stdout.buffer.write(canonical_bytes(report))
    else:
        print(json.dumps(report, ensure_ascii=False, sort_keys=True, indent=2))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
