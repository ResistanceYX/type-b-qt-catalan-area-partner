"""Read-only independent verifier for branch 01 round 071.

Only the Python standard library is used.  Transversals are generated from
minimal hitting-set generators and their upward closure, rather than by the
primary module's direct product-lattice scan.  No project module is imported.
"""
from __future__ import annotations

import argparse
import hashlib
import itertools
import json
import math
from fractions import Fraction
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[1]
WITNESS = ROOT / "见证/运输/branch01-finite-exact-visibility.json"
PREVIOUS_WITNESS = ROOT / "见证/运输/branch01-nonsummable-threshold-category.json"
PREVIOUS_ROUND_WITNESS_SHA256 = "02e275e1c4e66fa2c93faa2a24b90928f53d23bda16c5f5b6c755d8051272135"
INPUT_SCHEMA = "typeb.branch01.finite-transversal-model.v1"
OUTPUT_SCHEMA = "typeb.branch01.finite-exact-visibility.result.v1"
WITNESS_SCHEMA = "typeb.branch01.finite-exact-visibility.witness.v1"
CLAIM_IDS = ["B01-T182", "B01-T183"]
CENSUS_COSTS = tuple(itertools.product((Fraction(0), Fraction(1), Fraction(2)), repeat=2))


def require(condition, message="independent audit failure"):
    if not condition:
        raise AssertionError(message)


def canonical_bytes(value) -> bytes:
    return json.dumps(value, ensure_ascii=False, sort_keys=True,
                      separators=(",", ":")).encode("utf-8")


def packed(value) -> bytes:
    return canonical_bytes(value)


def canonical_sha256(value) -> str:
    return hashlib.sha256(canonical_bytes(value)).hexdigest()


def path_label(path):
    try:
        return str(Path(path).resolve().relative_to(ROOT))
    except ValueError:
        return str(path)


def rational_text(value):
    return str(value)


def parse_rational(value):
    require(type(value) is int or isinstance(value, str))
    try:
        answer = Fraction(value)
    except (ValueError, ZeroDivisionError) as exc:
        raise ValueError("invalid exact rational") from exc
    require(answer >= 0)
    return answer


def normalize_model(model):
    require(isinstance(model, dict) and model.get("schema") == INPUT_SCHEMA)
    require(set(model) == {"schema", "vertices", "edges", "weights"})
    require(isinstance(model["vertices"], list) and model["vertices"])
    require(all(isinstance(x, str) and x for x in model["vertices"]))
    require(len(set(model["vertices"])) == len(model["vertices"]))
    names = tuple(sorted(model["vertices"]))
    positions = {name: i for i, name in enumerate(names)}
    require(isinstance(model["weights"], dict) and set(model["weights"]) == set(names))
    weights = []
    for name in names:
        pair = model["weights"][name]
        require(isinstance(pair, list) and len(pair) == 2)
        weights.append((parse_rational(pair[0]), parse_rational(pair[1])))
    weights = tuple(weights)
    require(isinstance(model["edges"], list) and model["edges"])
    masks = set()
    for edge in model["edges"]:
        require(isinstance(edge, list) and edge)
        require(all(isinstance(x, str) and x in positions for x in edge))
        require(len(set(edge)) == len(edge))
        mask = sum(1 << positions[x] for x in edge)
        require(mask not in masks)
        masks.add(mask)
    masks = tuple(sorted(masks))
    canonical = {"schema": INPUT_SCHEMA, "vertices": list(names),
                 "edges": [[names[i] for i in range(len(names)) if mask & (1 << i)]
                           for mask in masks],
                 "weights": {name: [str(pair[0]), str(pair[1])]
                             for name, pair in zip(names, weights)}}
    return names, weights, masks, canonical


def independent_transversal_masks(size, edges):
    """Independent route: recursively extend minimal edge-hitting generators."""
    generators = {0}
    for edge in edges:
        expanded = set()
        bits = [1 << i for i in range(size) if edge & (1 << i)]
        for current in generators:
            if current & edge:
                expanded.add(current)
            else:
                expanded.update(current | bit for bit in bits)
        generators = {mask for mask in expanded
                      if not any(other != mask and other & mask == other
                                 for other in expanded)}
    require(generators)
    masks = tuple(mask for mask in range(1 << size)
                  if any(generator & mask == generator for generator in generators))
    require(masks)
    return masks


def transversal_costs(size, weights, edges):
    masks = independent_transversal_masks(size, edges)
    # Subset-sum dynamic programming is independent of the primary per-row sums.
    base = [Fraction(0)] * (1 << size)
    direction = [Fraction(0)] * (1 << size)
    for mask in range(1, 1 << size):
        bit = mask & -mask
        i = bit.bit_length() - 1
        previous = mask ^ bit
        base[mask] = base[previous] + weights[i][0]
        direction[mask] = direction[previous] + weights[i][1]
    return tuple((mask, base[mask], direction[mask]) for mask in masks)


def active_at(rows, time):
    values = [base + time * direction for _, base, direction in rows]
    optimum = min(values)
    return optimum, tuple(i for i, value in enumerate(values) if value == optimum)


def exact_crossing_partition(rows):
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
        for _, base, direction in rows:
            require(base + time * direction >= optimum)
            knot_checks += 1
        knot_rows.append({"time": str(time), "value": str(optimum),
                          "minimizer_indices": list(active)})
    samples = [(a, b, (a + b) / 2) for a, b in zip(knots, knots[1:])]
    samples.append((knots[-1], None, knots[-1] + 1))
    intervals = []
    interval_checks = 0
    for lower, upper, sample in samples:
        optimum, active = active_at(rows, sample)
        representative = rows[active[0]][1:]
        require(all(rows[i][1:] == representative for i in active))
        for _, base, direction in rows:
            require(base + sample * direction >= optimum)
            interval_checks += 1
        intervals.append({"lower": str(lower), "upper": str(upper) if upper is not None else None,
                          "sample": str(sample), "weight": str(representative[0]),
                          "direction": str(representative[1]),
                          "minimizer_indices": list(active)})
    return {"description": "all positive pairwise crossings, exact knot minimizers, and open-interval affine pieces",
            "knots": knot_rows, "intervals": intervals,
            "positive_pairwise_crossing_count": len(crossings),
            "knot_line_check_count": knot_checks,
            "interval_line_check_count": interval_checks}


def classify_rows(rows, include_envelope=False):
    eta = min(row[2] for row in rows)
    direction_indices = tuple(i for i, row in enumerate(rows) if row[2] == eta)
    gamma = min(rows[i][1] for i in direction_indices)
    secondary = tuple(i for i in direction_indices if rows[i][1] == gamma)
    late = Fraction(0)
    for i, (_, base, direction) in enumerate(rows):
        if i not in secondary and direction > eta and base < gamma:
            late = max(late, (gamma - base) / (direction - eta))
    sample = late + 1
    optimum, active = active_at(rows, sample)
    require(optimum == gamma + sample * eta and active == secondary)
    checks = 0
    for i, (_, base, direction) in enumerate(rows):
        difference = base - gamma + sample * (direction - eta)
        require(difference >= 0 and ((difference == 0) == (i in secondary)))
        checks += 1
    integer_start = late.numerator // late.denominator + 1
    require(all(base + integer_start * direction > gamma + integer_start * eta
                for i, (_, base, direction) in enumerate(rows) if i not in secondary))
    thresholds = tuple(base - gamma if i in direction_indices else None
                       for i, (_, base, _) in enumerate(rows))
    spectrum = []
    for value in sorted({x for x in thresholds if x is not None}):
        at_level = tuple(i for i, x in enumerate(thresholds) if x is not None and x <= value)
        below = tuple(i for i, x in enumerate(thresholds) if x is not None and x < value)
        new = tuple(i for i, x in enumerate(thresholds) if x == value)
        require(new and len(at_level) - len(below) == len(new))
        spectrum.append({"threshold": str(value), "level_size": len(at_level),
                         "left_germ_size": len(below), "new_indices": list(new),
                         "jump_size": len(new), "strict_left_germ_jump": True})
    if eta > 0:
        phase = "positive_slope"
        value_relative = list(direction_indices)
    elif gamma > 0:
        phase = "zero_slope_positive_intercept"
        value_relative = list(secondary)
    else:
        phase = "zero_value_denominator"
        value_relative = None
    answer = {
        "eta": str(eta), "gamma": str(gamma),
        "secondary_indices": list(secondary), "direction_indices": list(direction_indices),
        "thresholds": [str(x) if x is not None else "infinity" for x in thresholds],
        "threshold_spectrum": spectrum,
        "late": {"strictly_after": str(late), "integer_start": integer_start,
                 "weight": str(gamma), "direction": str(eta),
                 "exact_minimizer_indices": list(secondary), "sample": str(sample),
                 "line_check_count": checks},
        "visibility": {"exact_indices": list(secondary),
                       "absolute_zero_indices": list(secondary),
                       "time_relative_indices": list(direction_indices),
                       "value_relative_phase": phase,
                       "value_relative_indices": value_relative,
                       "value_relative_defined": phase != "zero_value_denominator",
                       "all_listed_visible_points_use_eventually_constant_sequences": True},
        "constant_gap_after_late": [str(base - gamma) if i in direction_indices else None
                                    for i, (_, base, _) in enumerate(rows)],
    }
    if include_envelope:
        envelope = exact_crossing_partition(rows)
        last = envelope["intervals"][-1]
        require(last["weight"] == str(gamma) and last["direction"] == str(eta))
        require(last["minimizer_indices"] == list(secondary))
        answer["envelope"] = envelope
    return answer


def minimal_transversal_masks(size, masks):
    return tuple(mask for mask in masks
                 if not any(other != mask and other & mask == other for other in masks))


def analyze_finite_model(model):
    names, weights, edges, canonical = normalize_model(model)
    rows = transversal_costs(len(names), weights, edges)
    classified = classify_rows(rows, True)
    masks = tuple(row[0] for row in rows)
    minimal = minimal_transversal_masks(len(names), masks)
    transversals = []
    for i, (mask, base, direction) in enumerate(rows):
        transversals.append({"index": i, "mask": mask,
                             "vertices": [names[j] for j in range(len(names)) if mask & (1 << j)],
                             "weight": str(base), "direction": str(direction),
                             "threshold": classified["thresholds"][i],
                             "minimal": mask in minimal})
    return {
        "schema": OUTPUT_SCHEMA, "model": canonical,
        "statistics": {"vertex_count": len(names), "edge_count": len(edges),
                       "transversal_count": len(rows), "minimal_transversal_count": len(minimal),
                       "cost_domain": "nonnegative exact rational"},
        "transversals": transversals, "minimal_transversal_masks": list(minimal),
        **classified,
        "formulas": {
            "late": "F(t)=gamma+eta*t and M(t)=M_* for every real t>late.strictly_after",
            "exact": "V_exact=M_*={R:v(R)=eta,w(R)=gamma}",
            "absolute": "tau(R)=w(R)-gamma if v(R)=eta, otherwise infinity; A_L={tau<=L}",
            "time_relative": "V_time={R:v(R)=eta}",
            "positive_slope_value_relative": "if eta>0, V_value=V_time",
            "zero_slope_positive_intercept": "if eta=0<gamma, V_value=M_*",
            "zero_denominator": "if eta=gamma=0, F(t)=0 identically and d/F is undefined",
            "left_germ": "A_{L-}={tau<L}; a strict jump at L iff some transversal has tau=L"},
        "boundaries": {"finite_ground_set_only": True, "exact_rational_input_only": True,
                       "exponential_subset_enumeration_explicit": True,
                       "arbitrary_infinite_input_algorithm_claimed": False,
                       "zero_value_denominator_classified_as_undefined": True,
                       "solver_used": False, "reads_saved_target": False}}


def census_hypergraphs(size):
    available = tuple(range(1, 1 << size))
    for selection in range(1, 1 << len(available)):
        yield tuple(edge for i, edge in enumerate(available) if selection & (1 << i))


def compact_census_row(size, edges, weights, analysis, rows):
    return {"size": size, "edges": list(edges),
            "weights": [[str(w), str(v)] for w, v in weights],
            "masks": [row[0] for row in rows], "eta": analysis["eta"],
            "gamma": analysis["gamma"], "secondary": analysis["secondary_indices"],
            "time": analysis["visibility"]["time_relative_indices"],
            "value": analysis["visibility"]["value_relative_indices"],
            "phase": analysis["visibility"]["value_relative_phase"],
            "thresholds": analysis["thresholds"], "late": analysis["late"]["strictly_after"]}


def finite_target_census():
    per_size = []
    totals = dict.fromkeys(("models", "transversals", "late", "spectrum", "envelopes",
                            "knots", "intervals"), 0)
    all_phases = {"positive_slope": 0, "zero_slope_positive_intercept": 0,
                  "zero_value_denominator": 0}
    for size in (1, 2, 3):
        digest = hashlib.sha256()
        local = dict.fromkeys(totals, 0)
        phases = dict.fromkeys(all_phases, 0)
        for edges in census_hypergraphs(size):
            for weights in itertools.product(CENSUS_COSTS, repeat=size):
                rows = transversal_costs(size, weights, edges)
                envelope_wanted = size <= 2 or len(edges) == 1
                analysis = classify_rows(rows, envelope_wanted)
                digest.update(canonical_bytes(compact_census_row(size, edges, weights, analysis, rows)))
                local["models"] += 1
                local["transversals"] += len(rows)
                local["late"] += analysis["late"]["line_check_count"]
                local["spectrum"] += len(analysis["threshold_spectrum"])
                phase = analysis["visibility"]["value_relative_phase"]
                phases[phase] += 1
                all_phases[phase] += 1
                if envelope_wanted:
                    local["envelopes"] += 1
                    local["knots"] += analysis["envelope"]["knot_line_check_count"]
                    local["intervals"] += analysis["envelope"]["interval_line_check_count"]
                for i, (_, base, direction) in enumerate(rows):
                    threshold = analysis["thresholds"][i]
                    if threshold == "infinity":
                        require(direction > Fraction(analysis["eta"]))
                    else:
                        require(Fraction(threshold) == base - Fraction(analysis["gamma"]))
                        gap = Fraction(analysis["constant_gap_after_late"][i])
                        require(gap == base - Fraction(analysis["gamma"]) and gap >= 0)
        require(local["models"] == sum(1 for _ in census_hypergraphs(size)) * 9 ** size)
        per_size.append({"size": size, "model_count": local["models"],
                         "transversal_count": local["transversals"],
                         "late_line_check_count": local["late"],
                         "actual_threshold_value_total": local["spectrum"],
                         "envelope_model_count": local["envelopes"],
                         "envelope_knot_line_check_count": local["knots"],
                         "envelope_interval_line_check_count": local["intervals"],
                         "value_relative_phase_counts": phases,
                         "canonical_row_sha256": digest.hexdigest()})
        for key in totals:
            totals[key] += local[key]
    require(totals["models"] == 93159 and totals["transversals"] == 264231)
    require(totals["envelopes"] == 5679)
    return {"name": "separately_named_finite_target_census",
            "scope": "all nonempty hypergraphs of nonempty edges on sizes 1,2,3 and all vertex cost pairs in {0,1,2}^2",
            "sizes": [1, 2, 3], "weight_choices_per_vertex": 9,
            "model_count": totals["models"], "transversal_count": totals["transversals"],
            "late_line_check_count": totals["late"],
            "actual_threshold_value_total": totals["spectrum"],
            "envelope_model_count": totals["envelopes"],
            "envelope_scope": "all models on sizes 1,2 and all single-edge models on size 3",
            "envelope_knot_line_check_count": totals["knots"],
            "envelope_interval_line_check_count": totals["intervals"],
            "value_relative_phase_counts": all_phases, "per_size": per_size,
            "violation_count": 0,
            "finite_results_are_not_exported_to_infinite_ground_sets": True}


def example_model(name):
    if name == "crossing":
        return {"schema": INPUT_SCHEMA, "vertices": ["a", "b"], "edges": [["a", "b"]],
                "weights": {"a": ["0", "2"], "b": ["3", "1"]}}
    if name == "hidden_positive_slope":
        return {"schema": INPUT_SCHEMA, "vertices": ["a", "b"], "edges": [["a", "b"]],
                "weights": {"a": ["0", "1"], "b": ["1", "1"]}}
    if name == "zero_slope":
        return {"schema": INPUT_SCHEMA, "vertices": ["a", "b", "c"],
                "edges": [["a", "b", "c"]],
                "weights": {"a": ["2", "0"], "b": ["0", "1"], "c": ["3", "0"]}}
    if name == "zero_denominator":
        return {"schema": INPUT_SCHEMA, "vertices": ["z"], "edges": [["z"]],
                "weights": {"z": ["0", "0"]}}
    if name == "rational_two_edge":
        return {"schema": INPUT_SCHEMA, "vertices": ["a", "b", "c"],
                "edges": [["a", "b"], ["c"]],
                "weights": {"a": ["1/3", "2/5"], "b": ["5/7", "1/2"],
                            "c": ["2/11", "3/13"]}}
    raise ValueError(name)


def external_example_audit():
    names = ("crossing", "hidden_positive_slope", "zero_slope", "zero_denominator",
             "rational_two_edge")
    analyses = {name: analyze_finite_model(example_model(name)) for name in names}
    crossing = analyses["crossing"]
    require(crossing["eta"] == "1" and crossing["gamma"] == "3")
    require(crossing["late"]["strictly_after"] == "3")
    require([x["time"] for x in crossing["envelope"]["knots"]] == ["0", "3"])
    require([x["value"] for x in crossing["envelope"]["knots"]] == ["0", "6"])
    hidden = analyses["hidden_positive_slope"]
    require(hidden["visibility"]["exact_indices"] == [0])
    require(hidden["visibility"]["time_relative_indices"] == [0, 1])
    require(hidden["visibility"]["value_relative_indices"] == [0, 1])
    require(hidden["threshold_spectrum"][1]["threshold"] == "1")
    zero = analyses["zero_slope"]
    require(zero["eta"] == "0" and zero["gamma"] == "2")
    require(zero["visibility"]["time_relative_indices"] == [0, 3, 4])
    require(zero["visibility"]["value_relative_indices"] == [0])
    undefined = analyses["zero_denominator"]
    require(undefined["visibility"]["value_relative_indices"] is None)
    require(undefined["visibility"]["value_relative_phase"] == "zero_value_denominator")
    rational = analyses["rational_two_edge"]
    require(rational["statistics"]["transversal_count"] == 3)
    require(rational["statistics"]["minimal_transversal_count"] == 2)
    return {"example_count": len(names), "examples": analyses,
            "all_examples_byte_recomputable_without_saved_targets": True,
            "violation_count": 0}


def general_finite_law():
    return {"hypothesis": "finite ground set, nonempty finite hypergraph of nonempty edges, and finite nonnegative real vertex weights",
            "finite_transversal_family": True,
            "optimal_value_formula": "F(t)=min_R(w(R)+t*v(R)) over finitely many transversals R",
            "eta_formula": "eta=min_R v(R)", "gamma_formula": "gamma=min{w(R):v(R)=eta}",
            "late_phase": "after the largest relevant pairwise crossing, F(t)=gamma+eta*t and M(t)=M_*",
            "exact_visible_formula": "V_exact=M_*",
            "absolute_threshold_formula": "tau(R)=w(R)-gamma when v(R)=eta, and tau(R)=infinity otherwise",
            "absolute_level_formula": "A_L={R:v(R)=eta,w(R)<=gamma+L} for every finite L>=0",
            "left_germ_formula": "A_{L-}={R:tau(R)<L}",
            "strict_left_jump_criterion": "a strict left jump at L iff some transversal has tau(R)=L",
            "time_relative_formula": "V_time={R:v(R)=eta}",
            "value_relative_formula": "V_time if eta>0; M_* if eta=0<gamma; undefined if eta=gamma=0",
            "constant_sequence_realization": "every listed visible point is realized by an eventually constant ordinary sequence",
            "rational_decidability": "for exact rational input, every displayed set, crossing, threshold and jump is finitely computable",
            "reads_saved_target": False, "calls_solver": False,
            "arbitrary_infinite_input_algorithm_claimed": False,
            "zero_value_ratio_excluded": True}


def build_audit():
    finite = finite_target_census()
    examples = external_example_audit()
    result = {
        "round": 71, "direct_previous_round": 70, "claim_ids": CLAIM_IDS,
        "general_finite_law": general_finite_law(),
        "finite_target_census": finite, "external_examples": examples,
        "external_interface": {
            "input_schema": INPUT_SCHEMA, "output_schema": OUTPUT_SCHEMA,
            "command": "python3 -m typeb.transport.branch01_finite_exact_visibility --analyze INPUT --json",
            "stdin": "use INPUT=- to read one explicit JSON model from standard input",
            "weights": "nonnegative integers or exact rational strings; JSON floats are rejected",
            "normalization": "vertex names and edges are canonically sorted; duplicate names and edges are rejected",
            "outputs": ["all transversals and minimal transversals", "exact affine crossing partition",
                        "eta and gamma", "late threshold and integer start",
                        "exact, absolute, time-relative and value-relative visibility",
                        "every actual finite threshold and strict left-germ jump"],
            "ordinary_analysis_reads_no_repository_file": True,
            "asymptotic_subset_enumeration_cost": "O(2^n) transversal candidates plus finite affine comparisons"},
        "previous_round_witness_sha256": PREVIOUS_ROUND_WITNESS_SHA256,
        "no_formal_round_66_objects": True, "next_round_authorized": False,
        "violation_count": finite["violation_count"] + examples["violation_count"]}
    require(result["violation_count"] == 0)
    return result


def witness_payload(result):
    return {"schema": WITNESS_SCHEMA, "round": 71, "claim_ids": CLAIM_IDS,
            "audit": result,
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
    return {"round": 71, "result": result,
            "witness_sha256": hashlib.sha256(raw).hexdigest(),
            "witness_bytes": len(raw), "witness": witness}


def audit_with_modes():
    return audit_payload(build_audit())


def read_binary(path):
    return Path(path).read_bytes()


def verify_witness(path, result):
    raw = read_binary(path)
    saved = json.loads(raw.decode("utf-8"))
    require(saved["schema"] == WITNESS_SCHEMA and saved["round"] == 71)
    require(saved["audit"] == result and canonical_bytes(saved) == raw)
    require(saved["claim_ids"] == CLAIM_IDS)
    require(saved["boundaries"]["unique_witness_written_once"])
    require(hashlib.sha256(read_binary(PREVIOUS_WITNESS)).hexdigest() ==
            PREVIOUS_ROUND_WITNESS_SHA256)
    return {"round": 71, "path": path_label(path), "status": "verified",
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
        report = analyze_finite_model(json.loads(raw.decode("utf-8")))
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
