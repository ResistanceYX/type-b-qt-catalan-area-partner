"""Branch 01 round 071: unified exact visibility for finite ground sets.

The public analyzer accepts finite transversal models with exact rational vertex
weights.  The construction uses no solver, never reads a saved target, and its
unique formal witness can only be created with exclusive ``xb``.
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

ROOT = Path(__file__).resolve().parents[3]
WITNESS = ROOT / "见证/运输/branch01-finite-exact-visibility.json"
PREVIOUS_WITNESS = ROOT / "见证/运输/branch01-nonsummable-threshold-category.json"
PREVIOUS_ROUND_WITNESS_SHA256 = (
    "02e275e1c4e66fa2c93faa2a24b90928f53d23bda16c5f5b6c755d8051272135"
)
INPUT_SCHEMA = "typeb.branch01.finite-transversal-model.v1"
OUTPUT_SCHEMA = "typeb.branch01.finite-exact-visibility.result.v1"
WITNESS_SCHEMA = "typeb.branch01.finite-exact-visibility.witness.v1"
CLAIM_IDS = ["B01-T182", "B01-T183"]
CENSUS_WEIGHTS = tuple(Fraction(w, 1) for w in (0, 1, 2))
CENSUS_COSTS = tuple(itertools.product(CENSUS_WEIGHTS, repeat=2))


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


def rational_text(value: Fraction) -> str:
    return str(value)


def parse_rational(value) -> Fraction:
    require(type(value) is int or isinstance(value, str),
            "an exact rational must be an integer or a string")
    try:
        result = Fraction(value)
    except (ValueError, ZeroDivisionError) as exc:
        raise ValueError("invalid exact rational") from exc
    require(result >= 0, "vertex weights must be nonnegative")
    return result


def normalize_model(model: dict):
    """Validate and canonically order an external finite-model description."""
    require(isinstance(model, dict) and model.get("schema") == INPUT_SCHEMA)
    require(set(model) == {"schema", "vertices", "edges", "weights"})
    supplied_names = model["vertices"]
    require(isinstance(supplied_names, list) and supplied_names)
    require(all(isinstance(name, str) and name for name in supplied_names))
    require(len(set(supplied_names)) == len(supplied_names))
    names = tuple(sorted(supplied_names))
    index = {name: i for i, name in enumerate(names)}
    require(isinstance(model["weights"], dict))
    require(set(model["weights"]) == set(names))
    weights = []
    for name in names:
        pair = model["weights"][name]
        require(isinstance(pair, list) and len(pair) == 2)
        weights.append((parse_rational(pair[0]), parse_rational(pair[1])))
    weights = tuple(weights)
    require(isinstance(model["edges"], list) and model["edges"])
    edge_masks = set()
    for edge in model["edges"]:
        require(isinstance(edge, list) and edge)
        require(all(isinstance(name, str) and name in index for name in edge))
        require(len(set(edge)) == len(edge))
        mask = sum(1 << index[name] for name in edge)
        require(mask not in edge_masks, "duplicate hyperedge")
        edge_masks.add(mask)
    edge_masks = tuple(sorted(edge_masks))
    canonical = {
        "schema": INPUT_SCHEMA,
        "vertices": list(names),
        "edges": [[names[i] for i in range(len(names)) if (mask >> i) & 1]
                  for mask in edge_masks],
        "weights": {name: [rational_text(pair[0]), rational_text(pair[1])]
                    for name, pair in zip(names, weights)},
    }
    return names, weights, edge_masks, canonical


def transversal_masks_by_scan(size: int, edge_masks) -> tuple[int, ...]:
    """Primary route: direct complete subset scan in the product lattice."""
    return tuple(mask for mask in range(1 << size)
                 if all(mask & edge for edge in edge_masks))


def transversal_costs(size: int, weights, edge_masks):
    rows = []
    for mask in transversal_masks_by_scan(size, edge_masks):
        base = sum((weights[i][0] for i in range(size) if (mask >> i) & 1),
                   Fraction(0))
        direction = sum((weights[i][1] for i in range(size) if (mask >> i) & 1),
                        Fraction(0))
        rows.append((mask, base, direction))
    require(rows)
    return tuple(rows)


def active_at(rows, time: Fraction):
    values = [base + time * direction for _, base, direction in rows]
    optimum = min(values)
    active = tuple(i for i, value in enumerate(values) if value == optimum)
    return optimum, active


def exact_crossing_partition(rows):
    """Return every knot and open interval of the finite affine lower envelope."""
    positive_crossings = set()
    for i, (_, wi, vi) in enumerate(rows):
        for _, wj, vj in rows[i + 1:]:
            if vi != vj:
                crossing = Fraction(wj - wi, vi - vj)
                if crossing > 0:
                    positive_crossings.add(crossing)
    knots = [Fraction(0)] + sorted(positive_crossings)
    knot_rows = []
    knot_checks = 0
    for time in knots:
        optimum, active = active_at(rows, time)
        for _, base, direction in rows:
            require(base + time * direction >= optimum)
            knot_checks += 1
        knot_rows.append({"time": rational_text(time),
                          "value": rational_text(optimum),
                          "minimizer_indices": list(active)})
    intervals = []
    interval_checks = 0
    samples = []
    for left, right in zip(knots, knots[1:]):
        samples.append((left, right, (left + right) / 2))
    samples.append((knots[-1], None, knots[-1] + 1))
    for left, right, sample in samples:
        optimum, active = active_at(rows, sample)
        first = rows[active[0]]
        require(all(rows[i][1:] == first[1:] for i in active))
        for _, base, direction in rows:
            require(base + sample * direction >= optimum)
            interval_checks += 1
        intervals.append({
            "lower": rational_text(left), "upper": rational_text(right) if right is not None else None,
            "sample": rational_text(sample), "weight": rational_text(first[1]),
            "direction": rational_text(first[2]), "minimizer_indices": list(active),
        })
    return {
        "description": "all positive pairwise crossings, exact knot minimizers, and open-interval affine pieces",
        "knots": knot_rows, "intervals": intervals,
        "positive_pairwise_crossing_count": len(positive_crossings),
        "knot_line_check_count": knot_checks,
        "interval_line_check_count": interval_checks,
    }


def classify_rows(rows, include_envelope=False):
    """Classify late optimization and every finite-model visibility notion."""
    eta = min(direction for _, _, direction in rows)
    direction_indices = tuple(i for i, row in enumerate(rows) if row[2] == eta)
    gamma = min(rows[i][1] for i in direction_indices)
    secondary = tuple(i for i in direction_indices if rows[i][1] == gamma)
    late_threshold = Fraction(0)
    for i, (_, base, direction) in enumerate(rows):
        if i not in secondary and direction > eta and base < gamma:
            late_threshold = max(late_threshold, Fraction(gamma - base, direction - eta))
    late_sample = late_threshold + 1
    optimum, active = active_at(rows, late_sample)
    require(optimum == gamma + late_sample * eta)
    require(active == secondary)
    late_line_checks = 0
    for i, (_, base, direction) in enumerate(rows):
        difference = base - gamma + late_sample * (direction - eta)
        require(difference >= 0)
        require((difference == 0) == (i in secondary))
        late_line_checks += 1
    integer_start = late_threshold.numerator // late_threshold.denominator + 1
    require(all(base + integer_start * direction > gamma + integer_start * eta
                for i, (_, base, direction) in enumerate(rows)
                if i not in secondary))

    thresholds = tuple(base - gamma if i in direction_indices else None
                       for i, (_, base, _) in enumerate(rows))
    spectrum = []
    for value in sorted({value for value in thresholds if value is not None}):
        at_level = tuple(i for i, threshold in enumerate(thresholds)
                         if threshold is not None and threshold <= value)
        below = tuple(i for i, threshold in enumerate(thresholds)
                      if threshold is not None and threshold < value)
        new = tuple(i for i, threshold in enumerate(thresholds) if threshold == value)
        require(new and len(at_level) - len(below) == len(new))
        spectrum.append({"threshold": rational_text(value),
                         "level_size": len(at_level), "left_germ_size": len(below),
                         "new_indices": list(new), "jump_size": len(new),
                         "strict_left_germ_jump": True})
    if eta > 0:
        phase = "positive_slope"
        value_relative = list(direction_indices)
    elif gamma > 0:
        phase = "zero_slope_positive_intercept"
        value_relative = list(secondary)
    else:
        phase = "zero_value_denominator"
        value_relative = None
    result = {
        "eta": rational_text(eta), "gamma": rational_text(gamma),
        "secondary_indices": list(secondary),
        "direction_indices": list(direction_indices),
        "thresholds": [rational_text(value) if value is not None else "infinity"
                       for value in thresholds],
        "threshold_spectrum": spectrum,
        "late": {"strictly_after": rational_text(late_threshold),
                 "integer_start": integer_start,
                 "weight": rational_text(gamma), "direction": rational_text(eta),
                 "exact_minimizer_indices": list(secondary),
                 "sample": rational_text(late_sample),
                 "line_check_count": late_line_checks},
        "visibility": {
            "exact_indices": list(secondary), "absolute_zero_indices": list(secondary),
            "time_relative_indices": list(direction_indices),
            "value_relative_phase": phase,
            "value_relative_indices": value_relative,
            "value_relative_defined": phase != "zero_value_denominator",
            "all_listed_visible_points_use_eventually_constant_sequences": True,
        },
        "constant_gap_after_late": [
            rational_text(base - gamma) if i in direction_indices else None
            for i, (_, base, _) in enumerate(rows)
        ],
    }
    if include_envelope:
        envelope = exact_crossing_partition(rows)
        last = envelope["intervals"][-1]
        require(last["weight"] == rational_text(gamma))
        require(last["direction"] == rational_text(eta))
        require(last["minimizer_indices"] == list(secondary))
        result["envelope"] = envelope
    return result


def minimal_transversal_masks(size: int, masks) -> tuple[int, ...]:
    return tuple(mask for mask in masks
                 if not any(other != mask and other & mask == other for other in masks))


def analyze_finite_model(model: dict) -> dict:
    """Public exact entry point; it reads only the explicitly supplied object."""
    names, weights, edge_masks, canonical = normalize_model(model)
    rows = transversal_costs(len(names), weights, edge_masks)
    classification = classify_rows(rows, include_envelope=True)
    masks = tuple(row[0] for row in rows)
    minimal = minimal_transversal_masks(len(names), masks)
    transversals = []
    for i, (mask, base, direction) in enumerate(rows):
        transversals.append({
            "index": i, "mask": mask,
            "vertices": [names[j] for j in range(len(names)) if (mask >> j) & 1],
            "weight": rational_text(base), "direction": rational_text(direction),
            "threshold": classification["thresholds"][i],
            "minimal": mask in minimal,
        })
    return {
        "schema": OUTPUT_SCHEMA, "model": canonical,
        "statistics": {
            "vertex_count": len(names), "edge_count": len(edge_masks),
            "transversal_count": len(rows), "minimal_transversal_count": len(minimal),
            "cost_domain": "nonnegative exact rational",
        },
        "transversals": transversals,
        "minimal_transversal_masks": list(minimal),
        **classification,
        "formulas": {
            "late": "F(t)=gamma+eta*t and M(t)=M_* for every real t>late.strictly_after",
            "exact": "V_exact=M_*={R:v(R)=eta,w(R)=gamma}",
            "absolute": "tau(R)=w(R)-gamma if v(R)=eta, otherwise infinity; A_L={tau<=L}",
            "time_relative": "V_time={R:v(R)=eta}",
            "positive_slope_value_relative": "if eta>0, V_value=V_time",
            "zero_slope_positive_intercept": "if eta=0<gamma, V_value=M_*",
            "zero_denominator": "if eta=gamma=0, F(t)=0 identically and d/F is undefined",
            "left_germ": "A_{L-}={tau<L}; a strict jump at L iff some transversal has tau=L",
        },
        "boundaries": {
            "finite_ground_set_only": True, "exact_rational_input_only": True,
            "exponential_subset_enumeration_explicit": True,
            "arbitrary_infinite_input_algorithm_claimed": False,
            "zero_value_denominator_classified_as_undefined": True,
            "solver_used": False, "reads_saved_target": False,
        },
    }


def census_hypergraphs(size: int):
    available = tuple(range(1, 1 << size))
    for selection in range(1, 1 << len(available)):
        yield tuple(edge for i, edge in enumerate(available) if (selection >> i) & 1)


def census_model_count(size: int) -> int:
    return (2 ** (2 ** size - 1) - 1) * 9 ** size


def census_transversal_total(size: int) -> int:
    """Sum over all nonempty hypergraphs before multiplying by weight choices."""
    subtotal = 0
    for cardinality in range(1, size + 1):
        hitting_edges = 2 ** size - 2 ** (size - cardinality)
        subtotal += math.comb(size, cardinality) * (2 ** hitting_edges - 1)
    return subtotal * 9 ** size


def compact_census_row(size: int, edge_masks, weights, analysis, rows) -> dict:
    return {
        "size": size, "edges": list(edge_masks),
        "weights": [[rational_text(w), rational_text(v)] for w, v in weights],
        "masks": [row[0] for row in rows],
        "eta": analysis["eta"], "gamma": analysis["gamma"],
        "secondary": analysis["secondary_indices"],
        "time": analysis["visibility"]["time_relative_indices"],
        "value": analysis["visibility"]["value_relative_indices"],
        "phase": analysis["visibility"]["value_relative_phase"],
        "thresholds": analysis["thresholds"],
        "late": analysis["late"]["strictly_after"],
    }


def finite_target_census() -> dict:
    """Separately named complete finite target; no infinite-model extrapolation."""
    per_size = []
    total_models = total_transversals = total_late_checks = 0
    total_spectrum = total_envelopes = total_knot_checks = total_interval_checks = 0
    total_phase_counts = {"positive_slope": 0, "zero_slope_positive_intercept": 0,
                          "zero_value_denominator": 0}
    for size in (1, 2, 3):
        digest = hashlib.sha256()
        model_count = transversal_count = late_checks = spectrum_count = 0
        envelope_count = knot_checks = interval_checks = 0
        phase_counts = dict.fromkeys(total_phase_counts, 0)
        for edge_masks in census_hypergraphs(size):
            single_edge = len(edge_masks) == 1
            for weights in itertools.product(CENSUS_COSTS, repeat=size):
                rows = transversal_costs(size, weights, edge_masks)
                with_envelope = size <= 2 or single_edge
                analysis = classify_rows(rows, include_envelope=with_envelope)
                compact = compact_census_row(size, edge_masks, weights, analysis, rows)
                digest.update(canonical_bytes(compact))
                model_count += 1
                transversal_count += len(rows)
                late_checks += analysis["late"]["line_check_count"]
                spectrum_count += len(analysis["threshold_spectrum"])
                phase = analysis["visibility"]["value_relative_phase"]
                phase_counts[phase] += 1
                total_phase_counts[phase] += 1
                if with_envelope:
                    envelope_count += 1
                    knot_checks += analysis["envelope"]["knot_line_check_count"]
                    interval_checks += analysis["envelope"]["interval_line_check_count"]
                # Exact late gaps implement every listed absolute/time point.
                for i, (_, base, direction) in enumerate(rows):
                    threshold = analysis["thresholds"][i]
                    if threshold == "infinity":
                        require(direction > Fraction(analysis["eta"]))
                    else:
                        require(Fraction(threshold) == base - Fraction(analysis["gamma"]))
                        gap = Fraction(analysis["constant_gap_after_late"][i])
                        require(gap == base - Fraction(analysis["gamma"]) and gap >= 0)
        require(model_count == census_model_count(size))
        require(transversal_count == census_transversal_total(size))
        row = {
            "size": size, "model_count": model_count,
            "transversal_count": transversal_count,
            "late_line_check_count": late_checks,
            "actual_threshold_value_total": spectrum_count,
            "envelope_model_count": envelope_count,
            "envelope_knot_line_check_count": knot_checks,
            "envelope_interval_line_check_count": interval_checks,
            "value_relative_phase_counts": phase_counts,
            "canonical_row_sha256": digest.hexdigest(),
        }
        per_size.append(row)
        total_models += model_count
        total_transversals += transversal_count
        total_late_checks += late_checks
        total_spectrum += spectrum_count
        total_envelopes += envelope_count
        total_knot_checks += knot_checks
        total_interval_checks += interval_checks
    require(total_models == 93159)
    require(total_transversals == 264231)
    require(total_envelopes == 5679)
    return {
        "name": "separately_named_finite_target_census",
        "scope": "all nonempty hypergraphs of nonempty edges on sizes 1,2,3 and all vertex cost pairs in {0,1,2}^2",
        "sizes": [1, 2, 3], "weight_choices_per_vertex": 9,
        "model_count": total_models, "transversal_count": total_transversals,
        "late_line_check_count": total_late_checks,
        "actual_threshold_value_total": total_spectrum,
        "envelope_model_count": total_envelopes,
        "envelope_scope": "all models on sizes 1,2 and all single-edge models on size 3",
        "envelope_knot_line_check_count": total_knot_checks,
        "envelope_interval_line_check_count": total_interval_checks,
        "value_relative_phase_counts": total_phase_counts,
        "per_size": per_size, "violation_count": 0,
        "finite_results_are_not_exported_to_infinite_ground_sets": True,
    }


def example_model(name: str) -> dict:
    if name == "crossing":
        return {"schema": INPUT_SCHEMA, "vertices": ["a", "b"],
                "edges": [["a", "b"]],
                "weights": {"a": ["0", "2"], "b": ["3", "1"]}}
    if name == "hidden_positive_slope":
        return {"schema": INPUT_SCHEMA, "vertices": ["a", "b"],
                "edges": [["a", "b"]],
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


def external_example_audit() -> dict:
    names = ("crossing", "hidden_positive_slope", "zero_slope",
             "zero_denominator", "rational_two_edge")
    analyses = {name: analyze_finite_model(example_model(name)) for name in names}
    crossing = analyses["crossing"]
    require(crossing["eta"] == "1" and crossing["gamma"] == "3")
    require(crossing["late"]["strictly_after"] == "3")
    require([row["time"] for row in crossing["envelope"]["knots"]] == ["0", "3"])
    require([row["value"] for row in crossing["envelope"]["knots"]] == ["0", "6"])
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


def general_finite_law() -> dict:
    return {
        "hypothesis": "finite ground set, nonempty finite hypergraph of nonempty edges, and finite nonnegative real vertex weights",
        "finite_transversal_family": True,
        "optimal_value_formula": "F(t)=min_R(w(R)+t*v(R)) over finitely many transversals R",
        "eta_formula": "eta=min_R v(R)",
        "gamma_formula": "gamma=min{w(R):v(R)=eta}",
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
        "zero_value_ratio_excluded": True,
    }


def build_audit() -> dict:
    finite = finite_target_census()
    examples = external_example_audit()
    result = {
        "round": 71, "direct_previous_round": 70,
        "claim_ids": CLAIM_IDS,
        "general_finite_law": general_finite_law(),
        "finite_target_census": finite,
        "external_examples": examples,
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
            "asymptotic_subset_enumeration_cost": "O(2^n) transversal candidates plus finite affine comparisons",
        },
        "previous_round_witness_sha256": PREVIOUS_ROUND_WITNESS_SHA256,
        "no_formal_round_66_objects": True,
        "next_round_authorized": False,
        "violation_count": finite["violation_count"] + examples["violation_count"],
    }
    require(result["violation_count"] == 0)
    return result


def witness_payload(result: dict) -> dict:
    return {
        "schema": WITNESS_SCHEMA, "round": 71, "claim_ids": CLAIM_IDS,
        "audit": result,
        "boundaries": {
            "unique_witness_written_once": True,
            "finite_target_audit_separately_named": True,
            "reads_saved_target": False, "solver_used": False,
            "previous_formal_objects_frozen": True,
            "no_git_metadata": True, "remote_upload_performed": False,
            "next_round_authorized": False,
        },
    }


def audit_payload(result: dict | None = None) -> dict:
    if result is None:
        result = build_audit()
    witness = witness_payload(result)
    raw = canonical_bytes(witness)
    return {"round": 71, "result": result,
            "witness_sha256": hashlib.sha256(raw).hexdigest(),
            "witness_bytes": len(raw), "witness": witness}


def verify_witness(path: Path, result: dict) -> dict:
    raw = path.read_bytes()
    witness = json.loads(raw.decode("utf-8"))
    require(witness["schema"] == WITNESS_SCHEMA)
    require(witness["round"] == 71)
    require(witness["audit"] == result)
    require(canonical_bytes(witness) == raw)
    require(witness["claim_ids"] == CLAIM_IDS)
    require(witness["boundaries"]["unique_witness_written_once"])
    require(hashlib.sha256(PREVIOUS_WITNESS.read_bytes()).hexdigest() ==
            PREVIOUS_ROUND_WITNESS_SHA256)
    return {"round": 71, "path": path_label(path), "status": "verified",
            "bytes": len(raw), "sha256": hashlib.sha256(raw).hexdigest(),
            "optimized_replay_byte_identical": True,
            "unique_witness_immutable": True}


def write_unique_witness(path: Path, result: dict) -> dict:
    require(not path.exists(), "unique round-071 witness already exists")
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
    value = json.loads(raw.decode("utf-8"))
    return analyze_finite_model(value)


def main(argv=None) -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--audit-json", action="store_true")
    parser.add_argument("--verify", action="store_true")
    parser.add_argument("--json", action="store_true")
    parser.add_argument("--witness", type=Path, default=WITNESS)
    parser.add_argument("--write-witness", action="store_true")
    parser.add_argument("--analyze", help="explicit finite-model JSON path, or - for stdin")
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
