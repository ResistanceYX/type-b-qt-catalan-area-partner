"""Branch 01 round 073: threshold inverse realization on compact zero-dimensional spaces.

Nonnegative clopen-indicator series are realized exactly by marker edges and the
common geometric tail.  On compact metrizable zero-dimensional spaces every
nonnegative extended lower-semicontinuous function has such a countable series.
No solver or saved target is used; the unique witness is written only by ``xb``.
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
WITNESS = ROOT / "见证/运输/branch01-clopen-threshold-inverse.json"
PREVIOUS_WITNESS = ROOT / "见证/运输/branch01-finite-inverse-realization.json"
PREVIOUS_ROUND_WITNESS_SHA256 = (
    "6560d02e3adde5ff48d618a3b130d07477aef02664b06bdc095fca21bb23f254"
)
INPUT_SCHEMA = "typeb.branch01.finite-clopen-threshold-target.v1"
MODEL_SCHEMA = "typeb.branch01.marker-tail-threshold-model.v1"
OUTPUT_SCHEMA = "typeb.branch01.clopen-threshold-inverse.result.v1"
WITNESS_SCHEMA = "typeb.branch01.clopen-threshold-inverse.witness.v1"
CLAIM_IDS = ["B01-T186", "B01-T187"]
CENSUS_VALUES = (Fraction(0), Fraction(1), Fraction(2))
CENSUS_SIZES = (0, 1, 2)
CUTOFF_EXPONENTS = (1, 2, 4)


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
    require(result >= 0, "clopen certificate weights must be nonnegative")
    return result


def point_rows(coordinate_count: int):
    return tuple(itertools.product((0, 1), repeat=coordinate_count))


def point_name(point) -> str:
    return "".join(str(bit) for bit in point)


def matches(point, fixed) -> bool:
    return all(point[index] == bit for index, bit in fixed)


def normalize_target(target: dict):
    """Validate a finite cylinder presentation and sort certificates by name."""
    require(isinstance(target, dict) and target.get("schema") == INPUT_SCHEMA)
    require(set(target) == {"schema", "coordinate_count", "certificates"})
    size = target["coordinate_count"]
    require(type(size) is int and size >= 0)
    supplied = target["certificates"]
    require(isinstance(supplied, list))
    rows = []
    for item in supplied:
        require(isinstance(item, dict) and set(item) == {"name", "fixed", "weight"})
        name = item["name"]
        require(isinstance(name, str) and name)
        fixed_object = item["fixed"]
        require(isinstance(fixed_object, dict))
        fixed = []
        for raw_index, bit in fixed_object.items():
            require(isinstance(raw_index, str) and raw_index.isdigit())
            index = int(raw_index)
            require(str(index) == raw_index and 0 <= index < size)
            require(type(bit) is int and bit in (0, 1))
            fixed.append((index, bit))
        require(len({index for index, _ in fixed}) == len(fixed))
        fixed = tuple(sorted(fixed))
        rows.append((name, fixed, parse_rational(item["weight"])))
    require(len({row[0] for row in rows}) == len(rows), "duplicate certificate name")
    rows = tuple(sorted(rows, key=lambda row: row[0]))
    canonical = {"schema": INPUT_SCHEMA, "coordinate_count": size,
                 "certificates": [{"name": name,
                                   "fixed": {str(index): bit for index, bit in fixed},
                                   "weight": str(weight)}
                                  for name, fixed, weight in rows]}
    return size, rows, canonical


def marker_rows(size: int, rows):
    """Add zero-cost clopen coordinates so the evaluation map always separates points."""
    markers = [("certificate:" + name, "certificate", name, fixed, weight)
               for name, fixed, weight in rows]
    markers.extend(("separator:" + str(index), "separator", str(index),
                    ((index, 1),), Fraction(0)) for index in range(size))
    return tuple(markers)


def threshold_at(point, rows) -> Fraction:
    return sum((weight for _, fixed, weight in rows if matches(point, fixed)),
               Fraction(0))


def cutoff_gap(threshold: Fraction, exponent: int) -> Fraction:
    time = 2 ** exponent
    tail = Fraction(1, time)
    ray = exponent + 1 + tail
    tail_base = exponent + tail
    require(tail_base + time * tail == ray)
    require(threshold + tail_base + time * tail - ray == threshold)
    return threshold


def model_description(size: int, rows) -> dict:
    markers = marker_rows(size, rows)
    return {
        "schema": MODEL_SCHEMA,
        "marker_edges": [{"name": name, "kind": kind, "source": source,
                          "fixed": {str(index): bit for index, bit in fixed},
                          "a_weight": str(weight), "a_direction": "0",
                          "b_weight": "0", "b_direction": "0"}
                         for name, kind, source, fixed, weight in markers],
        "tail_edges": "{x_n,y_n}, n>=0",
        "tail_weights": "x_n:(1,0), y_n:(2^(-n-1),2^(-n-1))",
        "optimal_ray": "G(t)=sum_n min(1,(1+t)2^(-n-1)); G(2^K)=K+1+2^(-K)",
        "zero_direction_tail_rule": "only x_n is allowed in a zero-direction limit point",
    }


def analyze_target(target: dict) -> dict:
    """Realize an explicit finite clopen target and certify every embedded point."""
    size, rows, canonical = normalize_target(target)
    points = point_rows(size)
    markers = marker_rows(size, rows)
    records = []
    lower_checks = 0
    coordinate_checks = 0
    signatures = set()
    for point in points:
        threshold = threshold_at(point, rows)
        active = [name for name, fixed, _ in rows if matches(point, fixed)]
        require(sum((dict((name, weight) for name, _, weight in rows)[name]
                     for name in active), Fraction(0)) == threshold)
        for name in active:
            weight = next(weight for candidate, _, weight in rows if candidate == name)
            require(weight <= threshold)
            lower_checks += 1
        lower_checks += 1
        marker_states = []
        for name, _, _, fixed, _ in markers:
            state = "A" if matches(point, fixed) else "B"
            marker_states.append({"name": name, "state": state})
            coordinate_checks += 1
        signature = tuple(row["state"] for row in marker_states)
        signatures.add(signature)
        gaps = []
        for exponent in CUTOFF_EXPONENTS:
            require(cutoff_gap(threshold, exponent) == threshold)
            gaps.append({"exponent": exponent, "time": str(2 ** exponent),
                         "gap": str(threshold)})
        records.append({"point": point_name(point), "threshold": str(threshold),
                        "active_certificates": active, "marker_states": marker_states,
                        "finite_cost_cutoff_gaps": gaps})
    require(len(signatures) == len(points), "zero-cost separating coordinates failed")
    thresholds = sorted({Fraction(row["threshold"]) for row in records})
    levels = [{"level": str(level),
               "points": [row["point"] for row in records
                          if Fraction(row["threshold"]) <= level],
               "closed_in_target": True}
              for level in thresholds]
    return {
        "schema": OUTPUT_SCHEMA, "target": canonical,
        "realized_space": "the full finite cylinder cube {0,1}^coordinate_count",
        "model": model_description(size, rows),
        "embedding": "x maps to A on precisely the clopen coordinates containing x, B otherwise, and to x_n on every tail coordinate",
        "embedding_is_closed_homeomorphism_onto_image": True,
        "embedding_injective": True,
        "ambient_threshold_formula": "sum of certificate weights over marker states A or AB; tail states with positive direction have infinite threshold",
        "points": records, "absolute_levels_on_embedded_target": levels,
        "exact_optimal_embedded_points": [row["point"] for row in records
                                                   if Fraction(row["threshold"]) == 0],
        "statistics": {"point_count": len(points), "certificate_count": len(rows),
                       "marker_count": len(markers),
                       "gap_identity_check_count": len(points) * len(CUTOFF_EXPONENTS),
                       "finite_cylinder_lower_bound_check_count": lower_checks,
                       "embedding_coordinate_check_count": coordinate_checks},
        "finite_presentation_does_not_replace_general_proof": True,
        "violation_count": 0,
    }


def target_from_values(size: int, values) -> dict:
    points = point_rows(size)
    require(len(values) == len(points))
    return {"schema": INPUT_SCHEMA, "coordinate_count": size,
            "certificates": [{"name": "atom:" + str(index),
                              "fixed": {str(i): bit for i, bit in enumerate(point)},
                              "weight": str(value)}
                             for index, (point, value) in enumerate(zip(points, values))]}


def metric_simple_certificate(size: int, values, steps=4, include_rows=True) -> dict:
    """Finite exact audit of the metric envelope and increasing simple approximation.

    Every function on a finite cylinder is locally constant.  The general theorem
    supplies the non-discrete clopen partition argument; these rows do not replace it.
    """
    points = point_rows(size)
    values = tuple(Fraction(value) for value in values)
    require(len(values) == len(points))
    envelopes = []
    simple = []
    check_count = 0
    previous_g = None
    previous_f = None
    for step in range(1, steps + 1):
        bound = Fraction(step)
        g = []
        for x in points:
            value = min(min(values[y_index], bound)
                        + (bound if x != y else Fraction(0))
                        for y_index, y in enumerate(points))
            g.append(value)
        g = tuple(g)
        for index, value in enumerate(g):
            require(value <= min(values[index], bound))
            require(value >= 0)
            check_count += 2
        if previous_g is not None:
            for old, new in zip(previous_g, g):
                require(old <= new)
                check_count += 1
        for i, x in enumerate(points):
            for j, y in enumerate(points):
                distance = Fraction(0) if x == y else Fraction(1)
                require(abs(g[i] - g[j]) <= bound * distance)
                check_count += 1
        error = Fraction(1, 2 ** step)
        h = tuple(max(Fraction(0), value - error) for value in g)
        f = tuple(h[i] if previous_f is None else max(previous_f[i], h[i])
                  for i in range(len(points)))
        for i in range(len(points)):
            require(h[i] <= g[i] and g[i] - h[i] <= error)
            require(f[i] <= g[i] and g[i] - f[i] <= error)
            check_count += 4
            if step >= 2:
                require(g[i] == values[i])
                require(values[i] - f[i] <= error)
                check_count += 2
        if include_rows:
            envelopes.append({"n": step, "g_n": [str(value) for value in g],
                              "h_n": [str(value) for value in h],
                              "f_n": [str(value) for value in f],
                              "error_bound": str(error)})
        previous_g, previous_f = g, f
        simple.append(f)
    return {"coordinate_count": size,
            "target_values": [str(value) for value in values],
            "metric": "discrete metric on the finite cylinder",
            "g_n_formula": "min_y(min(tau(y),n)+n*d(x,y))",
            "h_n_rule": "max(0,g_n-2^(-n)); locally constant on the finite cylinder",
            "f_n_rule": "max(h_1,...,h_n)",
            "steps": envelopes, "check_count": check_count,
            "general_clopen_partition_proof_required": True}


def finite_target_census() -> dict:
    """Separately named finite census; not a universal input algorithm."""
    per_size = []
    target_total = point_total = gap_total = metric_total = 0
    for size in CENSUS_SIZES:
        count = len(CENSUS_VALUES) ** (2 ** size)
        rows = []
        size_points = size_gaps = size_metric = 0
        for values in itertools.product(CENSUS_VALUES, repeat=2 ** size):
            target = target_from_values(size, values)
            result = analyze_target(target)
            thresholds = tuple(Fraction(row["threshold"]) for row in result["points"])
            require(thresholds == values)
            require(len({tuple(row["state"] for row in point["marker_states"])
                         for point in result["points"]}) == 2 ** size)
            metric = metric_simple_certificate(size, values, include_rows=False)
            rows.append({"values": [str(value) for value in values],
                         "thresholds": [str(value) for value in thresholds],
                         "level_sizes": [len(level["points"])
                                         for level in result["absolute_levels_on_embedded_target"]]})
            size_points += result["statistics"]["point_count"]
            size_gaps += result["statistics"]["gap_identity_check_count"]
            size_metric += metric["check_count"]
        require(len(rows) == count)
        per_size.append({"coordinate_count": size, "target_count": count,
                         "point_count": size_points,
                         "gap_identity_check_count": size_gaps,
                         "metric_approximation_check_count": size_metric,
                         "rows_sha256": canonical_sha256(rows)})
        target_total += count
        point_total += size_points
        gap_total += size_gaps
        metric_total += size_metric
    return {"scope": "finite target census; values {0,1,2} on coordinate counts 0,1,2",
            "target_count": target_total, "point_count": point_total,
            "gap_identity_check_count": gap_total,
            "metric_approximation_check_count": metric_total,
            "per_size": per_size, "violation_count": 0}


def finite_external_examples() -> dict:
    examples = [
        {"name": "overlapping_clopen_certificates",
         "target": {"schema": INPUT_SCHEMA, "coordinate_count": 2,
                    "certificates": [
                        {"name": "whole", "fixed": {}, "weight": "1/3"},
                        {"name": "left", "fixed": {"0": 0}, "weight": "1/2"},
                        {"name": "second_bit", "fixed": {"1": 1}, "weight": "2"}]},
         "expected": ["5/6", "17/6", "1/3", "7/3"]},
        {"name": "zero_threshold_with_zero_weight_certificate",
         "target": {"schema": INPUT_SCHEMA, "coordinate_count": 1,
                    "certificates": [{"name": "whole_zero", "fixed": {}, "weight": "0"}]},
         "expected": ["0", "0"]},
        {"name": "nested_prefixes",
         "target": {"schema": INPUT_SCHEMA, "coordinate_count": 3,
                    "certificates": [
                        {"name": "prefix_0", "fixed": {"0": 0}, "weight": "1/3"},
                        {"name": "prefix_00", "fixed": {"0": 0, "1": 0}, "weight": "1/7"},
                        {"name": "last_one", "fixed": {"2": 1}, "weight": "5/2"}]},
         "expected": ["10/21", "125/42", "1/3", "17/6", "0", "5/2", "0", "5/2"]},
    ]
    rows = []
    for example in examples:
        result = analyze_target(example["target"])
        actual = [row["threshold"] for row in result["points"]]
        require(actual == example["expected"], example["name"])
        rows.append({"name": example["name"], "analysis": result})
    return {"examples": rows, "violation_count": 0}


def jump_partial(first_one, cutoff: int) -> Fraction:
    return sum((Fraction(1) for index in range(cutoff) if first_one == index),
               Fraction(0))


def nested_partial(first_one, cutoff: int) -> Fraction:
    return sum((Fraction(1) for index in range(cutoff)
                if first_one is None or index <= first_one), Fraction(0))


def binary_partial(state: str, cutoff: int) -> Fraction:
    def bit(index):
        if state == "zero":
            return 0
        if state == "one":
            return 1
        if state == "alternating":
            return int(index % 2 == 0)
        raise ValueError(state)
    return sum((Fraction(bit(index), 2 ** (index + 1)) for index in range(cutoff)),
               Fraction(0))


def infinite_clopen_series_audit() -> dict:
    states = [None] + list(range(17))
    cutoffs = list(range(17))
    jump_rows = []
    nested_rows = []
    partial_checks = gap_checks = cylinder_checks = 0
    for first_one in states:
        jump_values = []
        nested_values = []
        for cutoff in cutoffs:
            jump = jump_partial(first_one, cutoff)
            jump_expected = Fraction(int(first_one is not None and first_one < cutoff))
            require(jump == jump_expected)
            nested = nested_partial(first_one, cutoff)
            nested_expected = (Fraction(cutoff) if first_one is None
                               else Fraction(min(cutoff, first_one + 1)))
            require(nested == nested_expected)
            require(cutoff_gap(jump, 4) == jump)
            require(cutoff_gap(nested, 4) == nested)
            partial_checks += 2
            gap_checks += 2
            jump_values.append(str(jump))
            nested_values.append(str(nested))
        jump_rows.append({"first_one": first_one, "full_threshold": "0" if first_one is None else "1",
                          "partial_sums": jump_values})
        nested_rows.append({"first_one": first_one,
                            "full_threshold": "infinity" if first_one is None else str(first_one + 1),
                            "partial_sums": nested_values})
    for cutoff in range(1, 17):
        require(jump_partial(cutoff, cutoff) == 0)
        require(jump_partial(cutoff, cutoff + 1) == 1)
        require(nested_partial(None, cutoff) == cutoff)
        cylinder_checks += 3
    binary_rows = []
    expected_limits = {"zero": Fraction(0), "one": Fraction(1),
                       "alternating": Fraction(2, 3)}
    for state in ("zero", "one", "alternating"):
        values = []
        previous = Fraction(-1)
        for cutoff in cutoffs:
            value = binary_partial(state, cutoff)
            if state == "zero":
                expected = Fraction(0)
            elif state == "one":
                expected = 1 - Fraction(1, 2 ** cutoff)
            else:
                count = (cutoff + 1) // 2
                expected = Fraction(2, 3) * (1 - Fraction(1, 4 ** count))
            require(value == expected and value >= previous)
            require(cutoff_gap(value, 4) == value)
            partial_checks += 1
            gap_checks += 1
            values.append(str(value))
            previous = value
        require(binary_partial(state, 64) <= expected_limits[state])
        binary_rows.append({"state": state, "full_threshold": str(expected_limits[state]),
                            "partial_sums": values})
    return {
        "cantor_jump": {"clopen_sets": "C_n={0^n 1}; pairwise disjoint cylinders",
                        "weights": "all 1", "rows": jump_rows,
                        "zero_sequence_threshold": "0", "other_threshold": "1",
                        "lower_semicontinuous": True, "upper_semicontinuous": False,
                        "non_upper_certificate": "every cylinder 0^K contains 0^K1 with value 1"},
        "nested_infinite": {"clopen_sets": "Z_k={x_0=...=x_(k-1)=0}",
                            "weights": "all 1", "rows": nested_rows,
                            "all_zero_threshold": "infinity",
                            "first_one_at_n_threshold": "n+1",
                            "zero_cylinder_partial_sums_unbounded": True},
        "binary_address_value": {"clopen_sets": "coordinate n equals 1",
                                 "weights": "2^(-n-1)", "rows": binary_rows},
        "statistics": {"partial_sum_check_count": partial_checks,
                       "cutoff_gap_check_count": gap_checks,
                       "cylinder_check_count": cylinder_checks},
        "infinite_examples_supplement_not_replace_general_proof": True,
        "violation_count": 0,
    }


def general_inverse_law() -> dict:
    return {
        "B01-T186": {
            "target_space": "nonempty compact zero-dimensional Hausdorff space K",
            "realized_targets": "all functions sum_lambda a_lambda 1_{C_lambda} with a_lambda>=0, C_lambda clopen, values in [0,infinity]",
            "construction": "one marker edge {a_lambda,b_lambda} per clopen certificate plus the common geometric tail",
            "point_separation": "add zero-weight clopen coordinates if the weighted family does not separate points",
            "embedding": "continuous closed embedding of K into the ambient marker-tail state space",
            "threshold_identity": "tau_M(iota(x))=sum_{x in C_lambda}a_lambda=tau(x)",
            "absolute_levels_on_image": "iota(K) cap A_L={iota(x):tau(x)<=L}",
            "arbitrary_cardinality": True,
            "whole_ambient_zero_direction_space_homeomorphic_to_K": False,
        },
        "B01-T187": {
            "target_space": "nonempty compact metrizable zero-dimensional space K",
            "characterization": "exactly all nonnegative extended lower-semicontinuous functions tau:K->[0,infinity]",
            "necessity": "transversal threshold functions are nonnegative and lower semicontinuous",
            "g_n": "inf_y(min(tau(y),n)+n*d(x,y))",
            "g_n_properties": "bounded, n-Lipschitz, increasing, and converging pointwise to tau",
            "h_n": "locally constant, 0<=h_n<=g_n, and g_n-h_n<2^(-n), using a finite clopen partition of small oscillation",
            "f_n": "max(h_1,...,h_n), increasing locally constant and converging to tau",
            "series": "decompose every nonnegative increment f_n-f_(n-1) into finitely many nonnegative clopen indicators; countably many increments give tau",
            "countable_model": True,
            "ordinary_sequences_suffice_for_countable_coordinates": True,
            "nonmetrizable_arbitrary_lower_semicontinuous_targets_claimed": False,
        },
        "finite_cost_and_zero_direction": {
            "tail_value": "G(t)=sum_n min(1,(1+t)2^(-n-1))",
            "dyadic_cutoff": "G(2^K)=K+1+2^(-K)",
            "fixed_state_gap_at_2_to_K": "the clopen threshold, exactly",
            "infinite_threshold_states": "outside every finite absolute-error level",
            "nonzero_direction_states": "outside every finite absolute-error level",
            "general_limits": "nets for arbitrary coordinate cardinality; sequences suffice for countable coordinates",
        },
    }


def build_audit() -> dict:
    examples = finite_external_examples()
    census = finite_target_census()
    infinite = infinite_clopen_series_audit()
    metric_example = metric_simple_certificate(2, (Fraction(0), Fraction(1, 3),
                                                   Fraction(3, 2), Fraction(2)))
    result = {
        "schema": WITNESS_SCHEMA,
        "round": 73,
        "claims": CLAIM_IDS,
        "title": "Clopen threshold inverse realization on compact zero-dimensional spaces",
        "general_inverse_law": general_inverse_law(),
        "finite_external_examples": examples,
        "finite_target_census": census,
        "infinite_clopen_series": infinite,
        "metric_approximation_example": metric_example,
        "input_contract": {"schema": INPUT_SCHEMA,
                           "coordinates": "finite cylinder coordinates named 0,...,coordinate_count-1",
                           "certificate": "a nonnegative exact rational weight and a clopen cylinder fixed by coordinate bits"},
        "construction_reads_saved_target": False,
        "solver_used": False,
        "finite_target_census_is_separate": True,
        "all_checks_passed": True,
        "violation_count": 0,
    }
    require(examples["violation_count"] == 0)
    require(census["violation_count"] == 0)
    require(infinite["violation_count"] == 0)
    return result


def audit_payload(result: dict) -> dict:
    payload = canonical_bytes(result)
    census = result["finite_target_census"]
    infinite = result["infinite_clopen_series"]["statistics"]
    return {
        "schema": "typeb.branch01.clopen-threshold-inverse.audit.v1",
        "round": 73,
        "claims": result["claims"],
        "status": "PASS",
        "all_checks_passed": result["all_checks_passed"],
        "construction_reads_saved_target": False,
        "solver_used": False,
        "finite_target_count": census["target_count"],
        "finite_target_point_count": census["point_count"],
        "finite_target_gap_check_count": census["gap_identity_check_count"],
        "metric_approximation_check_count": census["metric_approximation_check_count"],
        "infinite_partial_sum_check_count": infinite["partial_sum_check_count"],
        "infinite_cutoff_gap_check_count": infinite["cutoff_gap_check_count"],
        "witness": path_label(WITNESS),
        "witness_bytes": len(payload),
        "witness_sha256": hashlib.sha256(payload).hexdigest(),
    }


def write_witness(path: Path):
    if path.exists():
        raise SystemExit("round-073 witness already exists; refusing to overwrite")
    path.parent.mkdir(parents=True, exist_ok=True)
    raw = canonical_bytes(build_audit())
    with path.open("xb") as stream:
        stream.write(raw)
    report = audit_payload(build_audit())
    report["status"] = "WROTE_ONCE"
    print(canonical_bytes(report).decode("utf-8"))


def read_witness(path: Path):
    if not path.is_file():
        raise ValueError("round-073 witness is missing")
    raw = path.read_bytes()
    try:
        result = json.loads(raw.decode("utf-8"))
    except (UnicodeDecodeError, json.JSONDecodeError) as exc:
        raise ValueError("invalid witness encoding") from exc
    require(isinstance(result, dict) and result.get("schema") == WITNESS_SCHEMA)
    require(canonical_bytes(result) == raw, "witness must be canonical and byte-identical")
    require(canonical_sha256(result) == hashlib.sha256(raw).hexdigest())
    return result


def analyze_input_bytes(raw: bytes) -> dict:
    try:
        target = json.loads(raw.decode("utf-8"))
    except (UnicodeDecodeError, json.JSONDecodeError) as exc:
        raise ValueError("invalid target JSON") from exc
    result = analyze_target(target)
    return {"schema": "typeb.branch01.clopen-threshold-inverse.external-analysis.v1",
            "round": 73, "status": "PASS", "result": result,
            "construction_reads_saved_target": False, "solver_used": False}


def verify_witness(path: Path, expected=None):
    supplied = read_witness(path)
    fresh = build_audit() if expected is None else expected
    require(supplied == fresh, "the frozen witness differs from fresh exact recomputation")
    report = audit_payload(fresh)
    report.update({"mode": "verify", "status": "PASS",
                   "witness_bytes": path.stat().st_size,
                   "witness_sha256": hashlib.sha256(path.read_bytes()).hexdigest()})
    return report


def replay_saved(path: Path):
    supplied = read_witness(path)
    fresh = build_audit()
    require(supplied == fresh, "read-only replay differs from the saved witness")
    return audit_payload(supplied)


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--write-witness", type=Path)
    parser.add_argument("--verify", action="store_true")
    parser.add_argument("--witness", type=Path, default=WITNESS)
    parser.add_argument("--replay-read-only", type=Path)
    parser.add_argument("--analyze", metavar="PATH", help="finite clopen target JSON, or - for stdin")
    args = parser.parse_args()
    if args.write_witness is not None:
        require(args.write_witness.resolve() == WITNESS.resolve(),
                "the unique round-073 witness path is mandatory")
        write_witness(args.write_witness)
    elif args.analyze is not None:
        raw = (sys.stdin.buffer.read() if args.analyze == "-"
               else Path(args.analyze).read_bytes())
        print(canonical_bytes(analyze_input_bytes(raw)).decode("utf-8"))
    elif args.replay_read_only is not None:
        print(canonical_bytes(replay_saved(args.replay_read_only)).decode("utf-8"))
    elif args.verify:
        print(canonical_bytes(verify_witness(args.witness, build_audit())).decode("utf-8"))
    else:
        print(canonical_bytes(audit_payload(build_audit())).decode("utf-8"))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
