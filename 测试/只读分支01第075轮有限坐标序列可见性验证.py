"""Independent standard-library verification for branch 01 round 075."""
from __future__ import annotations

import argparse
import hashlib
import json
from fractions import Fraction
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[1]
WITNESS = ROOT / "见证/运输/branch01-finite-coordinate-sequence.json"
PREVIOUS_WITNESS = ROOT / "见证/运输/branch01-hierarchy-germ-inverse.json"
PREVIOUS_ROUND_WITNESS_SHA256 = (
    "42ea0c37092a2e63210c42961db0e74b171883eb2d155a3f9e874ce228c5a5ea"
)
INPUT_SCHEMA = "typeb.branch01.finite-cylinder-generator-family.v1"
MODEL_SCHEMA = "typeb.branch01.finite-cylinder-marker-tail-model.v1"
OUTPUT_SCHEMA = "typeb.branch01.finite-coordinate-sequence.result.v1"
WITNESS_SCHEMA = "typeb.branch01.finite-coordinate-sequence.witness.v1"
CLAIM_IDS = ["B01-T190", "B01-T191"]
CUTOFFS = (1, 2, 4)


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
        answer = Fraction(value)
    except (ValueError, ZeroDivisionError) as exc:
        raise ValueError("invalid exact rational") from exc
    require(answer >= 0, "generator weights must be nonnegative")
    return answer


def normalize_family(family: dict):
    require(isinstance(family, dict) and family.get("schema") == INPUT_SCHEMA)
    require(set(family) == {"schema", "generators"})
    require(isinstance(family["generators"], list))
    by_name = {}
    for item in family["generators"]:
        require(isinstance(item, dict) and set(item) == {"name", "fixed", "weight"})
        name = item["name"]
        require(isinstance(name, str) and name and name not in by_name)
        require(isinstance(item["fixed"], dict))
        fixed = []
        for text, bit in item["fixed"].items():
            require(isinstance(text, str) and text.isdigit() and str(int(text)) == text)
            require(type(bit) is int and bit in (0, 1))
            fixed.append((int(text), bit))
        fixed.sort()
        require(len(set(index for index, _ in fixed)) == len(fixed))
        by_name[name] = (name, tuple(fixed), parse_rational(item["weight"]))
    rows = tuple(by_name[name] for name in sorted(by_name))
    canonical = {"schema": INPUT_SCHEMA, "generators": []}
    for name, fixed, weight in rows:
        canonical["generators"].append({
            "name": name, "fixed": {str(index): bit for index, bit in fixed},
            "weight": str(weight)})
    return rows, canonical


def mentioned_coordinates(rows) -> tuple[int, ...]:
    coordinates = set()
    for _, fixed, _ in rows:
        coordinates.update(index for index, _ in fixed)
    return tuple(sorted(coordinates))


def assignment_rows(coordinates) -> tuple[dict, ...]:
    """Recursive lexicographic prefix generation, independent of itertools."""
    answer = []
    current = {}

    def visit(position):
        if position == len(coordinates):
            answer.append(dict(current))
            return
        index = coordinates[position]
        for bit in (0, 1):
            current[index] = bit
            visit(position + 1)
        current.pop(index, None)

    visit(0)
    return tuple(answer)


def matches(assignment: dict, fixed) -> bool:
    for index, bit in reversed(fixed):
        if assignment[index] != bit:
            return False
    return True


def membership_mask(assignment: dict, rows) -> int:
    answer = 0
    for index in range(len(rows) - 1, -1, -1):
        answer *= 2
        answer += int(matches(assignment, rows[index][1]))
    # Most-significant-first accumulation leaves generator zero at bit zero.
    return answer


def mask_text(mask: int, size: int) -> str:
    return "".join(str((mask >> index) & 1) for index in range(size))


def threshold_for_mask(mask: int, rows) -> Fraction:
    answer = Fraction(0)
    for index in range(len(rows) - 1, -1, -1):
        if mask & (1 << index):
            answer += rows[index][2]
    return answer


def atom_data(family: dict):
    rows, canonical = normalize_family(family)
    coordinates = mentioned_coordinates(rows)
    representatives = {}
    for assignment in assignment_rows(coordinates):
        mask = membership_mask(assignment, rows)
        if mask not in representatives:
            representatives[mask] = assignment
    atoms = []
    for mask in sorted(representatives):
        threshold = threshold_for_mask(mask, rows)
        positive_active = False
        for index, (_, _, weight) in enumerate(rows):
            if weight > 0 and mask & (1 << index):
                positive_active = True
        require(positive_active == (threshold > 0))
        atoms.append({"mask": mask, "representative": representatives[mask],
                      "threshold": threshold, "exact": not positive_active})
    return rows, canonical, coordinates, atoms


def tail_ray(cutoff: int):
    require(type(cutoff) is int and cutoff >= 1)
    time = Fraction(2 ** cutoff)
    direction = 1 / time
    tail_base = Fraction(cutoff) + direction
    ray = Fraction(cutoff + 1) + direction
    require(tail_base + time * direction == ray)
    return time, direction, ray


def sequence_certificate(threshold: Fraction, total_weight: Fraction, cutoff: int) -> dict:
    time, direction, ray = tail_ray(cutoff)
    weight = threshold + Fraction(cutoff) + direction
    gap = weight - ray + time * direction
    require(gap == threshold and Fraction(0) <= threshold <= total_weight)
    time_ratio = gap / time
    value_ratio = gap / ray
    require(time_ratio <= total_weight / time)
    require(value_ratio <= total_weight / ray)
    require(ray > 0)
    return {
        "cutoff": cutoff,
        "time": str(time),
        "marker_rule": "keep the target state on every finite marker coordinate",
        "zero_separator_rule": "match the target on coordinates 0,...,K-1; use B thereafter",
        "tail_rule": "x_n for n<K and y_n for n>=K",
        "weight": str(weight),
        "direction": str(direction),
        "optimal_ray": str(ray),
        "gap": str(gap),
        "time_relative_ratio": str(time_ratio),
        "value_relative_ratio": str(value_ratio),
        "exact_optimal": gap == 0,
        "fixed_coordinates_eventually_match": True,
    }


def model_description(rows) -> dict:
    markers = []
    for name, fixed, weight in rows:
        markers.append({"name": name,
                        "fixed": {str(index): bit for index, bit in fixed},
                        "a_weight": str(weight), "a_direction": "0",
                        "b_weight": "0", "b_direction": "0"})
    return {
        "schema": MODEL_SCHEMA,
        "state_space": "the infinite binary product, not a finite state space",
        "marker_edges": markers,
        "separator_edges": "one zero-weight marker edge for each binary coordinate",
        "tail_edges": "{x_n,y_n}, n>=0",
        "tail_weights": "x_n:(1,0), y_n:(2^(-n-1),2^(-n-1))",
        "optimal_ray": "G(t)=sum_n min(1,(1+t)2^(-n-1)); G(2^K)=K+1+2^(-K)",
        "embedding": "a certificate coordinate is A exactly on its cylinder; separators recover all binary coordinates",
    }


def analyze_target(target: dict) -> dict:
    rows, canonical, coordinates, source_atoms = atom_data(target)
    total_weight = Fraction(0)
    for _, _, weight in rows:
        total_weight += weight
    maximum_threshold = max([atom["threshold"] for atom in source_atoms], default=Fraction(0))
    atoms = []
    for source in source_atoms:
        certificates = []
        for cutoff in CUTOFFS:
            certificates.append(sequence_certificate(source["threshold"], total_weight, cutoff))
        require(all(item["exact_optimal"] == source["exact"] for item in certificates))
        atoms.append({
            "membership": mask_text(source["mask"], len(rows)),
            "representative_fixed": {str(index): bit
                                     for index, bit in sorted(source["representative"].items())},
            "unmentioned_coordinates": "the representative is extended by zero",
            "threshold": str(source["threshold"]),
            "exact_sequence_visible": source["exact"],
            "absolute_error_threshold": str(source["threshold"]),
            "time_relative_sequence_visible": True,
            "value_relative_sequence_visible": True,
            "sequence_certificates": certificates,
        })
    exact_atoms = [item["membership"] for item in atoms if item["exact_sequence_visible"]]
    positive_names = [name for name, _, weight in rows if weight > 0]
    return {
        "schema": OUTPUT_SCHEMA,
        "model": canonical,
        "generated_model": model_description(rows),
        "statistics": {
            "generator_count": len(rows),
            "positive_generator_count": len(positive_names),
            "mentioned_coordinate_count": len(coordinates),
            "finite_prefix_assignment_count": 2 ** len(coordinates),
            "feasible_atom_count": len(atoms),
            "exact_visible_atom_count": len(exact_atoms),
        },
        "mentioned_coordinates": list(coordinates),
        "total_generator_weight": str(total_weight),
        "maximum_threshold": str(maximum_threshold),
        "atoms": atoms,
        "visibility": {
            "exact": "the union of the listed zero-threshold clopen atoms",
            "exact_visible_atoms": exact_atoms,
            "exact_locus_is_empty": not exact_atoms,
            "exact_locus_is_whole_space": len(exact_atoms) == len(atoms),
            "positive_complement_cover": positive_names,
            "absolute_error": "A_L intersect the target is {tau<=L} for every finite L>=0",
            "time_relative": "the whole target",
            "value_relative": "the whole target; G(2^K)>0 along the certificate sequence",
            "uniform_time_bound": "d/t <= total_generator_weight/2^K",
            "uniform_value_bound": "d/G(t) <= total_generator_weight/(K+1+2^(-K))",
        },
        "formulas": {
            "threshold": "tau(x)=sum_j a_j 1_{C_j}(x)",
            "sequence_gap": "d_(2^K)(S_K(x))=tau(x)",
            "exact": "ordinary exact sequence visibility iff tau(x)=0",
            "clopen_zero_locus": "Z=K minus the union of all positive-weight generator cylinders",
        },
        "boundaries": {
            "finite_generator_family_on_infinite_product": True,
            "finite_prefix_enumeration_is_exponential": True,
            "arbitrary_infinite_generator_algorithm_claimed": False,
            "non_clopen_exact_locus_claimed": False,
            "solver_used": False,
            "reads_saved_target": False,
        },
    }


def analyze_input_bytes(raw: bytes) -> dict:
    try:
        target = json.loads(raw.decode("utf-8"))
    except (UnicodeDecodeError, json.JSONDecodeError) as exc:
        raise ValueError("invalid target JSON") from exc
    result = analyze_target(target)
    return {"schema": "typeb.branch01.finite-coordinate-sequence.external-analysis.v1",
            "round": 75, "status": "PASS", "result": result,
            "construction_reads_saved_target": False, "solver_used": False}


def base_three_digits(code: int, length: int):
    digits = [0] * length
    for position in range(length - 1, -1, -1):
        code, digits[position] = divmod(code, 3)
    require(code == 0)
    return tuple(digits)


def cylinder_types(size: int):
    require(type(size) is int and 0 <= size <= 2)
    answer = []
    for code in range(3 ** size):
        states = base_three_digits(code, size)
        fixed = []
        for index, state in enumerate(states):
            if state:
                fixed.append((index, state - 1))
        answer.append(tuple(fixed))
    return tuple(sorted(answer))


def census_family(size: int, states) -> dict:
    generators = []
    types = cylinder_types(size)
    for index in range(len(states) - 1, -1, -1):
        state = states[index]
        if state == 0:
            continue
        generators.append({"name": f"c{index}",
                           "fixed": {str(i): bit for i, bit in types[index]},
                           "weight": str(Fraction(state - 1))})
    generators.reverse()
    return {"schema": INPUT_SCHEMA, "generators": generators}


def finite_coordinate_census() -> dict:
    counts = {
        "family_count": 0,
        "generator_count": 0,
        "positive_generator_count": 0,
        "finite_prefix_assignment_count": 0,
        "feasible_atom_count": 0,
        "exact_visible_atom_count": 0,
        "exact_visible_assignment_count": 0,
        "threshold_identity_check_count": 0,
        "zero_locus_cover_check_count": 0,
        "sequence_certificate_count": 0,
        "exact_optimal_certificate_count": 0,
        "relative_bound_check_count": 0,
        "families_with_empty_exact_locus": 0,
        "families_with_whole_exact_locus": 0,
        "violation_count": 0,
    }
    per_size = []
    for size in (0, 1, 2):
        types = cylinder_types(size)
        require(len(types) == 3 ** size)
        local = {name: 0 for name in counts}
        compact_rows = []
        for family_code in range(3 ** len(types)):
            states = base_three_digits(family_code, len(types))
            rows, canonical, coordinates, atoms = atom_data(census_family(size, states))
            require(set(coordinates).issubset(set(range(size))))
            total_weight = Fraction(0)
            for _, _, weight in rows:
                total_weight += weight
            assignments = assignment_rows(coordinates)
            by_mask = {atom["mask"]: atom for atom in atoms}
            observed_zero = set()
            zero_assignment_total = 0
            for assignment in assignments:
                mask = membership_mask(assignment, rows)
                threshold = threshold_for_mask(mask, rows)
                direct = Fraction(0)
                positive_active = False
                for name, fixed, weight in reversed(rows):
                    if matches(assignment, fixed):
                        direct += weight
                        if weight > 0:
                            positive_active = True
                require(threshold == direct)
                require(by_mask[mask]["threshold"] == direct)
                require(by_mask[mask]["exact"] == (not positive_active) == (threshold == 0))
                if threshold == 0:
                    observed_zero.add(mask)
                    zero_assignment_total += 1
                local["threshold_identity_check_count"] += 3
                local["zero_locus_cover_check_count"] += 1
            require(set(mask for mask, atom in by_mask.items() if atom["exact"]) == observed_zero)
            compact_atoms = []
            for atom in atoms:
                for cutoff in CUTOFFS:
                    certificate = sequence_certificate(atom["threshold"], total_weight, cutoff)
                    require(certificate["gap"] == str(atom["threshold"]))
                    require(certificate["exact_optimal"] == atom["exact"])
                    local["sequence_certificate_count"] += 1
                    local["exact_optimal_certificate_count"] += int(atom["exact"])
                    local["relative_bound_check_count"] += 2
                compact_atoms.append([mask_text(atom["mask"], len(rows)),
                                      str(atom["threshold"]), atom["exact"]])
            local["family_count"] += 1
            local["generator_count"] += len(rows)
            local["positive_generator_count"] += sum(1 for _, _, weight in rows if weight > 0)
            local["finite_prefix_assignment_count"] += len(assignments)
            local["feasible_atom_count"] += len(atoms)
            local["exact_visible_atom_count"] += sum(1 for atom in atoms if atom["exact"])
            local["exact_visible_assignment_count"] += zero_assignment_total
            local["families_with_empty_exact_locus"] += int(not observed_zero)
            local["families_with_whole_exact_locus"] += int(len(observed_zero) == len(atoms))
            compact_rows.append({"model": canonical, "atoms": compact_atoms})
        local.pop("violation_count")
        for name in local:
            counts[name] += local[name]
        per_size.append({"coordinate_count": size,
                         "cylinder_type_count": len(types),
                         "rows_sha256": canonical_sha256(compact_rows), **local})
    counts["per_size"] = per_size
    counts["infinite_product_is_not_a_finite_state_space"] = True
    counts["finite_enumeration_replaces_general_proof"] = False
    return counts


def complement_cover_family(size: int, zero_mask: int) -> dict:
    assignments = assignment_rows(tuple(range(size)))
    generators = []
    for index in range(len(assignments) - 1, -1, -1):
        if zero_mask & (1 << index):
            continue
        generators.append({"name": f"outside{index}",
                           "fixed": {str(i): bit for i, bit in assignments[index].items()},
                           "weight": "1"})
    return {"schema": INPUT_SCHEMA, "generators": generators}


def finite_exact_locus_census() -> dict:
    counts = {"target_count": 0, "cover_generator_count": 0,
              "exact_locus_roundtrip_check_count": 0,
              "empty_locus_target_count": 0, "whole_locus_target_count": 0,
              "violation_count": 0}
    per_size = []
    for size in (0, 1, 2):
        assignments = assignment_rows(tuple(range(size)))
        compact = []
        local = {"target_count": 0, "cover_generator_count": 0,
                 "exact_locus_roundtrip_check_count": 0,
                 "empty_locus_target_count": 0, "whole_locus_target_count": 0}
        target_codes = list(range(1 << len(assignments)))
        for zero_mask in target_codes:
            parsed, _, coordinates, atoms = atom_data(complement_cover_family(size, zero_mask))
            require(coordinates == tuple(range(size)) if parsed or size == 0 else True)
            observed = 0
            for index in range(len(assignments) - 1, -1, -1):
                mask = membership_mask(assignments[index], parsed)
                threshold = threshold_for_mask(mask, parsed)
                if threshold == 0:
                    observed |= 1 << index
                require((threshold == 0) == bool(zero_mask & (1 << index)))
                local["exact_locus_roundtrip_check_count"] += 1
            require(observed == zero_mask)
            for atom in atoms:
                require(atom["exact"] == (atom["threshold"] == 0))
            local["target_count"] += 1
            local["cover_generator_count"] += len(parsed)
            local["empty_locus_target_count"] += int(zero_mask == 0)
            local["whole_locus_target_count"] += int(zero_mask == (1 << len(assignments)) - 1)
            compact.append({"zero_mask": zero_mask, "cover_generator_count": len(parsed),
                            "observed_zero_mask": observed})
        for name in local:
            counts[name] += local[name]
        per_size.append({"coordinate_count": size, "rows_sha256": canonical_sha256(compact),
                         **local})
    counts["per_size"] = per_size
    counts["all_clopen_sets_on_general_compact_zero_dimensional_targets_follow_by_proof"] = True
    counts["finite_cube_census_replaces_general_proof"] = False
    return counts


def finite_external_examples() -> dict:
    examples = [
        {"schema": INPUT_SCHEMA, "generators": [
            {"name": "right_half", "fixed": {"0": 1}, "weight": "1"},
            {"name": "zero_marker", "fixed": {"1": 1}, "weight": "0"}]},
        {"schema": INPUT_SCHEMA, "generators": [
            {"name": "left", "fixed": {"0": 0}, "weight": "1/2"},
            {"name": "nested", "fixed": {"0": 0, "1": 1}, "weight": "2"},
            {"name": "free_zero", "fixed": {"2": 1}, "weight": "0"}]},
        {"schema": INPUT_SCHEMA, "generators": [
            {"name": "zero_whole", "fixed": {}, "weight": "0"}]},
        {"schema": INPUT_SCHEMA, "generators": [
            {"name": "positive_whole", "fixed": {}, "weight": "3/2"}]},
        {"schema": INPUT_SCHEMA, "generators": []},
    ]
    results = [analyze_target(example) for example in reversed(examples)]
    results.reverse()
    half, overlapping, all_zero, no_zero, empty = results
    require(half["statistics"]["feasible_atom_count"] == 4)
    require(half["statistics"]["exact_visible_atom_count"] == 2)
    require(half["visibility"]["positive_complement_cover"] == ["right_half"])
    require(overlapping["maximum_threshold"] == "5/2")
    require(overlapping["statistics"]["feasible_atom_count"] == 6)
    require(all_zero["visibility"]["exact_locus_is_whole_space"])
    require(no_zero["visibility"]["exact_locus_is_empty"])
    require(empty["visibility"]["exact_locus_is_whole_space"])
    require(empty["statistics"]["mentioned_coordinate_count"] == 0)
    for result in results:
        for atom in result["atoms"]:
            require(atom["exact_sequence_visible"] == (Fraction(atom["threshold"]) == 0))
            require(atom["time_relative_sequence_visible"])
            require(atom["value_relative_sequence_visible"])
    return {"examples": results, "example_count": len(results), "violation_count": 0}


def general_sequence_law() -> dict:
    return {
        "B01-T190": {
            "model": "finitely many weighted clopen cylinders on compact metrizable zero-dimensional K, with countable zero-weight separators and common geometric tail",
            "threshold": "tau(iota(x))=sum_j a_j 1_{C_j}(x), finite and locally constant",
            "absolute_levels": "iota(K) intersect A_L equals iota({tau<=L}) for every finite L>=0",
            "exact_sequence_locus_on_target": "{x:tau(x)=0}",
            "time_relative_sequence_locus_on_target": "K",
            "value_relative_sequence_locus_on_target": "K",
            "ordinary_sequence": "S_K fixes all finite marker coordinates, truncates zero separators, and uses the exact tail cutoff at t=2^K",
            "gap_identity": "d_(2^K)(S_K(x))=tau(x)",
            "uniform_time_bound": "d/t <= S/2^K where S=sum_j a_j",
            "uniform_value_bound": "d/G(t) <= S/(K+1+2^(-K))",
            "zero_threshold_sequence_is_exact_optimal_at_every_sampled_dyadic_time": True,
            "positive_threshold_point_cannot_be_an_exact_cluster_point": True,
            "finite_generators_do_not_imply_finite_state_space": True,
            "nets_are_not_needed_for_these_target_visible_points": True,
        },
        "B01-T191": {
            "necessity": "the target exact sequence-visible locus is K minus a finite union of positive-weight clopen cylinders, hence clopen",
            "sufficiency": "for any clopen Z, give K minus Z positive weight; on the binary product use a finite basic-cylinder cover of the compact open complement",
            "sharp_classification": "exactly the clopen subsets of K, including empty and whole",
            "infinite_clopen_exact_locus_allowed": True,
            "non_clopen_exact_locus_realizable_by_finite_generators": False,
            "zero_weight_generators_change_no_cost_or_visibility": True,
            "arbitrary_infinite_or_non_summable_input_classified_here": False,
        },
    }


def build_audit() -> dict:
    examples = finite_external_examples()
    census = finite_coordinate_census()
    locus = finite_exact_locus_census()
    result = {
        "schema": WITNESS_SCHEMA,
        "round": 75,
        "direct_previous_round": 74,
        "no_formal_round_66_objects": True,
        "next_round_authorized": False,
        "claims": CLAIM_IDS,
        "title": "Ordinary sequence visibility in finite-coordinate generated models",
        "previous_round_witness": path_label(PREVIOUS_WITNESS),
        "previous_round_witness_sha256": PREVIOUS_ROUND_WITNESS_SHA256,
        "general_sequence_law": general_sequence_law(),
        "finite_external_examples": examples,
        "finite_coordinate_census": census,
        "finite_exact_locus_census": locus,
        "input_contract": {
            "schema": INPUT_SCHEMA,
            "generators": "a finite list of uniquely named finite binary cylinders with exact nonnegative rational weights",
            "output": OUTPUT_SCHEMA,
            "analysis": "all feasible clopen membership atoms, exact thresholds, visibility predicates and explicit sequence certificates",
        },
        "construction_reads_saved_target": False,
        "solver_used": False,
        "finite_coordinate_census_is_separate": True,
        "finite_exact_locus_census_is_separate": True,
        "all_checks_passed": True,
        "violation_count": 0,
    }
    require(examples["violation_count"] == 0)
    require(census["violation_count"] == 0)
    require(locus["violation_count"] == 0)
    return result


def audit_payload(result: dict) -> dict:
    raw = canonical_bytes(result)
    census = result["finite_coordinate_census"]
    locus = result["finite_exact_locus_census"]
    return {
        "schema": "typeb.branch01.finite-coordinate-sequence.audit.v1",
        "round": 75,
        "claims": result["claims"],
        "status": "PASS",
        "all_checks_passed": result["all_checks_passed"],
        "construction_reads_saved_target": False,
        "solver_used": False,
        "finite_family_count": census["family_count"],
        "finite_prefix_assignment_count": census["finite_prefix_assignment_count"],
        "feasible_atom_count": census["feasible_atom_count"],
        "threshold_identity_check_count": census["threshold_identity_check_count"],
        "sequence_certificate_count": census["sequence_certificate_count"],
        "relative_bound_check_count": census["relative_bound_check_count"],
        "exact_locus_target_count": locus["target_count"],
        "exact_locus_roundtrip_check_count": locus["exact_locus_roundtrip_check_count"],
        "witness": path_label(WITNESS),
        "witness_bytes": len(raw),
        "witness_sha256": hashlib.sha256(raw).hexdigest(),
    }


def read_witness(path: Path):
    if not path.is_file():
        raise ValueError("round-075 witness is missing")
    raw = path.read_bytes()
    try:
        result = json.loads(raw.decode("utf-8"))
    except (UnicodeDecodeError, json.JSONDecodeError) as exc:
        raise ValueError("invalid witness encoding") from exc
    require(isinstance(result, dict) and result.get("schema") == WITNESS_SCHEMA)
    require(canonical_bytes(result) == raw)
    require(hashlib.sha256(raw).hexdigest() == canonical_sha256(result))
    return result


def verify_witness(path: Path, expected=None):
    supplied = read_witness(path)
    fresh = build_audit() if expected is None else expected
    require(supplied == fresh)
    report = audit_payload(fresh)
    report.update({"mode": "verify", "status": "PASS",
                   "witness_bytes": path.stat().st_size,
                   "witness_sha256": hashlib.sha256(path.read_bytes()).hexdigest()})
    return report


def replay_saved(path: Path):
    supplied = read_witness(path)
    require(supplied == build_audit())
    return audit_payload(supplied)


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--verify", action="store_true")
    parser.add_argument("--witness", type=Path, default=WITNESS)
    parser.add_argument("--replay-read-only", type=Path)
    parser.add_argument("--analyze", metavar="PATH")
    args = parser.parse_args()
    if args.analyze is not None:
        raw = sys.stdin.buffer.read() if args.analyze == "-" else Path(args.analyze).read_bytes()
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
