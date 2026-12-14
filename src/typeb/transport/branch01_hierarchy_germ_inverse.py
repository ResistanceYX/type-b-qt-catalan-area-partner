"""Branch 01 round 074: inverse realization of level families and left germs.

A closed increasing right-continuous family is exactly a threshold sublevel family;
a closed increasing left-closed family is exactly a left-germ family.  On compact
metrizable zero-dimensional targets, round 073 realizes both.  Strict left-jump
spectra are countable in second-countable targets and every countable spectrum
with a least element is sharp.  No solver or saved target is used.
"""
from __future__ import annotations

import argparse
from fractions import Fraction
import hashlib
import itertools
import json
import math
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[3]
WITNESS = ROOT / "见证/运输/branch01-hierarchy-germ-inverse.json"
PREVIOUS_WITNESS = ROOT / "见证/运输/branch01-clopen-threshold-inverse.json"
PREVIOUS_ROUND_WITNESS_SHA256 = (
    "074b302792ff70c02329d3ecbdc1d89979ade58f3c17c23ebb7503eeb5da3c73"
)
INPUT_SCHEMA = "typeb.branch01.finite-hierarchy-germ-target.v1"
OUTPUT_SCHEMA = "typeb.branch01.hierarchy-germ-inverse.result.v1"
WITNESS_SCHEMA = "typeb.branch01.hierarchy-germ-inverse.witness.v1"
CLAIM_IDS = ["B01-T188", "B01-T189"]
CENSUS_VALUES = (Fraction(0), Fraction(1), Fraction(2), None)
CENSUS_SIZES = (0, 1, 2)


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
    require(result >= 0, "thresholds and levels must be nonnegative")
    return result


def parse_value(value):
    if value == "infinity":
        return None
    return parse_rational(value)


def value_text(value) -> str:
    return "infinity" if value is None else str(value)


def point_rows(coordinate_count: int):
    return tuple(itertools.product((0, 1), repeat=coordinate_count))


def point_name(point) -> str:
    return "".join(str(bit) for bit in point)


def normalize_target(target: dict):
    require(isinstance(target, dict) and target.get("schema") == INPUT_SCHEMA)
    require(set(target) == {"schema", "coordinate_count", "values"})
    size = target["coordinate_count"]
    require(type(size) is int and size >= 0)
    supplied = target["values"]
    require(isinstance(supplied, list) and len(supplied) == 2 ** size)
    values = tuple(parse_value(value) for value in supplied)
    canonical = {"schema": INPUT_SCHEMA, "coordinate_count": size,
                 "values": [value_text(value) for value in values]}
    return size, values, canonical


def level_grid(values):
    finite = sorted({value for value in values if value is not None})
    marks = {Fraction(0)}
    marks.update(finite)
    marks.update(value + 1 for value in finite)
    ordered = sorted(marks)
    for left, right in zip(ordered, ordered[1:]):
        marks.add((left + right) / 2)
    if finite and finite[0] > 0:
        marks.add(finite[0] / 2)
    return tuple(sorted(marks))


def in_A(value, level: Fraction) -> bool:
    return value is not None and value <= level


def in_B_finite_discrete(value, level: Fraction) -> bool:
    # Finite discrete closure adds no point; a strict left-jump point enters only to the right.
    return value is not None and value < level


def ray(value, kind: str) -> dict:
    if value is None:
        return {"kind": "never"}
    require(kind in ("closed", "open"))
    return {"kind": kind, "threshold": str(value)}


def ray_member(certificate: dict, level: Fraction) -> bool:
    kind = certificate["kind"]
    if kind == "never":
        return False
    threshold = Fraction(certificate["threshold"])
    if kind == "closed":
        return threshold <= level
    require(kind == "open")
    return threshold < level


def ray_threshold(certificate: dict):
    if certificate["kind"] == "never":
        return None
    # For an open ray (v,infinity), the infimum is v although v is not a member.
    return Fraction(certificate["threshold"])


def right_intersection_member(certificate: dict, level: Fraction) -> bool:
    """Exact membership in intersection_{M>level} R_M for a ray R."""
    if certificate["kind"] == "never":
        return False
    # For either [v,infty) or (v,infty), all M>level qualify iff v<=level.
    return Fraction(certificate["threshold"]) <= level


def left_union_member(certificate: dict, level: Fraction) -> bool:
    """Exact membership in union_{M<level} R_M for a ray R."""
    if certificate["kind"] == "never":
        return False
    # For either ray kind, some M<level qualifies iff v<level.
    return Fraction(certificate["threshold"]) < level


def model_certificate(values) -> dict:
    rows = []
    for index, value in enumerate(values):
        if value is None:
            rows.append({"point_index": index, "clopen": "singleton of the point",
                         "weights": "countably many repetitions of weight 1",
                         "resulting_threshold": "infinity"})
        else:
            rows.append({"point_index": index, "clopen": "singleton of the point",
                         "weights": [str(value)], "resulting_threshold": str(value)})
    return {"type": "finite discrete target with singleton clopen certificates",
            "rows": rows,
            "round073_closed_embedding_realization_applies": True}


def analyze_target(target: dict) -> dict:
    """Analyze both the full-level and left-germ inverse data on a finite target."""
    size, values, canonical = normalize_target(target)
    points = point_rows(size)
    levels = level_grid(values)
    names = [point_name(point) for point in points]
    a_rays = [ray(value, "closed") for value in values]
    b_rays = [ray(value, "open") for value in values]
    point_records = []
    reconstruction_checks = 0
    for index, name in enumerate(names):
        from_a = ray_threshold(a_rays[index])
        from_b = ray_threshold(b_rays[index])
        require(from_a == values[index] and from_b == values[index])
        reconstruction_checks += 2
        point_records.append({"point": name, "threshold": value_text(values[index]),
                              "A_membership_ray": a_rays[index],
                              "B_membership_ray": b_rays[index],
                              "reconstructed_from_A": value_text(from_a),
                              "reconstructed_from_B": value_text(from_b)})
    level_rows = []
    right_checks = left_checks = pair_checks = 0
    grid_spectrum = []
    for level in levels:
        a_points = [names[i] for i, value in enumerate(values) if in_A(value, level)]
        b_points = [names[i] for i, value in enumerate(values)
                    if in_B_finite_discrete(value, level)]
        a_right = [names[i] for i, certificate in enumerate(a_rays)
                   if right_intersection_member(certificate, level)]
        b_left = [names[i] for i, certificate in enumerate(b_rays)
                  if left_union_member(certificate, level)]
        strict_a = {names[i] for i, certificate in enumerate(a_rays)
                    if left_union_member(certificate, level)}
        # The target is finite discrete, so closure does not enlarge b_left.
        require(a_right == a_points)
        require(b_left == b_points)
        require(set(b_points) == strict_a)
        right_checks += len(names)
        left_checks += len(names)
        pair_checks += 1
        strict = a_points != b_points
        if strict:
            grid_spectrum.append(level)
        level_rows.append({"level": str(level), "A_points": a_points,
                           "B_points": b_points, "B_is_closed": True,
                           "A_equals_right_intersection": True,
                           "B_equals_closure_of_strictly_lower_levels": True,
                           "strict_left_jump": strict})
    finite_values = sorted({value for value in values if value is not None})
    require(grid_spectrum == finite_values)
    if finite_values:
        minimum = finite_values[0]
        require(grid_spectrum[0] == minimum)
    else:
        minimum = None
        require(all(not row["A_points"] and not row["B_points"] for row in level_rows))
    require(not level_rows[0]["B_points"] or level_rows[0]["level"] != "0")
    return {
        "schema": OUTPUT_SCHEMA, "target": canonical,
        "topology": "finite discrete, hence compact metrizable zero-dimensional",
        "points": point_records, "levels": level_rows,
        "A_reconstruction": "tau_A(x)=inf{L:x in A_L}; empty infimum is infinity",
        "B_reconstruction": "tau_B(x)=inf{L:x in B_L}; an open ray (v,infinity) still has infimum v",
        "A_from_B": "A_L=intersection_{M>L}B_M",
        "B_from_A": "B_L=closure(union_{M<L}A_M)",
        "strict_left_jump_spectrum": [str(value) for value in grid_spectrum],
        "global_minimum_threshold": value_text(minimum) if minimum is not None else "no finite threshold",
        "jump_spectrum_has_least_element_if_nonempty": True,
        "model_certificate": model_certificate(values),
        "statistics": {"point_count": len(points), "level_count": len(levels),
                       "right_continuity_check_count": right_checks,
                       "left_germ_closure_check_count": left_checks,
                       "pair_compatibility_check_count": pair_checks,
                       "threshold_reconstruction_check_count": reconstruction_checks,
                       "strict_jump_level_count": len(grid_spectrum)},
        "original_model_identifiable": False,
        "violation_count": 0,
    }


def finite_hierarchy_census() -> dict:
    """Separately named finite census, including infinite threshold values."""
    per_size = []
    totals = {"target_count": 0, "point_count": 0, "level_count": 0,
              "right_continuity_check_count": 0,
              "left_germ_closure_check_count": 0,
              "pair_compatibility_check_count": 0,
              "threshold_reconstruction_check_count": 0,
              "strict_jump_level_count": 0}
    for size in CENSUS_SIZES:
        rows = []
        local = dict.fromkeys(totals, 0)
        for values in itertools.product(CENSUS_VALUES, repeat=2 ** size):
            result = analyze_target({"schema": INPUT_SCHEMA,
                                     "coordinate_count": size,
                                     "values": [value_text(value) for value in values]})
            finite = sorted({value for value in values if value is not None})
            require([Fraction(value) for value in result["strict_left_jump_spectrum"]] == finite)
            require(result["original_model_identifiable"] is False)
            for point in result["points"]:
                expected = value_text(values[int(point["point"] or "0", 2)] if point["point"]
                                      else values[0])
                require(point["threshold"] == expected)
                require(point["reconstructed_from_A"] == expected)
                require(point["reconstructed_from_B"] == expected)
            rows.append({"values": [value_text(value) for value in values],
                         "jump_spectrum": result["strict_left_jump_spectrum"],
                         "level_count": result["statistics"]["level_count"]})
            for key in local:
                if key == "target_count":
                    local[key] += 1
                else:
                    local[key] += result["statistics"][key]
        expected_count = len(CENSUS_VALUES) ** (2 ** size)
        require(len(rows) == local["target_count"] == expected_count)
        per_size.append({"coordinate_count": size, **local,
                         "rows_sha256": canonical_sha256(rows)})
        for key in totals:
            totals[key] += local[key]
    return {"scope": "values {0,1,2,infinity} on coordinate counts 0,1,2",
            **totals, "per_size": per_size, "violation_count": 0}


def family_checks(a: dict, b: dict, levels) -> dict:
    right = left = pair = True
    for level in levels:
        current_a = ray_member(a, level)
        current_b = ray_member(b, level)
        right &= current_a == right_intersection_member(a, level)
        left &= current_b == left_union_member(b, level)
        pair &= current_b == left_union_member(a, level)
    return {"A_right_continuous_on_certificate_grid": right,
            "B_left_closed_on_certificate_grid": left,
            "pair_compatible_on_certificate_grid": pair}


def negative_and_compatibility_certificates() -> dict:
    levels = tuple(Fraction(n, 4) for n in range(13))
    rows = [
        {"name": "valid_positive_minimum_open_left_entry",
         "A": ray(Fraction(3, 2), "closed"), "B": ray(Fraction(3, 2), "open"),
         "expected": (True, True, True)},
        {"name": "A_open_ray_is_not_right_continuous",
         "A": ray(Fraction(1), "open"), "B": ray(Fraction(1), "open"),
         "expected": (False, True, True)},
        {"name": "B_closed_ray_is_not_a_left_germ",
         "A": ray(Fraction(1), "closed"), "B": ray(Fraction(1), "closed"),
         "expected": (True, False, False)},
        {"name": "individually_valid_but_incompatible_pair",
         "A": ray(Fraction(1), "closed"), "B": ray(Fraction(2), "open"),
         "expected": (True, True, False)},
    ]
    output = []
    for row in rows:
        checks = family_checks(row["A"], row["B"], levels)
        actual = (checks["A_right_continuous_on_certificate_grid"],
                  checks["B_left_closed_on_certificate_grid"],
                  checks["pair_compatible_on_certificate_grid"])
        require(actual == row["expected"], row["name"])
        output.append({"name": row["name"], "A": row["A"], "B": row["B"], **checks})
    return {"rows": output, "violation_count": 0}


def convergent_sequence_certificate(name: str, base, sequence, *, base_jump: bool,
                                    liminf, least_element, spectrum_description: str,
                                    spectrum_rule: str) -> dict:
    """Certificate on K={z} union {x_k}, with isolated x_k converging to z."""
    sequence = tuple(sequence)
    require(base is None or base >= 0)
    require(all(value is not None and value >= 0 for value in sequence))
    if base_jump:
        require(base is not None and all(value > base for value in sequence))
        require(liminf == "infinity" or Fraction(liminf) >= base)
    elif base is not None and sequence:
        require(liminf == "infinity" or Fraction(liminf) >= base)
    prefix_values = set(sequence)
    if base_jump:
        prefix_values.add(base)
    prefix_spectrum = sorted(prefix_values)
    certificates = {}
    if base_jump:
        certificates[base] = "cofinite whole-space neighborhood at the global minimum"
    for index, value in enumerate(sequence):
        certificates.setdefault(value, "singleton clopen neighborhood of isolated x_" + str(index + 1))
    require(len(certificates) == len(prefix_spectrum))
    if base is not None and not base_jump and sequence:
        # All lower isolated points converge to z, so z belongs to B_base already.
        require(all(value < base for value in sequence))
        base_entry = "closed ray [base,infinity); z is in the closure of lower levels"
    elif base_jump:
        base_entry = "open ray (base,infinity); no strictly lower points exist"
    else:
        base_entry = "not applicable"
    return {
        "name": name,
        "space": "convergent sequence with isolated points and one limit point; compact metrizable zero-dimensional",
        "base_threshold": value_text(base), "isolated_prefix": [str(value) for value in sequence],
        "sequence_rule": spectrum_rule,
        "base_lower_semicontinuity_liminf": str(liminf),
        "base_is_strict_left_jump": base_jump,
        "base_left_germ_entry": base_entry,
        "prefix_strict_jump_spectrum": [str(value) for value in prefix_spectrum],
        "prefix_basic_open_certificate_count": len(certificates),
        "full_spectrum": spectrum_description,
        "full_spectrum_has_least_element": True,
        "full_spectrum_least_element": str(least_element),
        "countable": True,
    }


def jump_spectrum_audit() -> dict:
    dense = []
    for denominator in range(1, 13):
        for numerator in range(1, denominator + 1):
            if math.gcd(numerator, denominator) == 1:
                dense.append(Fraction(numerator, denominator))
    unbounded = tuple(Fraction(n) for n in range(2, 34))
    nonjump = tuple(1 - Fraction(1, k + 1) for k in range(1, 33))
    rows = [
        convergent_sequence_certificate(
            "dense_rational_spectrum_with_zero_minimum", Fraction(0), dense,
            base_jump=True, liminf=Fraction(0), least_element=Fraction(0),
            spectrum_description="{0} union (rationals in (0,1])",
            spectrum_rule="enumerate every reduced p/q in (0,1] by increasing q; the shown prefix uses q<=12"),
        convergent_sequence_certificate(
            "unbounded_positive_integer_spectrum", Fraction(1), unbounded,
            base_jump=True, liminf="infinity", least_element=Fraction(1),
            spectrum_description="all positive integers",
            spectrum_rule="base value 1; isolated values n for every n>=2"),
        convergent_sequence_certificate(
            "nonjump_limit_point_at_level_one", Fraction(1), nonjump,
            base_jump=False, liminf=Fraction(1), least_element=Fraction(1, 2),
            spectrum_description="{1-1/(k+1):k>=1}; level 1 is not a strict jump",
            spectrum_rule="base value 1; isolated values 1-1/(k+1) increase to 1"),
        convergent_sequence_certificate(
            "single_positive_minimum", Fraction(3, 2), (),
            base_jump=True, liminf="infinity", least_element=Fraction(3, 2),
            spectrum_description="{3/2}", spectrum_rule="one-point target with threshold 3/2"),
    ]
    require(rows[0]["full_spectrum_least_element"] == "0")
    require(rows[1]["prefix_strict_jump_spectrum"][-1] == "33")
    require("1" not in rows[2]["prefix_strict_jump_spectrum"])
    require(rows[2]["base_is_strict_left_jump"] is False)
    empty = {"name": "empty_spectrum_from_identically_infinite_threshold",
             "space": "one-point compact metrizable zero-dimensional target",
             "threshold": "infinity", "A_L": "empty for every finite L",
             "B_L": "empty for every finite L", "full_spectrum": [],
             "full_spectrum_has_least_element": False, "countable": True}
    return {
        "necessity": "on a second-countable target, assign to each jump level a basic neighborhood disjoint from its closed left germ; distinct levels require distinct basic neighborhoods",
        "nonempty_spectrum_has_global_minimum": True,
        "sharp_construction": "for countable S with least element m, use a convergent sequence with base value m and one isolated point of every value in S minus {m}",
        "rows": rows, "empty_spectrum": empty,
        "prefix_jump_certificate_count": sum(row["prefix_basic_open_certificate_count"] for row in rows),
        "uncountable_spectrum_on_second_countable_target_possible": False,
        "non_second_countable_classification_claimed": False,
        "violation_count": 0,
    }


def general_inverse_law() -> dict:
    return {
        "B01-T188": {
            "target_space": "nonempty compact metrizable zero-dimensional space K",
            "full_level_characterization": "A_L is realizable as {tau<=L} iff every A_L is closed, the family is increasing, and A_L=intersection_{M>L}A_M",
            "left_germ_characterization": "B_L is realizable as closure{tau<L} iff every B_L is closed, the family is increasing, and B_L=closure(union_{M<L}B_M)",
            "pair_characterization": "A satisfies the full-level conditions and B_L=closure(union_{M<L}A_M)",
            "A_reconstruction": "tau_A(x)=inf{L:x in A_L}",
            "B_reconstruction": "tau_B(x)=inf{L:x in B_L}",
            "A_from_B": "A_L=intersection_{M>L}B_M",
            "B_from_A": "B_L=closure(union_{M<L}A_M)",
            "open_ray_infimum": "if x enters B only for L>v, then tau_B(x)=v even when x is not in B_v",
            "A_and_B_reconstruct_same_threshold": True,
            "original_model_identifiable": False,
            "sufficiency_uses_round073": True,
            "nonmetrizable_sufficiency_claimed": False,
        },
        "B01-T189": {
            "strict_jump_definition": "J={finite L>=0:A_L differs from B_L}",
            "second_countable_necessity": "J is countable; if J is nonempty, its least element is the global minimum threshold",
            "basic_open_proof": "choose x_L in A_L minus B_L and a basic neighborhood disjoint from the closed B_L; neighborhoods for distinct jump levels are distinct",
            "sharpness": "exactly the empty spectrum or any countable subset of [0,infinity) possessing a least element",
            "empty_spectrum_realization": "tau identically infinity on a one-point target",
            "nonempty_spectrum_realization": "convergent sequence with base value m=min S and isolated points realizing every value in S minus {m}",
            "zero_level_corollary": "when A_0 is nonempty, the spectrum is any countable subset of [0,infinity) containing 0",
            "dense_and_unbounded_spectra_allowed": True,
            "non_second_countable_classification_claimed": False,
        },
    }


def finite_external_examples() -> dict:
    examples = [
        ({"schema": INPUT_SCHEMA, "coordinate_count": 2,
          "values": ["0", "1/2", "infinity", "2"]}, ["0", "1/2", "2"]),
        ({"schema": INPUT_SCHEMA, "coordinate_count": 0,
          "values": ["3/2"]}, ["3/2"]),
        ({"schema": INPUT_SCHEMA, "coordinate_count": 1,
          "values": ["infinity", "infinity"]}, []),
    ]
    rows = []
    for target, spectrum in examples:
        result = analyze_target(target)
        require(result["strict_left_jump_spectrum"] == spectrum)
        rows.append(result)
    return {"examples": rows, "violation_count": 0}


def build_audit() -> dict:
    examples = finite_external_examples()
    census = finite_hierarchy_census()
    compatibility = negative_and_compatibility_certificates()
    spectrum = jump_spectrum_audit()
    result = {
        "schema": WITNESS_SCHEMA,
        "round": 74,
        "claims": CLAIM_IDS,
        "title": "Inverse realization of threshold level families and left germs",
        "general_inverse_law": general_inverse_law(),
        "finite_external_examples": examples,
        "finite_hierarchy_census": census,
        "negative_and_compatibility_certificates": compatibility,
        "jump_spectrum_audit": spectrum,
        "input_contract": {"schema": INPUT_SCHEMA,
                           "values": "exact nonnegative rationals or infinity, indexed by the finite cylinder cube",
                           "outputs": "full levels, left germs, both threshold reconstructions, pair compatibility, and strict jump spectrum"},
        "construction_reads_saved_target": False,
        "solver_used": False,
        "finite_hierarchy_census_is_separate": True,
        "all_checks_passed": True,
        "violation_count": 0,
    }
    require(examples["violation_count"] == 0)
    require(census["violation_count"] == 0)
    require(compatibility["violation_count"] == 0)
    require(spectrum["violation_count"] == 0)
    return result


def audit_payload(result: dict) -> dict:
    payload = canonical_bytes(result)
    census = result["finite_hierarchy_census"]
    return {
        "schema": "typeb.branch01.hierarchy-germ-inverse.audit.v1",
        "round": 74, "claims": result["claims"], "status": "PASS",
        "all_checks_passed": result["all_checks_passed"],
        "construction_reads_saved_target": False, "solver_used": False,
        "finite_target_count": census["target_count"],
        "finite_target_point_count": census["point_count"],
        "level_row_count": census["level_count"],
        "right_continuity_check_count": census["right_continuity_check_count"],
        "left_germ_closure_check_count": census["left_germ_closure_check_count"],
        "pair_compatibility_check_count": census["pair_compatibility_check_count"],
        "threshold_reconstruction_check_count": census["threshold_reconstruction_check_count"],
        "strict_jump_level_count": census["strict_jump_level_count"],
        "prefix_jump_certificate_count": result["jump_spectrum_audit"]["prefix_jump_certificate_count"],
        "witness": path_label(WITNESS),
        "witness_bytes": len(payload), "witness_sha256": hashlib.sha256(payload).hexdigest(),
    }


def write_witness(path: Path):
    if path.exists():
        raise SystemExit("round-074 witness already exists; refusing to overwrite")
    path.parent.mkdir(parents=True, exist_ok=True)
    raw = canonical_bytes(build_audit())
    with path.open("xb") as stream:
        stream.write(raw)
    report = audit_payload(build_audit())
    report["status"] = "WROTE_ONCE"
    print(canonical_bytes(report).decode("utf-8"))


def read_witness(path: Path):
    if not path.is_file():
        raise ValueError("round-074 witness is missing")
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
    return {"schema": "typeb.branch01.hierarchy-germ-inverse.external-analysis.v1",
            "round": 74, "status": "PASS", "result": result,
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
    parser.add_argument("--analyze", metavar="PATH", help="finite hierarchy target JSON, or - for stdin")
    args = parser.parse_args()
    if args.write_witness is not None:
        require(args.write_witness.resolve() == WITNESS.resolve(),
                "the unique round-074 witness path is mandatory")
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
