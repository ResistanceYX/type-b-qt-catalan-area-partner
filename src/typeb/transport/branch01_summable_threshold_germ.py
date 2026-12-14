"""Branch 01 round 069: summable thresholds and exact left-germ jumps.

Exact rational certificates only.  The construction never reads a saved target,
never calls a solver, and writes its unique witness solely by exclusive ``xb``.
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
WITNESS = ROOT / "见证/运输/branch01-summable-threshold-germ.json"
PREVIOUS_WITNESS = ROOT / "见证/运输/branch01-absolute-threshold-spectrum.json"
PREVIOUS_ROUND_WITNESS_SHA256 = (
    "53c3dda3f22ac8b29f5161470deae8f92b45cc4dbd64fc12b0adcb9512dda8bb"
)
FINITE_MARKERS = tuple(range(1, 5))
FINITE_SIZES = tuple(range(6))
FINITE_TIMES = (2, 4, 16)
GEOMETRIC_MARKERS = tuple(range(1, 9))
TOP_APPROXIMATION_CUTOFFS = tuple(range(17))
TOP_TOTAL = Fraction(3, 2)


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


def geometric_weights(count: int) -> tuple[Fraction, ...]:
    return tuple(Fraction(1, 3 ** i) for i in range(count))


def marker_threshold(states, weights):
    return sum((weight for state, weight in zip(states, weights) if state),
               Fraction(0))


def geometric_partial(count: int):
    return sum(geometric_weights(count), Fraction(0))


def geometric_remainder(count: int):
    return TOP_TOTAL * Fraction(1, 3 ** count)


def tail_weight(index: int):
    return Fraction(1, 2 ** (index + 1))


def tail_choice_cost(choice: int, index: int):
    r = tail_weight(index)
    if choice == 0:
        return Fraction(1), Fraction(0)
    if choice == 1:
        return r, r
    return 1 + r, r


def finite_tail_ray(size: int, time: int):
    return sum((min(Fraction(1), (1 + time) * tail_weight(n))
                for n in range(size)), Fraction(0))


def cutoff_gap(threshold, exponent: int):
    time = 2 ** exponent
    tail = Fraction(1, time)
    ray = exponent + 1 + tail
    tail_base = exponent + tail
    require(tail_base + time * tail == ray)
    require(threshold + tail_base + time * tail - ray == threshold)
    return threshold


def finite_summable_audit() -> dict:
    per_model = []
    transversal_total = 0
    gap_identity_check_count = 0
    exact_optimal_transversal_total = 0
    zero_direction_transversal_total = 0
    violation_count = 0
    for marker_count in FINITE_MARKERS:
        weights = geometric_weights(marker_count)
        for size in FINITE_SIZES:
            row = {
                "marker_count": marker_count,
                "size": size,
                "transversal_count": 0,
                "zero_direction_transversal_count": 0,
                "gap_identity_check_count": 0,
                "exact_optimal_transversal_total": 0,
            }
            for markers in itertools.product(range(3), repeat=marker_count):
                marker_base = marker_threshold(markers, weights)
                for tail in itertools.product(range(3), repeat=size):
                    costs = [tail_choice_cost(choice, n)
                             for n, choice in enumerate(tail)]
                    base = marker_base + sum((cost[0] for cost in costs), Fraction(0))
                    direction = sum((cost[1] for cost in costs), Fraction(0))
                    row["transversal_count"] += 1
                    transversal_total += 1
                    if direction == 0:
                        if any(tail) or base != size + marker_base:
                            violation_count += 1
                        row["zero_direction_transversal_count"] += 1
                        zero_direction_transversal_total += 1
                    for time in FINITE_TIMES:
                        ray = finite_tail_ray(size, time)
                        gap = base + time * direction - ray
                        independent = marker_base
                        for n, choice in enumerate(tail):
                            r = tail_weight(n)
                            minimum = min(Fraction(1), (1 + time) * r)
                            selected = (Fraction(1) if choice == 0 else
                                        (1 + time) * r if choice == 1 else
                                        1 + (1 + time) * r)
                            independent += selected - minimum
                        if gap != independent or gap < 0:
                            violation_count += 1
                        row["gap_identity_check_count"] += 1
                        gap_identity_check_count += 1
                        if gap == 0:
                            exponent = time.bit_length() - 1
                            cutoff = min(exponent, size)
                            expected_tail = tuple(0 if n < cutoff else 1
                                                  for n in range(size))
                            if any(markers) or tail != expected_tail:
                                violation_count += 1
                            row["exact_optimal_transversal_total"] += 1
                            exact_optimal_transversal_total += 1
            require(row["transversal_count"] == 3 ** (marker_count + size))
            require(row["zero_direction_transversal_count"] == 3 ** marker_count)
            require(row["gap_identity_check_count"] ==
                    len(FINITE_TIMES) * row["transversal_count"])
            require(row["exact_optimal_transversal_total"] == len(FINITE_TIMES))
            per_model.append(row)
    require(transversal_total == 43680)
    require(gap_identity_check_count == 131040)
    require(exact_optimal_transversal_total == 72)
    require(zero_direction_transversal_total == 720)
    require(violation_count == 0)
    return {
        "model": "finite truncations of summable ternary marker edges and the geometric binary tail",
        "marker_counts": list(FINITE_MARKERS),
        "sizes": list(FINITE_SIZES),
        "sample_times": list(FINITE_TIMES),
        "marker_weights": "A_i=3^(-(i-1))",
        "model_count": len(per_model),
        "transversal_total": transversal_total,
        "gap_identity_check_count": gap_identity_check_count,
        "exact_optimal_transversal_total": exact_optimal_transversal_total,
        "zero_direction_transversal_total": zero_direction_transversal_total,
        "per_model": per_model,
        "violation_count": violation_count,
    }


def marker_digits(code: int, count: int) -> tuple[int, ...]:
    digits = []
    for _ in range(count):
        digits.append(code % 3)
        code //= 3
    require(code == 0, "base-three decoding")
    return tuple(digits)


def geometric_row(count: int) -> tuple[dict, int, int, int]:
    weights = geometric_weights(count)
    state_count = 3 ** count
    subset_count = 2 ** count
    states = [marker_digits(code, count) for code in range(state_count)]
    thresholds = [marker_threshold(state, weights) for state in states]
    subset_thresholds = [marker_threshold(tuple((mask >> i) & 1 for i in range(count)),
                                         weights)
                         for mask in range(subset_count)]
    require(len(set(subset_thresholds)) == subset_count)
    require(set(thresholds) == set(subset_thresholds))
    require(max(thresholds) == geometric_partial(count) < TOP_TOTAL)
    cylinder_checks = 0
    for mask, threshold in enumerate(subset_thresholds):
        for state, value in zip(states, thresholds):
            support = {i for i, digit in enumerate(state) if digit}
            required = {i for i in range(count) if (mask >> i) & 1}
            if required <= support:
                require(value >= threshold)
                require((value == threshold) == (support == required))
            cylinder_checks += 1
    for threshold in thresholds:
        require(threshold < TOP_TOTAL)
        for exponent in (1, 2, 4):
            cutoff_gap(threshold, exponent)
    row = {
        "marker_count": count,
        "finite_support_state_count": state_count,
        "subset_sum_count": subset_count,
        "distinct_finite_prefix_threshold_count": subset_count,
        "maximum_finite_prefix_threshold": str(geometric_partial(count)),
        "fixed_marker_cylinder_check_count": cylinder_checks,
        "finite_state_cutoff_gap_check_count": 3 * state_count,
        "finite_support_top_exclusion_check_count": state_count,
        "unique_finite_prefix_subset_sums": True,
        "all_finite_support_thresholds_below_top": True,
    }
    return row, state_count, cylinder_checks, subset_count


def top_approximation_certificates() -> list[dict]:
    rows = []
    for count in TOP_APPROXIMATION_CUTOFFS:
        partial = geometric_partial(count)
        remainder = geometric_remainder(count)
        require(partial + remainder == TOP_TOTAL)
        require(remainder == TOP_TOTAL * Fraction(1, 3 ** count))
        require(partial < TOP_TOTAL and remainder > 0)
        require(TOP_TOTAL - partial == remainder)
        for exponent in (1, 2, 4):
            cutoff_gap(partial, exponent)
        rows.append({
            "fixed_coordinate_count": count,
            "partial_threshold": str(partial),
            "remaining_weight_modulus": str(remainder),
            "strictly_below_top": True,
            "cutoff_gap_check_count": 3,
        })
    return rows


def summable_threshold_germ_audit() -> dict:
    rows = []
    state_total = 0
    cylinder_check_count = 0
    subset_sum_count = 0
    for count in GEOMETRIC_MARKERS:
        row, states, cylinders, subsets = geometric_row(count)
        rows.append(row)
        state_total += states
        cylinder_check_count += cylinders
        subset_sum_count += subsets
    top_rows = top_approximation_certificates()
    require(state_total == 9840)
    require(cylinder_check_count == 2015538)
    require(subset_sum_count == 510)
    require(len(top_rows) == 17)
    require(top_rows[0]["partial_threshold"] == "0")
    require(top_rows[0]["remaining_weight_modulus"] == "3/2")
    require(top_rows[-1]["remaining_weight_modulus"] == str(Fraction(1, 2 * 3 ** 15)))
    return {
        "actual_edges": "independent {a_i,b_i} for i>=1 plus {x_n,y_n} for n>=0",
        "weights": "a_i:(A_i,0), b_i:(0,0), x_n:(1,0), y_n:(2^(-n-1),2^(-n-1)); arbitrary summable A_i>0",
        "ray_value": "F=G(t)=sum_{n>=0}min(1,(1+t)2^(-n-1))",
        "eta": "0",
        "gamma": "infinity",
        "state_space": "{B,A,AB}^N with the product topology, compact and metrizable",
        "zero_direction_limits": "exactly the product state space, of continuum cardinality",
        "threshold_formula": "tau(R_s)=sum_{i:s_i contains a_i}A_i",
        "threshold_restriction_continuous": True,
        "threshold_uniformly_continuous_for_standard_product_metric": True,
        "uniform_continuity_modulus": "agreement on the first n coordinates bounds threshold difference by sum_{i>n}A_i",
        "absolute_level_formula": "A_L={R_s:tau(R_s)<=L}",
        "exact_optimal_visible_set": "only the all-B baseline",
        "time_relative_visible_set": "the whole product state space",
        "value_relative_visible_set": "the whole product state space",
        "left_germ_formula": "A_{L-}={tau<L} union {tau=L and support is infinite}",
        "level_minus_left_germ": "{R_s:tau(R_s)=L and support is finite}",
        "strict_left_germ_jump_iff": "some finite-support state has threshold exactly L",
        "top_total": "S=sum_iA_i",
        "top_left_germ_equals_level": True,
        "strict_lower_union_dense_proper_in_top": True,
        "all_top_threshold_states_have_full_infinite_support": True,
        "new_points_without_topological_left_jump": True,
        "geometric_sample": "A_i=3^(-(i-1)), S=3/2, remainder after n coordinates is (3/2)3^(-n)",
        "spectrum_marker_counts": list(GEOMETRIC_MARKERS),
        "finite_support_state_total": state_total,
        "geometric_subset_sum_count": subset_sum_count,
        "fixed_marker_cylinder_check_count": cylinder_check_count,
        "finite_state_cutoff_gap_check_count": 3 * state_total,
        "finite_support_top_exclusion_check_count": state_total,
        "top_approximation_certificate_count": len(top_rows),
        "top_approximant_cutoff_gap_check_count": 3 * len(top_rows),
        "per_marker_count": rows,
        "top_approximation_certificates": top_rows,
        "violation_count": 0,
    }


def build_audit() -> dict:
    finite = finite_summable_audit()
    infinite = summable_threshold_germ_audit()
    law = {
        "hypothesis": "round-068 general absolute-error levels followed by a countable disjoint finite-edge model with summable positive marker weights",
        "compact_metrizable_zero_direction_product": True,
        "continuous_threshold_on_zero_direction_product": True,
        "right_continuity_inherited": True,
        "left_germ_exactly_classified_by_support": True,
        "finite_support_attainment_is_exact_jump_obstruction": True,
        "top_level_left_continuous": True,
        "strict_lower_levels_dense_but_proper_at_top": True,
        "pointwise_first_appearance_equals_topological_left_jump": False,
        "arbitrary_compact_set_valued_family_realization_claimed": False,
        "uniform_eventual_bound_claimed_in_general": False,
        "zero_value_denominator_convention_changed": False,
        "reads_target_coefficients": False,
        "solver_used": False,
    }
    return {
        "summable_threshold_germ_law": law,
        "finite_summable_audit": finite,
        "summable_threshold_germ_model": infinite,
        "violation_count": finite["violation_count"] + infinite["violation_count"],
    }


def witness_payload(result: dict) -> dict:
    result_bytes = canonical_bytes(result)
    claims = [
        {
            "id": "B01-T178",
            "statement": "For every countably infinite vector of positive summable A_i, combine independent zero-direction marker edges {a_i,b_i} with the geometric binary tail. The zero-direction limits form a compact metrizable product space {B,A,AB}^N, and tau(R_s) is the sum of A_i over markers containing a_i. This restriction of tau is continuous, indeed uniformly continuous in the standard product metric with modulus given by marker tail sums. The absolute-error levels are exactly its closed sublevel sets; exact-optimal visibility contains only the all-B baseline, while both relative visible sets contain the whole product. Fixed-marker cylinders give the lower bound. Finite-support marker truncations combined with explicit dyadic tail cutoffs give finite-cost ordinary sequences whose gaps increase to c(s), proving the upper bound for every state; an infinite-support fixed-marker transversal itself is not used as a finite-cost approximant.",
            "proof_scope": "countable disjoint finite-edge model for every positive summable infinite marker-cost vector, with arbitrary states realized by ordinary sequences",
            "reads_target_coefficients": False,
            "solver_used": False,
        },
        {
            "id": "B01-T179",
            "statement": "In the countable summable marker model, the closed left germ is exactly the union of {tau<L} and the level-{L} points having infinite marker support. Consequently A_L minus its left germ consists precisely of finite-support points with threshold L, and a strict left-germ jump occurs exactly when some finite-support state attains L. Infinite-support attainments are approximated from strictly lower levels by truncating distant markers. At the top level S=sum_iA_i, no finite-support state attains S, the left germ equals the whole level, and the union of all strictly lower levels is a dense proper subset. Thus first appearance of new points need not produce a Vietoris or Hausdorff left jump.",
            "proof_scope": "exact support classification for every positive summable infinite marker vector and every finite L, including the dense-proper top-level phenomenon",
            "reads_target_coefficients": False,
            "solver_used": False,
        },
    ]
    return {
        "schema": "typeb.branch01.summable-threshold-germ.witness.v1",
        "branch": "branch01",
        "round": 69,
        "claim_ids": [claim["id"] for claim in claims],
        "claims": claims,
        "previous_round_commit": None,
        "previous_round_witness": path_label(PREVIOUS_WITNESS),
        "previous_round_witness_sha256": PREVIOUS_ROUND_WITNESS_SHA256,
        "round_gap_boundary": "Round 66 remains without formal objects. Round 69 directly follows the sealed round 68 under explicit authorization.",
        "general_proof": result["summable_threshold_germ_law"],
        "finite_audit_boundary": "The 43680 finite-truncation transversals at marker counts 1,...,4, tail sizes 0,...,5 and times 2,4,16 check exact rational gap decompositions only. They do not enumerate the countable product or prove the arbitrary summable-vector theorem.",
        "geometric_audit_boundary": "The 9840 finite-support states and 2015538 cylinder checks use A_i=3^(-(i-1)). Arbitrary positive summable vectors, infinite-support approximation and the dense-proper top union are proved analytically, not by enumeration.",
        "normalization_boundary": "The eta=gamma=0 zero denominator remains excluded. No arbitrary infinite-input decision procedure, arbitrary compact family realization, or general uniform eventual absolute bound is added.",
        "git_boundary": "NO_GIT_METADATA: local commit not performed",
        "result": result,
        "result_canonical_sha256": hashlib.sha256(result_bytes).hexdigest(),
        "result_canonical_bytes": len(result_bytes),
    }


def audit_payload() -> dict:
    return witness_payload(build_audit())


def verify_witness(path: Path = WITNESS) -> dict:
    path = Path(path)
    raw = path.read_bytes()
    saved = json.loads(raw.decode("utf-8"))
    current = witness_payload(build_audit())
    require(saved["round"] == 69, "witness round")
    require(saved["schema"] == "typeb.branch01.summable-threshold-germ.witness.v1",
            "witness schema")
    require(saved["claim_ids"] == ["B01-T178", "B01-T179"], "claim identifiers")
    require(saved["previous_round_commit"] is None, "no fabricated local commit")
    require(saved["previous_round_witness_sha256"]
            == PREVIOUS_ROUND_WITNESS_SHA256, "previous witness identity")
    require(saved == current, "saved witness differs from fresh deterministic audit")
    return {
        "status": "verified",
        "round": 69,
        "witness": path_label(path),
        "sha256": hashlib.sha256(raw).hexdigest(),
        "bytes": len(raw),
        "claim_count": 2,
    }


def write_unique_witness(path: Path = WITNESS) -> dict:
    path = Path(path)
    require(not path.exists(), ("unique witness already exists", str(path)))
    raw = canonical_bytes(audit_payload())
    require(json.loads(raw.decode("utf-8"))["round"] == 69,
            "round-69 serialization")
    with path.open("xb") as stream:
        stream.write(raw)
    saved = path.read_bytes()
    require(saved == raw, "unique witness write mismatch")
    return {
        "status": "written",
        "witness": path_label(path),
        "sha256": hashlib.sha256(saved).hexdigest(),
        "bytes": len(saved),
    }


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--audit-json", action="store_true")
    parser.add_argument("--verify", action="store_true")
    parser.add_argument("--write-witness", action="store_true")
    args = parser.parse_args()
    require(not (args.verify and args.write_witness),
            "verify and write are exclusive")
    if args.verify:
        print(json.dumps(verify_witness(), ensure_ascii=False, indent=2))
    elif args.write_witness:
        print(json.dumps(write_unique_witness(), ensure_ascii=False, indent=2))
    else:
        payload = audit_payload()
        if args.audit_json:
            sys.stdout.buffer.write(canonical_bytes(payload))
        else:
            print(json.dumps({
                "status": "ok", "round": 69,
                "result_sha256": payload["result_canonical_sha256"],
                "result_bytes": payload["result_canonical_bytes"],
                "finite_transversals":
                    payload["result"]["finite_summable_audit"]["transversal_total"],
                "finite_support_states":
                    payload["result"]["summable_threshold_germ_model"]["finite_support_state_total"],
                "violation_count": payload["result"]["violation_count"],
            }, ensure_ascii=False, indent=2))


if __name__ == "__main__":
    main()
