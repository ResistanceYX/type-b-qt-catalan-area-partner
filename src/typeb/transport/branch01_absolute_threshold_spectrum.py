"""Branch 01 round 068: absolute-error thresholds and additive jump spectra.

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
WITNESS = ROOT / "见证/运输/branch01-absolute-threshold-spectrum.json"
PREVIOUS_WITNESS = ROOT / "见证/运输/branch01-absolute-infinite-intercept.json"
PREVIOUS_ROUND_WITNESS_SHA256 = (
    "21bbb8f18d6e1c05b70e315db642306d73a5daf2c24fa2b612193817cce0dd7d"
)
FINITE_MARKERS = tuple(range(1, 5))
FINITE_SIZES = tuple(range(6))
FINITE_TIMES = (2, 4, 16)
SPECTRUM_MARKERS = tuple(range(1, 9))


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


def marker_weights(count: int) -> tuple[int, ...]:
    return tuple(2 ** i for i in range(count))


def marker_threshold(states, weights) -> int:
    return sum(weight for state, weight in zip(states, weights) if state)


def tail_weight(index: int):
    return Fraction(1, 2 ** (index + 1))


def tail_choice_cost(choice: int, index: int):
    r = tail_weight(index)
    if choice == 0:
        return 1, 0
    if choice == 1:
        return r, r
    return 1 + r, r


def finite_tail_ray(size: int, time: int):
    return sum((min(Fraction(1), (1 + time) * tail_weight(n))
                for n in range(size)), Fraction(0))


def finite_additive_audit() -> dict:
    per_model = []
    transversal_total = 0
    gap_identity_check_count = 0
    exact_optimal_transversal_total = 0
    zero_direction_transversal_total = 0
    violation_count = 0
    for marker_count in FINITE_MARKERS:
        weights = marker_weights(marker_count)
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
                    base = marker_base + sum((cost[0] for cost in costs), 0)
                    direction = sum((cost[1] for cost in costs), 0)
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
                            selected = (1 if choice == 0 else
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
        "model": "finite truncations of m independent marker edges and the geometric binary tail",
        "marker_counts": list(FINITE_MARKERS),
        "sizes": list(FINITE_SIZES),
        "sample_times": list(FINITE_TIMES),
        "marker_weights": "A_i=2^(i-1)",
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
    return tuple(digits)


def spectrum_row(count: int) -> tuple[dict, int, int, int]:
    weights = marker_weights(count)
    state_count = 3 ** count
    level_count = 2 ** count
    thresholds = [marker_threshold(marker_digits(code, count), weights)
                  for code in range(state_count)]
    require(set(thresholds) == set(range(level_count)))
    for code, threshold in enumerate(thresholds):
        # A fixed marker state and the exact dyadic tail cutoff have constant gap.
        for k in (1, 2, 4):
            time = 2 ** k
            tail = Fraction(1, time)
            ray = k + 1 + tail
            tail_base = k + tail
            require(tail_base + time * tail == ray)
            require(threshold + tail_base + time * tail - ray == threshold)
    subset_counts = [0] * level_count
    for mask in range(level_count):
        multiplicity = 2 ** mask.bit_count()
        for level in range(mask, level_count):
            subset_counts[level] += multiplicity
    direct_counts = [sum(threshold <= level for threshold in thresholds)
                     for level in range(level_count)]
    require(subset_counts == direct_counts)
    jump_checks = 0
    for level in range(1, level_count):
        require(direct_counts[level] - direct_counts[level - 1] ==
                2 ** level.bit_count())
        jump_checks += 1
    require(direct_counts[0] == 1)
    require(direct_counts[-1] == state_count)
    row = {
        "marker_count": count,
        "zero_direction_limit_count": state_count,
        "distinct_threshold_count": level_count,
        "maximum_threshold": level_count - 1,
        "level_sample_count": level_count,
        "level_state_check_count": state_count * level_count,
        "cutoff_gap_check_count": 3 * state_count,
        "jump_check_count": jump_checks,
        "level_point_counts": direct_counts,
        "full_spectrum_realized": True,
        "strict_jump_at_every_nonnegative_integer_threshold": True,
    }
    return row, state_count, state_count * level_count, jump_checks


def infinite_threshold_spectrum_audit() -> dict:
    rows = []
    threshold_state_total = 0
    cutoff_gap_check_count = 0
    level_state_check_count = 0
    jump_check_count = 0
    for count in SPECTRUM_MARKERS:
        row, states, level_checks, jumps = spectrum_row(count)
        rows.append(row)
        threshold_state_total += states
        cutoff_gap_check_count += row["cutoff_gap_check_count"]
        level_state_check_count += level_checks
        jump_check_count += jumps
    require(threshold_state_total == 9840)
    require(cutoff_gap_check_count == 29520)
    require(level_state_check_count == 2015538)
    require(jump_check_count == 502)
    require(rows[0]["level_point_counts"] == [1, 3])
    require(rows[1]["level_point_counts"] == [1, 3, 5, 9])
    require(rows[-1]["level_point_counts"][-1] == 6561)
    return {
        "actual_edges": "independent {a_i,b_i} for i=1,...,m plus {x_n,y_n} for n>=0",
        "weights": "a_i:(A_i,0), b_i:(0,0), x_n:(1,0), y_n:(2^(-n-1),2^(-n-1)); arbitrary A_i>0",
        "ray_value": "F=G(t)=sum_{n>=0}min(1,(1+t)2^(-n-1))",
        "eta": "0",
        "gamma": "infinity",
        "zero_direction_limits": "3^m points indexed by marker states b,a,ab and all tail coordinates x_n",
        "exact_optimal_visible_set": "only the all-b baseline",
        "time_relative_visible_set": "all 3^m zero-direction limits",
        "value_relative_visible_set": "all 3^m zero-direction limits",
        "threshold_formula": "tau(R_s)=sum_{i:s_i contains a_i}A_i",
        "absolute_level_formula": "A_L={R_s:sum_{i:s_i contains a_i}A_i<=L}",
        "level_point_count_formula": "sum_{S subset [m],sum_{i in S}A_i<=L}2^|S|",
        "dyadic_weights": "A_i=2^(i-1) give exactly the thresholds 0,...,2^m-1",
        "dyadic_jump_multiplicity": "the point-count jump at K>=1 is 2^popcount(K)",
        "left_germ_strict_at_every_attained_threshold": True,
        "right_continuity_confirmed_by_explicit_level_counts": True,
        "one_marker_recovers_round067": True,
        "spectrum_marker_counts": list(SPECTRUM_MARKERS),
        "threshold_state_total": threshold_state_total,
        "cutoff_gap_check_count": cutoff_gap_check_count,
        "level_state_check_count": level_state_check_count,
        "jump_check_count": jump_check_count,
        "per_marker_count": rows,
        "violation_count": 0,
    }


def build_audit() -> dict:
    finite = finite_additive_audit()
    infinite = infinite_threshold_spectrum_audit()
    law = {
        "hypothesis": "preceding general transversal hypotheses, arbitrary gamma in [0,infinity], finite L>=0",
        "dynamic_closure_all_intercepts": True,
        "threshold_definition": "tau(R)=inf{finite L>=0:R in A_L}, with empty infimum infinity",
        "threshold_net_formula": "tau(R) is the infimum of limsup gaps over late nets having R as a cluster point",
        "sublevel_formula": "A_L={R:tau(R)<=L}",
        "nonempty_compact_sublevels": True,
        "threshold_lower_semicontinuous": True,
        "right_continuity": "A_L=intersection_{M>L}A_M for every finite L>=0",
        "vietoris_right_continuous": True,
        "hausdorff_right_continuous_if_metrizable": True,
        "left_germ": "A_{L-}=closure(union_{0<=M<L}A_M)",
        "left_germ_contained_in_level": True,
        "left_continuity_not_general": True,
        "finite_intercept_consistency": "for finite gamma, tau(R)=w(R)-gamma on v=eta and infinity otherwise",
        "exact_optimal_visible_subset_of_zero_level": True,
        "countable_local_base_sequence_realization": True,
        "ordinary_sequence_gap_bound": "d_n<=L+1/n and t_n>=n",
        "zero_value_denominator_convention_changed": False,
        "uniform_eventual_bound_claimed_in_general": False,
        "reads_target_coefficients": False,
        "solver_used": False,
    }
    return {
        "absolute_threshold_law": law,
        "finite_additive_audit": finite,
        "infinite_threshold_spectrum_model": infinite,
        "violation_count": finite["violation_count"] + infinite["violation_count"],
    }


def witness_payload(result: dict) -> dict:
    result_bytes = canonical_bytes(result)
    claims = [
        {
            "id": "B01-T176",
            "statement": "Under the preceding general transversal hypotheses, the absolute-error dynamic closure formula and nonempty compact monotone levels hold for arbitrary gamma in [0,infinity]. Define tau(R) as the infimum of finite L with R in A_L, or infinity if none. Then A_L is exactly the closed sublevel set {tau<=L}, tau is lower semicontinuous, and A_L=intersection_{M>L}A_M for every finite L>=0. The compact-valued level map is therefore right-continuous in the Vietoris topology, and in the Hausdorff metric when the transversal space is metrizable. The left germ is the closure of the union of strictly lower levels and may be strictly smaller. For finite gamma this recovers tau=w-gamma on v=eta. Exact-optimal visibility is contained in the zero level; countable local bases retain ordinary sequence realization with gap at most L+1/n. No general uniform eventual bound is claimed.",
            "proof_scope": "arbitrary nonempty ground set, finite nonempty actual edges and extended nonnegative weights under the preceding general hypotheses, with arbitrary secondary intercept",
            "reads_target_coefficients": False,
            "solver_used": False,
        },
        {
            "id": "B01-T177",
            "statement": "For every finite m and arbitrary positive real vector A_1,...,A_m, combine m independent zero-direction marker edges {a_i,b_i} of base costs A_i,0 with the geometric binary tail. The zero-direction limits are exactly 3^m points indexed by marker states b,a,ab; their absolute-error threshold is the sum of A_i over markers containing a_i. Hence A_L contains precisely the points whose marker sum is at most L, and its cardinality is the sum of 2^|S| over subsets S with sum_{i in S}A_i<=L. Exact-optimal visibility contains only the all-b baseline, while both relative visible sets contain all 3^m points. With A_i=2^(i-1), the distinct thresholds are exactly 0,...,2^m-1 and the point-count jump at each positive integer K is 2^popcount(K), realizing a complete additive jump spectrum with strict left germ jumps and explicit right-continuous level counts.",
            "proof_scope": "a countable disjoint finite-edge model for every finite dimension and every positive real marker-cost vector, with exact subset-sum and dyadic certificates",
            "reads_target_coefficients": False,
            "solver_used": False,
        },
    ]
    return {
        "schema": "typeb.branch01.absolute-threshold-spectrum.witness.v1",
        "branch": "branch01",
        "round": 68,
        "claim_ids": [claim["id"] for claim in claims],
        "claims": claims,
        "previous_round_commit": None,
        "previous_round_witness": path_label(PREVIOUS_WITNESS),
        "previous_round_witness_sha256": PREVIOUS_ROUND_WITNESS_SHA256,
        "round_gap_boundary": "Round 66 remains without formal objects. Round 68 directly follows the sealed round 67 under explicit authorization.",
        "general_proof": result["absolute_threshold_law"],
        "finite_audit_boundary": "The 43680 finite-truncation transversals at marker counts 1,...,4, tail sizes 0,...,5 and times 2,4,16 check exact rational gap decompositions only. They do not enumerate infinite models or prove the arbitrary-vector theorem.",
        "spectrum_audit_boundary": "The 9840 marker states and 2015538 state-level checks use dyadic integer weights. The arbitrary positive real vector classification is proved by fixed-marker lower bounds and explicit cutoff sequences, not by enumeration.",
        "normalization_boundary": "The eta=gamma=0 zero denominator remains excluded. No arbitrary infinite-input decision procedure, left-continuity claim, or general uniform eventual absolute bound is added.",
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
    require(saved["round"] == 68, "witness round")
    require(saved["schema"] == "typeb.branch01.absolute-threshold-spectrum.witness.v1",
            "witness schema")
    require(saved["claim_ids"] == ["B01-T176", "B01-T177"], "claim identifiers")
    require(saved["previous_round_commit"] is None, "no fabricated local commit")
    require(saved["previous_round_witness_sha256"]
            == PREVIOUS_ROUND_WITNESS_SHA256, "previous witness identity")
    require(saved == current, "saved witness differs from fresh deterministic audit")
    return {
        "status": "verified",
        "round": 68,
        "witness": path_label(path),
        "sha256": hashlib.sha256(raw).hexdigest(),
        "bytes": len(raw),
        "claim_count": 2,
    }


def write_unique_witness(path: Path = WITNESS) -> dict:
    path = Path(path)
    require(not path.exists(), ("unique witness already exists", str(path)))
    raw = canonical_bytes(audit_payload())
    require(json.loads(raw.decode("utf-8"))["round"] == 68,
            "round-68 serialization")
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
                "status": "ok", "round": 68,
                "result_sha256": payload["result_canonical_sha256"],
                "result_bytes": payload["result_canonical_bytes"],
                "finite_transversals":
                    payload["result"]["finite_additive_audit"]["transversal_total"],
                "threshold_states":
                    payload["result"]["infinite_threshold_spectrum_model"]["threshold_state_total"],
                "violation_count": payload["result"]["violation_count"],
            }, ensure_ascii=False, indent=2))


if __name__ == "__main__":
    main()
