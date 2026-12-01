#!/usr/bin/env python3
"""Round 74: near-top modification bounds for every stable partition string.

For lambda partition of r<=n-2 with largest part a, the formal stable string
has (m,M,L)=(a,N-a-2r,N+1-2r-2a), entry size 2r+a, end size N-a, and constant
size defect r.  If all such strings are realized by pairwise vertex-disjoint
saturated chains while modifying the simple defect only on a support S, then
layer r needs at least (T_r+1)p(r)-A(r)-1 modified vertices, where A(r) is the
sum of largest parts.  The bound combines the old-defect size threshold with
the unique old-defect extremum at size N-T_r.

The current canonical and augmented hook families are compared with the whole
formal stable family.  Missing-partition lists and frozen-completion bounds are
computed without reading saved target coefficients or calling a solver.  C002
is only the conjectural application of the formal stable string parameters;
this module neither proves C002 nor constructs the missing chains.
"""

from __future__ import annotations

import argparse
import functools
import hashlib
import json
from pathlib import Path

from typeb.rowmotion import defect_preserving_rewiring as dpr
from typeb.rowmotion import defect_top_depth_threshold as dtt
from typeb.rowmotion import five_string_boundary_transport as fs
from typeb.rowmotion import global_strict_partition as gsp
from typeb.rowmotion import triangular_layer_transport as tri

Partition = tuple[int, ...]
ROOT = Path(__file__).resolve().parents[3]
VerificationError = dpr.VerificationError
require = dpr.require


def validate_order(n: int) -> None:
    require(type(n) is int and n >= 2, n)


def triangular(r: int) -> int:
    require(type(r) is int and r >= 0, r)
    return r * (r + 1) // 2


def validate_partition(partition: Partition) -> None:
    require(type(partition) is tuple, partition)
    require(all(type(part) is int and part > 0 for part in partition), partition)
    require(all(partition[i] >= partition[i + 1]
                for i in range(len(partition) - 1)), partition)


@functools.lru_cache(maxsize=None)
def ordinary_partitions(r: int) -> tuple[Partition, ...]:
    """All ordinary partitions, decreasing and reverse-lexicographically sorted."""
    require(type(r) is int and r >= 0, r)
    if r == 0:
        return ((),)
    out: list[Partition] = []

    def visit(remaining: int, maximum: int, prefix: Partition) -> None:
        if remaining == 0:
            out.append(prefix)
            return
        for part in range(min(remaining, maximum), 0, -1):
            visit(remaining - part, part, prefix + (part,))

    visit(r, r, ())
    result = tuple(sorted(out, reverse=True))
    require(len(result) == len(set(result)), (r, "duplicate partitions"))
    for partition in result:
        validate_partition(partition)
        require(sum(partition) == r, (r, partition))
    return result


def hook_partition(r: int) -> Partition:
    require(type(r) is int and r >= 0, r)
    return (1,) * r


@functools.lru_cache(maxsize=None)
def _partition_totals(maximum: int) -> tuple[tuple[int, ...], tuple[int, ...]]:
    """Return p(r), A(r), using bounded-part DP rather than partition enumeration."""
    require(type(maximum) is int and maximum >= 0, maximum)
    bounded = [[0] * (maximum + 1) for _ in range(maximum + 1)]
    bounded[0][0] = 1
    for part in range(1, maximum + 1):
        row = bounded[part]
        previous = bounded[part - 1]
        for size in range(maximum + 1):
            row[size] = previous[size] + (row[size - part] if size >= part else 0)
    p = tuple(bounded[min(r, maximum)][r] for r in range(maximum + 1))
    largest = [0] * (maximum + 1)
    for r in range(1, maximum + 1):
        # Partitions with largest part exactly k become partitions of r-k
        # with all parts at most k after deleting one largest part.
        largest[r] = sum(k * bounded[k][r - k] for k in range(1, r + 1))
    for r in range(maximum + 1):
        enumerated = ordinary_partitions(r) if r <= 10 else None
        if enumerated is not None:
            require(p[r] == len(enumerated), (r, "partition DP"))
            require(largest[r] == sum(part[0] if part else 0 for part in enumerated),
                    (r, "largest-part DP"))
    return p, tuple(largest)


def partition_totals(maximum: int) -> dict[str, list[int]]:
    p, largest = _partition_totals(maximum)
    return {"partition_counts": list(p), "largest_part_sums": list(largest)}


def stable_string_parameters(n: int, partition: Partition) -> dict:
    validate_order(n)
    validate_partition(partition)
    N = n * n
    r = sum(partition)
    a = partition[0] if partition else 0
    require(r <= n - 2, (n, partition, "outside stable range"))
    m, M, L = a, N - a - 2 * r, N + 1 - 2 * r - 2 * a
    entry, end = 2 * r + a, N - a
    require((entry, end) == (N - M, N - m), (n, partition, "endpoints"))
    require(L == end - entry + 1 and L >= 1, (n, partition, "length"))
    require((entry + end - N) // 2 == r, (n, partition, "defect"))
    if r:
        T = triangular(r)
        # The whole interval a<=j<=T_r is below the top area M.
        require(M >= T, (n, partition, "near-top interval does not fit"))
        require(a <= T, (n, partition, "largest part"))
    return {
        "partition": list(partition), "size": r, "largest_part": a,
        "m": m, "M": M, "L": L, "entry_size": entry, "end_size": end,
        "simple_defect_required": r,
    }


def layer_bound_from_totals(r: int, p_r: int, largest_sum: int) -> dict:
    require(type(r) is int and r >= 0, r)
    require(type(p_r) is int and p_r >= 1, (r, p_r))
    require(type(largest_sum) is int and largest_sum >= 0, (r, largest_sum))
    T = triangular(r)
    threshold = T * p_r - largest_sum
    extremal = p_r - 1 if r else 0
    total = threshold + extremal
    require(total == ((T + 1) * p_r - largest_sum - 1 if r else 0), r)
    return {
        "r": r, "T_r": T, "partition_count": p_r,
        "largest_part_sum": largest_sum,
        "threshold_modifications": threshold,
        "unique_extremal_additional_modifications": extremal,
        "layer_modification_lower_bound": total,
    }


def layer_bound(r: int) -> dict:
    p, largest = _partition_totals(r)
    return layer_bound_from_totals(r, p[r], largest[r])


def _simple_defect(n: int, partition: Partition) -> int:
    even_sum = sum(partition[1::2])
    w = 2 * n - 1 - (partition[0] if partition else 0)
    return min(even_sum, w)


def _near_top_census(n: int, fitted: list[Partition]) -> list[dict]:
    records = []
    N = n * n
    for r in range(1, n - 1):
        T = triangular(r)
        for j in range(1, T + 1):
            members = [part for part in fitted
                       if sum(part) == N - j and _simple_defect(n, part) == r]
            expected = 1 if j == T else 0
            require(len(members) == expected, (n, r, j, len(members)))
            if j == T:
                require(members == [dtt.extremal_partition(n, r)],
                        (n, r, j, members))
            records.append({
                "r": r, "deficiency_j": j, "size": N - j,
                "old_defect_vertex_count": len(members),
                "unique_extremal": j == T,
            })
    return records


def _stable_partitions(n: int) -> list[Partition]:
    validate_order(n)
    return [part for r in range(n - 1) for part in ordinary_partitions(r)]


def _current_partitions(n: int, augmented: bool) -> list[Partition]:
    validate_order(n)
    require(type(augmented) is bool, augmented)
    current = [hook_partition(r) for r in range(n)]
    if augmented:
        require(n >= 5, n)
        current.append((2,))
    return current


def _check_current_chains(n: int, augmented: bool, current: list[Partition]) -> None:
    chains = tri.augmented_chains(n) if augmented else tri.canonical_chains(n)
    require(len(chains) == len(current), (n, augmented, len(chains), len(current)))
    for partition, chain in zip(current, chains):
        expected = stable_string_parameters(n, partition) if sum(partition) <= n - 2 else None
        N = n * n
        r = sum(partition)
        a = partition[0] if partition else 0
        entry, end, length = 2 * r + a, N - a, N + 1 - 2 * r - 2 * a
        require((sum(chain[0]), sum(chain[-1]), len(chain)) == (entry, end, length),
                (n, augmented, partition, "current chain parameters"))
        if expected is not None:
            require((expected["entry_size"], expected["end_size"], expected["L"]) ==
                    (entry, end, length), (n, partition, "stable comparison"))


def current_family_comparison(n: int, augmented: bool = False,
                              check_current_chains: bool = True) -> dict:
    validate_order(n)
    require(type(augmented) is bool and (not augmented or n >= 5), (n, augmented))
    stable = _stable_partitions(n)
    current = _current_partitions(n, augmented)
    stable_set, current_set = set(stable), set(current)
    require(len(stable_set) == len(stable) and len(current_set) == len(current),
            (n, augmented, "duplicate labels"))
    if check_current_chains:
        _check_current_chains(n, augmented, current)
    missing = sorted(stable_set - current_set, key=lambda part: (sum(part), part), reverse=True)
    outside = sorted(current_set - stable_set, key=lambda part: (sum(part), part), reverse=True)
    require(outside == [hook_partition(n - 1)], (n, augmented, outside))
    p, largest = _partition_totals(n - 2)
    first_missing_layer = 3 if augmented else 2
    delta_layers = []
    for r in range(first_missing_layer, n - 1):
        T = triangular(r)
        delta = (T + 1) * (p[r] - 1) + 1 - largest[r]
        direct = sum(T - part[0] for part in ordinary_partitions(r)
                     if part != hook_partition(r)) + p[r] - 1
        require(delta == direct, (n, augmented, r, delta, direct))
        delta_layers.append({"r": r, "additional_modification_lower_bound": delta})
    stable_count = sum(p)
    common_count = n if augmented else n - 1
    require(len(missing) == stable_count - common_count, (n, augmented, "missing count"))
    require(all(sum(part) >= first_missing_layer for part in missing),
            (n, augmented, "unexpected missing layer"))
    return {
        "n": n, "augmented": augmented,
        "stable_chain_count": stable_count,
        "current_chain_count": len(current),
        "common_stable_chain_count": len(stable_set & current_set),
        "missing_stable_partitions": [list(part) for part in missing],
        "missing_stable_chain_count": len(missing),
        "current_partitions_outside_stable_range": [list(part) for part in outside],
        "frozen_completion_additional_modification_lower_bound":
            sum(row["additional_modification_lower_bound"] for row in delta_layers),
        "frozen_completion_by_layer": delta_layers,
        "outside_range_is_not_a_target_counterexample": True,
    }


def detailed_order_certificate(n: int) -> dict:
    validate_order(n)
    require(n <= 8, (n, "detailed enumeration is fixed to orders 2 through 8"))
    fitted = gsp.fitted_strict_partitions(n)
    census = _near_top_census(n, fitted)
    layers = []
    for r in range(1, n - 1):
        strings = []
        T = triangular(r)
        for partition in ordinary_partitions(r):
            row = stable_string_parameters(n, partition)
            a = row["largest_part"]
            row["mandatory_modified_deficiencies"] = list(range(a, T))
            row["threshold_modification_count"] = T - a
            row["covers_unique_extremal_size"] = True
            require(len(row["mandatory_modified_deficiencies"]) == T - a,
                    (n, partition, "modification interval"))
            strings.append(row)
        bound = layer_bound(r)
        direct = sum(row["threshold_modification_count"] for row in strings)
        require(bound["threshold_modifications"] == direct, (n, r, "layer sum"))
        layers.append({"summary": bound, "strings": strings})
    p, largest = _partition_totals(n - 2)
    stable_bound = sum(layer_bound_from_totals(r, p[r], largest[r])
                       ["layer_modification_lower_bound"] for r in range(1, n - 1))
    canonical = current_family_comparison(n, False)
    augmented = current_family_comparison(n, True) if n >= 5 else None
    return {
        "n": n,
        "fitted_strict_partition_count": len(fitted),
        "near_top_old_defect_census": census,
        "layers": layers,
        "stable_modification_lower_bound": stable_bound,
        "canonical_comparison": canonical,
        "augmented_comparison": augmented,
    }


def formula_order_certificate(n: int) -> dict:
    """Pure closed-form/DP replay; no fitted-partition or path enumeration."""
    validate_order(n)
    p, largest = _partition_totals(n - 2)
    layers = [layer_bound_from_totals(r, p[r], largest[r]) for r in range(1, n - 1)]
    stable_count = sum(p)
    stable_bound = sum(row["layer_modification_lower_bound"] for row in layers)
    canonical_delta = sum((triangular(r) + 1) * (p[r] - 1) + 1 - largest[r]
                          for r in range(2, n - 1))
    augmented_delta = sum((triangular(r) + 1) * (p[r] - 1) + 1 - largest[r]
                          for r in range(3, n - 1)) if n >= 5 else None
    result = {
        "n": n,
        "stable_chain_count": stable_count,
        "stable_modification_lower_bound": stable_bound,
        "layers": layers,
        "canonical": {
            "current_chain_count": n,
            "common_stable_chain_count": n - 1,
            "missing_stable_chain_count": stable_count - (n - 1),
            "outside_stable_chain_count": 1,
            "frozen_completion_additional_modification_lower_bound": canonical_delta,
        },
        "augmented": None,
    }
    if n >= 5:
        result["augmented"] = {
            "current_chain_count": n + 1,
            "common_stable_chain_count": n,
            "missing_stable_chain_count": stable_count - n,
            "outside_stable_chain_count": 1,
            "frozen_completion_additional_modification_lower_bound": augmented_delta,
        }
    return result


def _digest_json(value: object) -> str:
    packed = json.dumps(value, ensure_ascii=False, separators=(",", ":"))
    return hashlib.sha256(packed.encode()).hexdigest()


def build_analysis(max_n: int = 8, formula_max_n: int = 60) -> dict:
    require(type(max_n) is int and 2 <= max_n <= 8, max_n)
    require(type(formula_max_n) is int and max_n <= formula_max_n <= 60,
            formula_max_n)
    detailed = [detailed_order_certificate(n) for n in range(2, max_n + 1)]
    formulas = [formula_order_certificate(n) for n in range(2, formula_max_n + 1)]
    for row in detailed:
        formula = formulas[row["n"] - 2]
        require(row["stable_modification_lower_bound"] ==
                formula["stable_modification_lower_bound"], (row["n"], "bound replay"))
        for augmented in (False, True):
            key = "augmented" if augmented else "canonical"
            comparison = row["augmented_comparison"] if augmented else row["canonical_comparison"]
            expected = formula[key]
            if comparison is None:
                require(expected is None, (row["n"], key))
                continue
            require(comparison["missing_stable_chain_count"] ==
                    expected["missing_stable_chain_count"] and
                    comparison["frozen_completion_additional_modification_lower_bound"] ==
                    expected["frozen_completion_additional_modification_lower_bound"],
                    (row["n"], key, "comparison replay"))
    maximum = detailed[-1]
    formula_maximum = formulas[-1]
    result = {
        "witness_kind": "stable_partition_defect_bound",
        "round": 74,
        "generation": {
            "detailed_orders": [2, max_n],
            "formula_orders": [2, formula_max_n],
            "reads_saved_target": False,
            "calls_solver": False,
            "project_dependencies": [
                "defect_preserving_rewiring.py", "defect_top_depth_threshold.py",
                "five_string_boundary_transport.py", "global_strict_partition.py",
                "triangular_layer_transport.py",
            ],
        },
        "definitions": {
            "N": "n^2", "T_r": "r(r+1)/2",
            "A_r": "sum of largest parts over ordinary partitions of r",
            "stable_string": "(m,M,L)=(a,N-a-2r,N+1-2r-2a)",
            "entry_size": "2r+a", "end_size": "N-a", "defect": "r",
            "layer_bound": "(T_r+1)p(r)-A(r)-1",
            "frozen_augmented_delta_r":
                "(T_r+1)(p(r)-1)+1-A(r), r>=3; delta_2=0",
        },
        "detailed_orders": detailed,
        "formula_orders": formulas,
        "summary": {
            "detailed_order_count": len(detailed),
            "formula_order_count": len(formulas),
            "maximum_detailed_order": max_n,
            "maximum_formula_order": formula_max_n,
            "fitted_partitions_at_maximum_detailed_order":
                maximum["fitted_strict_partition_count"],
            "stable_modification_lower_bound_at_maximum_detailed_order":
                maximum["stable_modification_lower_bound"],
            "stable_chain_count_at_maximum_formula_order":
                formula_maximum["stable_chain_count"],
            "stable_modification_lower_bound_at_maximum_formula_order":
                formula_maximum["stable_modification_lower_bound"],
            "canonical_missing_at_maximum_formula_order":
                formula_maximum["canonical"]["missing_stable_chain_count"],
            "augmented_missing_at_maximum_formula_order":
                formula_maximum["augmented"]["missing_stable_chain_count"],
            "round_73_canonical_hooks_realize_their_individual_bounds": True,
            "round_72_two_defect_two_chains_realize_layer_two_bound": True,
            "general_stable_family_constructed": False,
            "general_bound_proved_sharp": False,
            "C002_proved": False,
            "natural_area_partner_found": False,
            "complete_target_string_decomposition": False,
            "original_problem_solved": False,
        },
    }
    result["analysis_digest"] = _digest_json(result)
    return result


def verify_witness(path: str | Path) -> dict:
    raw = json.loads(Path(path).read_text(encoding="utf-8"))
    generation = raw.get("generation", {})
    detailed = generation.get("detailed_orders", [None, None])[1]
    formula = generation.get("formula_orders", [None, None])[1]
    rebuilt = build_analysis(detailed, formula)
    require(raw == rebuilt, "saved witness differs from deterministic reconstruction")
    return rebuilt["summary"]


def main() -> None:
    if not __debug__:
        raise VerificationError("optimized mode is refused; explicit checks must remain active")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--max-n", type=int, default=8)
    parser.add_argument("--formula-max-n", type=int, default=60)
    parser.add_argument("--output")
    parser.add_argument("--verify")
    parser.add_argument("--force", action="store_true")
    args = parser.parse_args()
    if args.verify:
        print(json.dumps(verify_witness(args.verify), ensure_ascii=False, indent=2))
        return
    output = Path(args.output) if args.output else None
    if output is not None and output.exists() and not args.force:
        raise VerificationError("refusing to overwrite an existing output without --force")
    result = build_analysis(args.max_n, args.formula_max_n)
    text = json.dumps(result, ensure_ascii=False, indent=2) + "\n"
    if output is None:
        print(text)
    else:
        output.write_text(text, encoding="utf-8")
        print(json.dumps({"output": str(output),
                          "sha256": hashlib.sha256(text.encode()).hexdigest()}, indent=2))


if __name__ == "__main__":
    main()
