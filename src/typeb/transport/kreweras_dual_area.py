#!/usr/bin/env python3
"""Round 170: Kreweras dual area through Stump's type B area transport.

The construction uses no saved target.  Stump's bijection sends a path ideal I
to Phi(I) in rev(NC(B_n)), with area(I)=l_S(Phi(I)).  Put w=rev(Phi(I)) and
K(w)=c w^(-1), c=(1,2,...,n,-1).  The sole candidate is l_S(rev(K(w))).

The zero and full ideals give the arbitrary-order values n and n^2-1.  Thus the
candidate fails the necessary endpoint values n^2 and 0 for every n>=2.  Finite
NC enumeration checks conventions and joint distributions, not those proofs.
"""
from __future__ import annotations

import argparse
import hashlib
import itertools
import json
import math
import sys
from collections import Counter
from pathlib import Path

from typeb.core import research

ROOT = Path(__file__).resolve().parents[3]
DEFAULT_WITNESS = ROOT / "见证" / "运输" / "kreweras-dual-area.json"
EXHAUSTIVE_MAX_ORDER = 6
GROUP_CERTIFICATE_MAX_ORDER = 4
FORMULA_MAX_ORDER = 50


class VerificationError(ValueError):
    """A signed-permutation, transport, endpoint, or witness check failed."""


def require(condition: bool, message: object) -> None:
    if not condition:
        raise VerificationError(message)


def canonical_bytes(value: object) -> bytes:
    return (json.dumps(value, ensure_ascii=False, sort_keys=True,
                       separators=(",", ":")) + "\n").encode("utf-8")


def validate_signed_permutation(w: tuple[int, ...]) -> int:
    require(type(w) is tuple and len(w) >= 1, w)
    require(all(type(x) is int and x != 0 for x in w), w)
    require(sorted(abs(x) for x in w) == list(range(1, len(w) + 1)), w)
    return len(w)


def apply_signed(w: tuple[int, ...], i: int) -> int:
    n = validate_signed_permutation(w)
    require(type(i) is int and 1 <= abs(i) <= n, (w, i))
    return w[i - 1] if i > 0 else -w[-i - 1]


def signed_permutations(n: int):
    require(type(n) is int and n >= 1, n)
    for values in itertools.permutations(range(1, n + 1)):
        for signs in itertools.product((1, -1), repeat=n):
            yield tuple(value * sign for value, sign in zip(values, signs))


def identity(n: int) -> tuple[int, ...]:
    require(type(n) is int and n >= 1, n)
    return tuple(range(1, n + 1))


def coxeter_element(n: int) -> tuple[int, ...]:
    """The negative long cycle (1,2,...,n,-1) in one-line notation."""
    require(type(n) is int and n >= 1, n)
    return tuple(range(2, n + 1)) + (-1,)


def longest_element(n: int) -> tuple[int, ...]:
    require(type(n) is int and n >= 1, n)
    return tuple(range(-1, -n - 1, -1))


def compose(w: tuple[int, ...], v: tuple[int, ...]) -> tuple[int, ...]:
    """Return w composed with v, both acting on signed points."""
    n = validate_signed_permutation(w)
    require(validate_signed_permutation(v) == n, (w, v))
    return tuple(apply_signed(w, apply_signed(v, i)) for i in range(1, n + 1))


def inverse(w: tuple[int, ...]) -> tuple[int, ...]:
    """Inverse one-line notation; w(j)=-i implies w^(-1)(i)=-j."""
    n = validate_signed_permutation(w)
    out = []
    for i in range(1, n + 1):
        j = next(j for j in range(1, n + 1) if abs(apply_signed(w, j)) == i)
        out.append(j if apply_signed(w, j) == i else -j)
    return tuple(out)


def reverse_negatives(w: tuple[int, ...]) -> tuple[int, ...]:
    """Stump's rev: reverse the negative subsequence in one-line notation."""
    validate_signed_permutation(w)
    negative = [x for x in w if x < 0][::-1]
    stream = iter(negative)
    return tuple(next(stream) if x < 0 else x for x in w)


def inversion_number(w: tuple[int, ...]) -> int:
    validate_signed_permutation(w)
    return sum(w[i] > w[j] for i in range(len(w)) for j in range(i + 1, len(w)))


def coxeter_length(w: tuple[int, ...]) -> int:
    """Brenti's one-line formula for the type B simple-reflection length."""
    validate_signed_permutation(w)
    return inversion_number(w) - sum(x for x in w if x < 0)


def reflection_length(w: tuple[int, ...]) -> int:
    """Cycle form of l_T: n minus the number of positive paired cycles."""
    n = validate_signed_permutation(w)
    seen: set[int] = set()
    positive_pairs = 0
    for start in range(1, n + 1):
        if start in seen:
            continue
        x = start
        while x not in seen:
            seen.add(x)
            seen.add(-x)
            x = apply_signed(w, x)
        require(x in (start, -start), (w, start, x))
        positive_pairs += int(x == start)
    return n - positive_pairs


def kreweras(w: tuple[int, ...]) -> tuple[int, ...]:
    """AST convention K(w)=c w^(-1), with the fixed linear Coxeter element."""
    n = validate_signed_permutation(w)
    return compose(coxeter_element(n), inverse(w))


def is_noncrossing(w: tuple[int, ...]) -> bool:
    n = validate_signed_permutation(w)
    return reflection_length(w) + reflection_length(kreweras(w)) == n


def nc_elements(n: int) -> list[tuple[int, ...]]:
    require(type(n) is int and n >= 1, n)
    return [w for w in signed_permutations(n) if is_noncrossing(w)]


def nc_record(w: tuple[int, ...]) -> dict:
    n = validate_signed_permutation(w)
    require(is_noncrossing(w), w)
    dual = kreweras(w)
    require(is_noncrossing(dual), (w, dual))
    original = coxeter_length(reverse_negatives(w))
    statistic = coxeter_length(reverse_negatives(dual))
    require(0 <= original <= n * n and 0 <= statistic <= n * n, (w, original, statistic))
    return {
        "order": n,
        "w": list(w),
        "rev_w": list(reverse_negatives(w)),
        "original_area": original,
        "kreweras_w": list(dual),
        "rev_kreweras_w": list(reverse_negatives(dual)),
        "statistic": statistic,
        "reflection_length": reflection_length(w),
        "dual_reflection_length": reflection_length(dual),
    }


def group_certificate(n: int) -> dict:
    require(type(n) is int and 1 <= n <= GROUP_CERTIFICATE_MAX_ORDER, n)
    e = identity(n)
    c = coxeter_element(n)
    w0 = longest_element(n)
    count = 0
    for w in signed_permutations(n):
        wi = inverse(w)
        require(compose(w, wi) == e and compose(wi, w) == e, (n, w, wi))
        require(inverse(wi) == w, (n, w, wi))
        require(compose(w, e) == w and compose(e, w) == w, (n, w))
        require(reverse_negatives(reverse_negatives(w)) == w, (n, w))
        require(coxeter_length(wi) == coxeter_length(w), (n, w))
        require(reflection_length(wi) == reflection_length(w), (n, w))
        count += 1
    require(apply_signed(c, n) == -1, (n, c))
    require(apply_signed(c, -1) == (1 if n == 1 else -2), (n, c))
    require(coxeter_length(c) == n and reflection_length(c) == n, (n, c))
    require(coxeter_length(w0) == n * n and reflection_length(w0) == n, (n, w0))
    require(is_noncrossing(e) and is_noncrossing(c), n)
    return {"order": n, "signed_permutations_checked": count,
            "inverse_composition_checks": 2 * count,
            "rev_involution_checks": count}


def endpoint_permutations(n: int) -> dict[str, tuple[int, ...]]:
    """NC representatives forced by unique minimum and maximum Coxeter length."""
    require(type(n) is int and n >= 1, n)
    return {"zero": identity(n), "full": reverse_negatives(longest_element(n))}


def endpoint_certificate(n: int) -> dict:
    require(type(n) is int and n >= 1, n)
    result = {"order": n, "endpoints": {}}
    expected = {
        "zero": {"original_area": 0, "statistic": n,
                 "w": list(identity(n)), "kreweras_w": list(coxeter_element(n))},
        "full": {"original_area": n * n, "statistic": n * n - 1,
                 "w": list(range(-n, 0)),
                 "kreweras_w": [1] + list(range(-n, -1))},
    }
    for name, w in endpoint_permutations(n).items():
        row = nc_record(w)
        for key, value in expected[name].items():
            require(row[key] == value, (n, name, key, row[key], value))
        row["necessary_partner_value"] = n * n if name == "zero" else 0
        row["necessary_endpoint_passes"] = row["statistic"] == row["necessary_partner_value"]
        result["endpoints"][name] = row
    full_dual_rev = result["endpoints"]["full"]["rev_kreweras_w"]
    require(full_dual_rev == [1] + list(range(-2, -n - 1, -1)), (n, full_dual_rev))
    return result


def verify_order(n: int) -> dict:
    require(type(n) is int and 1 <= n <= EXHAUSTIVE_MAX_ORDER, n)
    scanned = 0
    nc = []
    for w in signed_permutations(n):
        scanned += 1
        if is_noncrossing(w):
            nc.append(w)
    require(len(nc) == math.comb(2 * n, n), (n, len(nc)))
    nc_set = set(nc)
    original_marginal: Counter = Counter()
    dual_marginal: Counter = Counter()
    joint: Counter = Counter()
    for w in nc:
        dual = kreweras(w)
        require(dual in nc_set, (n, w, dual))
        a = coxeter_length(reverse_negatives(w))
        s = coxeter_length(reverse_negatives(dual))
        original_marginal[a] += 1
        dual_marginal[s] += 1
        joint[a, s] += 1
    path_marginal = Counter(research.area(word) for word in research.enumerate_paths(n))
    require(original_marginal == path_marginal, (n, original_marginal, path_marginal))
    require(min(original_marginal) == 0 and max(original_marginal) == n * n, n)
    return {
        "order": n,
        "signed_permutations_scanned": scanned,
        "nc_count": len(nc),
        "expected_nc_count": math.comb(2 * n, n),
        "kreweras_closure_checks": len(nc),
        "area_range": [min(original_marginal), max(original_marginal)],
        "original_area_marginal_matches_paths": True,
        "dual_area_marginal_matches_original": dual_marginal == original_marginal,
        "original_area_histogram": [[a, original_marginal[a]] for a in sorted(original_marginal)],
        "dual_area_histogram": [[s, dual_marginal[s]] for s in sorted(dual_marginal)],
        "area_dual_histogram": [[a, s, joint[a, s]] for a, s in sorted(joint)],
        "joint_cells": len(joint),
    }


def build_analysis() -> dict:
    # Group conventions and the fixed NC construction precede every partner audit.
    groups = [group_certificate(n) for n in range(1, GROUP_CERTIFICATE_MAX_ORDER + 1)]
    orders = [verify_order(n) for n in range(1, EXHAUSTIVE_MAX_ORDER + 1)]
    endpoints = [endpoint_certificate(n) for n in range(1, FORMULA_MAX_ORDER + 1)]
    examples = [nc_record(w) for w in nc_elements(2)]
    audit = {
        "necessary_conditions_source": (
            "Stump area transport, unique Coxeter-length extrema, and the necessary "
            "zero/full partner endpoint values; no saved target coefficients"
        ),
        "necessary_endpoint_values": {"zero": "n^2", "full": 0},
        "zero_endpoint_obstruction_orders": [],
        "full_endpoint_obstruction_orders": [],
        "candidate_surviving_all_n_at_least_2": False,
        "partner_candidates_constructed": 0,
        "ordinary_rowmotion_area_distinction": (
            "Rowmotion sends the full root ideal to the empty ideal, whose area is 0; "
            "the fixed Kreweras--Stump composite has value n^2-1 there instead."
        ),
    }
    for row in endpoints:
        n = row["order"]
        if n >= 2:
            require(not row["endpoints"]["zero"]["necessary_endpoint_passes"], n)
            require(not row["endpoints"]["full"]["necessary_endpoint_passes"], n)
            audit["zero_endpoint_obstruction_orders"].append(n)
            audit["full_endpoint_obstruction_orders"].append(n)
    require(audit["zero_endpoint_obstruction_orders"] ==
            list(range(2, FORMULA_MAX_ORDER + 1)), audit)
    require(audit["full_endpoint_obstruction_orders"] ==
            list(range(2, FORMULA_MAX_ORDER + 1)), audit)
    return {
        "metadata": {
            "round": 170,
            "section": 176,
            "title": "Kreweras dual area and the two Coxeter-length endpoint obstructions",
            "target_file_read": False,
            "saved_target_compared": False,
            "solver_used": False,
            "central_closure_or_zeta_used": False,
            "natural_area_partner_constructed": False,
            "individual_second_exponent_identified": False,
            "original_problem_solved": False,
            "literature_boundary": (
                "Stump theorem 2.48 and proposition 2.58 supply the area transport; "
                "Armstrong--Stump--Thomas supply K(w)=c w^(-1) and its relation to "
                "rowmotion. These are explicit literature reproductions. The two "
                "endpoint evaluations are direct consequences, not a priority claim."
            ),
        },
        "definitions": {
            "signed_permutation": "w(-i)=-w(i), represented by [w(1),...,w(n)]",
            "coxeter_element": "c=(1,2,...,n,-1)=[2,...,n,-1]",
            "rev": "reverse the negative subsequence of one-line notation",
            "coxeter_length": "inv([w_1,...,w_n])-sum_{w_i<0}w_i",
            "reflection_length": "n minus the number of positive paired cycles",
            "NC": "{w:l_T(w)+l_T(c w^(-1))=n}",
            "kreweras": "K(w)=c w^(-1)",
            "stump_transport": (
                "Phi(I(D)) lies in rev(NC); w(D)=rev(Phi(I(D))); "
                "area(D)=l_S(Phi(I(D)))=l_S(rev(w(D)))"
            ),
            "statistic": "s_kd(D)=l_S(rev(K(w(D))))",
            "zero_full_nc_representatives": {
                "zero": "e=[1,...,n]", "full": "rev(w0)=[-n,...,-1]"
            },
        },
        "group_certificates": groups,
        "exhaustive_orders": orders,
        "closed_form_endpoints": endpoints,
        "order_two_explicit_records": examples,
        "isolated_audit": audit,
        "summary": {
            "group_certificate_order_range": [1, GROUP_CERTIFICATE_MAX_ORDER],
            "group_signed_permutations_checked": sum(
                row["signed_permutations_checked"] for row in groups),
            "exhaustive_order_range": [1, EXHAUSTIVE_MAX_ORDER],
            "signed_permutations_scanned": sum(row["signed_permutations_scanned"] for row in orders),
            "nc_elements_checked": sum(row["nc_count"] for row in orders),
            "kreweras_closure_checks": sum(row["kreweras_closure_checks"] for row in orders),
            "joint_cells_checked": sum(row["joint_cells"] for row in orders),
            "closed_form_endpoint_orders": len(endpoints),
            "zero_endpoint_obstructions": len(audit["zero_endpoint_obstruction_orders"]),
            "full_endpoint_obstructions": len(audit["full_endpoint_obstruction_orders"]),
            "partner_candidates_constructed": 0,
        },
        "evidence_boundary": {
            "arbitrary_order_results": [
                "Stump transport makes e and rev(w0) the NC representatives of the zero and full ideals",
                "K(e)=c and l_S(rev(c))=l_S(c)=n",
                "for u=rev(w0)=[-n,...,-1], u^(-1)=u and K(u)=[1,-n,...,-2]",
                "rev(K(u))=[1,-2,...,-n] has Coxeter length n^2-1",
                "s_kd(Z_n)=n and s_kd(F_n)=n^2-1 for every n>=1",
                "the candidate fails both necessary endpoint conditions for every n>=2",
                "at the full ideal the candidate differs from area after ordinary root-poset rowmotion",
            ],
            "finite_computation": (
                "Group axioms and the two lengths are replayed through order 4; NC and "
                "joint distributions are enumerated through order 6; endpoint formulas "
                "are replayed through order 50. These checks do not replace the proofs."
            ),
            "finite_dual_marginal_observation": (
                "The dual and original one-variable area marginals agree through order 6. "
                "No arbitrary-order equality or area-partner conclusion is inferred."
            ),
            "saved_target_audit": (
                "An isolated comparison after fixing the construction is restricted to "
                "orders 1 through 4 in the round test. It is not an input to this witness."
            ),
            "does_not_exclude": [
                "other noncrossing models, bijections, or statistics not defined here",
                "constructions obtained by changing the fixed Coxeter/Kreweras convention",
                "nonlocal or nonlinear statistics outside this fixed composite",
                "the existence of a natural area partner",
            ],
            "natural_area_partner_constructed": False,
            "actual_individual_second_exponent_identified": False,
            "arbitrary_order_saved_target_proved": False,
            "complete_target_decomposition_constructed": False,
            "original_problem_solved": False,
        },
    }


def write_new(result: dict, output: Path) -> None:
    require(not output.exists(), f"refuse to overwrite {output}")
    output.parent.mkdir(parents=True, exist_ok=True)
    output.write_bytes(canonical_bytes(result))


def verify_witness(path: Path = DEFAULT_WITNESS) -> dict:
    raw = path.read_bytes()
    saved = json.loads(raw)
    require(raw == canonical_bytes(saved), "noncanonical witness bytes")
    rebuilt = build_analysis()
    require(saved == rebuilt, "field mismatch between saved and rebuilt witness")
    require(raw == canonical_bytes(rebuilt), "byte mismatch after rebuild")
    return saved


def main() -> None:
    parser = argparse.ArgumentParser()
    parser.add_argument("--verify", action="store_true")
    parser.add_argument("--witness", type=Path, default=DEFAULT_WITNESS)
    parser.add_argument("--output", type=Path)
    args = parser.parse_args()
    if not __debug__:
        print("optimized mode is refused by the main witness entry point", file=sys.stderr)
        raise SystemExit(2)
    if args.output is not None:
        require(not args.verify, "--output and --verify are mutually exclusive")
        result = build_analysis()
        write_new(result, args.output)
        print(json.dumps({
            "status": "written", "bytes": args.output.stat().st_size,
            "sha256": hashlib.sha256(args.output.read_bytes()).hexdigest(),
            "summary": result["summary"],
        }, ensure_ascii=False, sort_keys=True, indent=2))
        return
    require(args.verify, "use --verify or an explicit new --output path")
    result = verify_witness(args.witness)
    raw = args.witness.read_bytes()
    print(json.dumps({
        "status": "ok", "round": 170, "bytes": len(raw),
        "sha256": hashlib.sha256(raw).hexdigest(), "summary": result["summary"],
    }, ensure_ascii=False, sort_keys=True, indent=2))


if __name__ == "__main__":
    main()
