#!/usr/bin/env python3
"""Round 173: Reiner block type does not determine Stump's transported area.

For 1<=j<=n, put w_(n,j)=(1,...,j-1,-j,j+1,...,n).  Its orbit
partition has zero block {j,-j} and n-1 pairs of nonzero singleton blocks.
Since w_(n,j) is an involution, K(w)=cw.  The dual has one positive paired
n-cycle, so l_T(w)+l_T(K(w))=1+(n-1)=n.  Brenti's one-line formula gives
l_S(rev(w_(n,j)))=(j-1)+j=2j-1.

Thus the Reiner type lambda=(1^(n-1)), with zero block of size two recovered
from n-|lambda|=1, contains exactly n NC elements and realizes the n distinct
areas 1,3,...,2n-1.  This proves area non-recoverability for every n>=2.  It
is NOT an area-partner exclusion: a statistic constant on this fiber can still
satisfy or fail the partner definition only after a separate distribution or
necessary-condition argument.  No saved target is read and no type-weighted
partner variant is scanned.
"""
from __future__ import annotations

import argparse
import hashlib
import json
import math
import sys
from collections import Counter, defaultdict
from pathlib import Path

from typeb.transport import kreweras_dual_area as kd

ROOT = Path(__file__).resolve().parents[3]
DEFAULT_WITNESS = ROOT / "见证" / "运输" / "reiner-block-type-area.json"
EXHAUSTIVE_MAX_ORDER = 6
FORMULA_MAX_ORDER = 50


class VerificationError(ValueError):
    """A cycle, block-type, area, enumeration, or witness check failed."""


def require(condition: bool, message: object) -> None:
    if not condition:
        raise VerificationError(message)


def canonical_bytes(value: object) -> bytes:
    return (json.dumps(value, ensure_ascii=False, sort_keys=True,
                       separators=(",", ":")) + "\n").encode("utf-8")


def validate_order_index(n: int, j: int) -> None:
    require(type(n) is int and n >= 1, n)
    require(type(j) is int and 1 <= j <= n, (n, j))


def family_element(n: int, j: int) -> tuple[int, ...]:
    """The identity with its j-th one-line entry replaced by -j."""
    validate_order_index(n, j)
    return tuple(-i if i == j else i for i in range(1, n + 1))


def expected_dual(n: int, j: int) -> tuple[int, ...]:
    """c*w_(n,j): negate the j-th entry of c's one-line notation."""
    validate_order_index(n, j)
    values = list(range(2, n + 1)) + [-1]
    values[j - 1] = -values[j - 1]
    return tuple(values)


def expected_dual_orbit(n: int, j: int) -> tuple[int, ...]:
    """The positive n-cycle of K(w_(n,j)), started at 1."""
    validate_order_index(n, j)
    return tuple(range(1, j + 1)) + tuple(range(-(j + 1), -n - 1, -1))


def orbit_from(w: tuple[int, ...], start: int) -> tuple[int, ...]:
    n = kd.validate_signed_permutation(w)
    require(type(start) is int and 1 <= abs(start) <= n, (w, start))
    result = []
    x = start
    while x not in result:
        result.append(x)
        x = kd.apply_signed(w, x)
    require(x == start, (w, start, x))
    return tuple(result)


def orbit_blocks(w: tuple[int, ...]) -> list[tuple[int, ...]]:
    """All w-orbits on [±n]; their supports are the cycle-map blocks."""
    n = kd.validate_signed_permutation(w)
    unseen = set(range(1, n + 1)) | set(range(-n, 0))
    blocks = []
    while unseen:
        start = min(unseen, key=lambda x: (abs(x), x))
        block = orbit_from(w, start)
        require(all(x in unseen for x in block), (w, block))
        for x in block:
            unseen.remove(x)
        blocks.append(block)
    require(not unseen, w)
    return blocks


def block_type(w: tuple[int, ...]) -> tuple[int, tuple[int, ...]]:
    """Return (full zero-block size, sorted nonzero paired-block sizes).

    Reiner's integer partition type is the second component alone.  The first
    component is equivalent extra information: if the zero block has size 2k,
    then k=n-|lambda|; absence is encoded by zero.  On NC elements the standard
    cycle-block isomorphism permits at most one zero orbit.
    """
    n = kd.validate_signed_permutation(w)
    require(kd.is_noncrossing(w), ("block type is requested outside NC", w))
    zero_sizes = []
    pair_sizes = []
    seen: set[frozenset[int]] = set()
    for block in orbit_blocks(w):
        support = frozenset(block)
        require(len(support) == len(block), (w, block))
        negative = frozenset(-x for x in support)
        if support in seen:
            continue
        seen.add(support)
        seen.add(negative)
        if support == negative:
            zero_sizes.append(len(support))
        else:
            pair_sizes.append(len(support))
    require(len(zero_sizes) <= 1, ("multiple Reiner zero blocks", w, zero_sizes))
    zero = zero_sizes[0] if zero_sizes else 0
    require(zero % 2 == 0, (w, zero))
    require(zero + 2 * sum(pair_sizes) == 2 * n, (w, zero, pair_sizes))
    require(zero // 2 + sum(pair_sizes) == n, (w, zero, pair_sizes))
    return zero, tuple(sorted(pair_sizes))


def type_dict(key: tuple[int, tuple[int, ...]]) -> dict:
    zero, pairs = key
    return {
        "zero_block_size": zero,
        "zero_block_half_size": zero // 2,
        "nonzero_block_pair_sizes": list(pairs),
        "reiner_integer_partition_type": list(pairs),
    }


def expected_family_type(n: int) -> tuple[int, tuple[int, ...]]:
    require(type(n) is int and n >= 1, n)
    return 2, (1,) * (n - 1)


def athanasiadis_type_count(n: int, pairs: tuple[int, ...]) -> int:
    """The published type-B NC block-type count, as a factorial quotient."""
    require(type(n) is int and n >= 1, n)
    require(type(pairs) is tuple and all(type(x) is int and x >= 1 for x in pairs), pairs)
    require(sum(pairs) <= n, (n, pairs))
    multiplicities = Counter(pairs)
    m_lambda = math.prod(math.factorial(value) for value in multiplicities.values())
    length = len(pairs)
    numerator = math.factorial(n)
    denominator = m_lambda * math.factorial(n - length)
    require(numerator % denominator == 0, (n, pairs, numerator, denominator))
    return numerator // denominator


def transported_area(w: tuple[int, ...]) -> int:
    """Stump's original path area after rev: l_S(rev(w))."""
    kd.validate_signed_permutation(w)
    return kd.coxeter_length(kd.reverse_negatives(w))


def family_member_record(n: int, j: int) -> dict:
    validate_order_index(n, j)
    w = family_element(n, j)
    c = kd.coxeter_element(n)
    dual = kd.kreweras(w)
    require(kd.inverse(w) == w, (n, j, w))
    require(dual == kd.compose(c, w), (n, j, dual))
    require(dual == expected_dual(n, j), (n, j, dual, expected_dual(n, j)))
    orbit = orbit_from(dual, 1)
    require(orbit == expected_dual_orbit(n, j), (n, j, orbit))
    require(len(orbit) == n and orbit[-1] == (-n if j < n else n), (n, j, orbit))
    # The signed cycle starting at 1 returns to +1 after n steps.  Its negative
    # is the other cycle, so K has exactly one positive paired n-cycle.
    require(kd.apply_signed(dual, orbit[-1]) == 1, (n, j, orbit))
    require(kd.reflection_length(w) == 1, (n, j))
    require(kd.reflection_length(dual) == n - 1, (n, j))
    require(kd.is_noncrossing(w), (n, j, w))
    area = transported_area(w)
    require(area == 2 * j - 1, (n, j, area))
    key = block_type(w)
    require(key == expected_family_type(n), (n, j, key))
    require(athanasiadis_type_count(n, key[1]) == n, (n, j, key))
    return {
        "order": n,
        "j": j,
        "w": list(w),
        "kreweras_w": list(dual),
        "dual_positive_orbit_from_1": list(orbit),
        "reflection_length": 1,
        "dual_reflection_length": n - 1,
        "transported_area": area,
        "block_type": type_dict(key),
    }


def family_certificate(n: int) -> dict:
    require(type(n) is int and n >= 1, n)
    rows = [family_member_record(n, j) for j in range(1, n + 1)]
    areas = [row["transported_area"] for row in rows]
    require(areas == list(range(1, 2 * n, 2)), (n, areas))
    return {
        "order": n,
        "family_size": n,
        "members_checked": n,
        "block_type": type_dict(expected_family_type(n)),
        "areas": areas,
        "distinct_area_count": len(set(areas)),
        "area_span": (max(areas) - min(areas)) if n >= 2 else 0,
        "area_not_determined_by_block_type": n >= 2,
        "first_member": rows[0],
        "last_member": rows[-1],
    }


def verify_order(n: int) -> dict:
    require(type(n) is int and 1 <= n <= EXHAUSTIVE_MAX_ORDER, n)
    elements = kd.nc_elements(n)
    require(len(elements) == math.comb(2 * n, n), (n, len(elements)))
    fibers: dict[tuple[int, tuple[int, ...]], list[tuple[int, ...]]] = defaultdict(list)
    for w in elements:
        key = block_type(w)
        fibers[key].append(w)
        require(transported_area(w) >= 0, (n, w))
    for key, fiber in fibers.items():
        require(len(fiber) == athanasiadis_type_count(n, key[1]), (n, key, len(fiber)))
    key = expected_family_type(n)
    distinguished = fibers[key]
    require(set(distinguished) == {family_element(n, j) for j in range(1, n + 1)}, n)
    require(len(distinguished) == n, (n, len(distinguished)))
    areas = sorted(transported_area(w) for w in distinguished)
    require(areas == list(range(1, 2 * n, 2)), (n, areas))

    fiber_rows = []
    collision_types = 0
    for fiber_key, fiber in sorted(fibers.items()):
        histogram = Counter(transported_area(w) for w in fiber)
        collision_types += int(len(histogram) > 1)
        fiber_rows.append({
            "block_type": type_dict(fiber_key),
            "fiber_size": len(fiber),
            "published_type_count": athanasiadis_type_count(n, fiber_key[1]),
            "area_histogram": [[area, histogram[area]] for area in sorted(histogram)],
            "distinct_area_count": len(histogram),
        })
    return {
        "order": n,
        "signed_permutations_scanned": 2 ** n * math.factorial(n),
        "nc_count": len(elements),
        "block_type_count": len(fibers),
        "collision_block_type_count": collision_types,
        "published_type_count_formula_matches_every_fiber": True,
        "area_determined_on_every_block_type": collision_types == 0,
        "distinguished_fiber": {
            "block_type": type_dict(key),
            "fiber_size": n,
            "areas": areas,
            "members_in_increasing_area": [family_member_record(n, j) for j in range(1, n + 1)],
        },
        "block_type_fibers": fiber_rows,
    }


def build_analysis() -> dict:
    # Fixed definitions and the arbitrary-order family precede all finite audits.
    formulas = [family_certificate(n) for n in range(1, FORMULA_MAX_ORDER + 1)]
    orders = [verify_order(n) for n in range(1, EXHAUSTIVE_MAX_ORDER + 1)]
    order_two = []
    for w in kd.nc_elements(2):
        key = block_type(w)
        order_two.append({
            "w": list(w),
            "transported_area": transported_area(w),
            "block_type": type_dict(key),
        })
    audit = {
        "question": "Does Reiner block type determine the Stump-transported area?",
        "answer": "No for every n>=2; the distinguished type realizes n distinct odd areas.",
        "area_partner_exclusion_claimed": False,
        "partner_candidate_constructed": False,
        "saved_target_coefficients_used": False,
        "saved_target_compared": False,
        "reason_no_partner_exclusion": (
            "Different areas may share the second exponent in a q,t-symmetric sum. "
            "A block-type collision proves only non-recoverability of area, not a "
            "marginal or joint-distribution contradiction for every type function."
        ),
    }
    require(all(row["area_not_determined_by_block_type"] for row in formulas[1:]), formulas)
    require(orders[0]["area_determined_on_every_block_type"], orders[0])
    require(all(not row["area_determined_on_every_block_type"] for row in orders[1:]), orders)
    return {
        "metadata": {
            "round": 173,
            "section": 179,
            "title": "Reiner block type and transported-area non-recoverability",
            "target_file_read": False,
            "saved_target_compared": False,
            "solver_used": False,
            "natural_area_partner_constructed": False,
            "individual_second_exponent_identified": False,
            "original_problem_solved": False,
            "literature_boundary": (
                "Reiner's type-B partition/zero-block definitions, the standard "
                "cycle-block poset isomorphism, and Athanasiadis's block-type count "
                "are explicit literature reproduction.  The closed family, its "
                "transported-area formula, and the non-recoverability consequence "
                "are project-internal analyses; public non-detection is not an "
                "external priority claim."
            ),
            "sources": [
                {
                    "author": "Victor Reiner",
                    "title": "Non-crossing partitions for classical reflection groups",
                    "publication": "Discrete Mathematics 177 (1997), 195-222",
                    "doi": "10.1016/S0012-365X(96)00365-2",
                    "author_copy": "https://www-users.cse.umn.edu/~reiner/Papers/noncross.ps",
                    "used_for": "Type-B partitions, zero block, nonzero block pairs, noncrossing order",
                },
                {
                    "author": "Christos A. Athanasiadis",
                    "title": "On noncrossing and nonnesting partitions for classical reflection groups",
                    "publication": "Electronic Journal of Combinatorics 5 (1998), R42",
                    "public_copy": "https://webdoc.sub.gwdg.de/edoc/e/EMIS/journals/EJC/Volume_5/PDF/v5i1r42.pdf",
                    "used_for": "Block-type enumeration cross-check only",
                },
                {
                    "authors": ["Yen-Jen Cheng", "Sen-Peng Eu", "Tung-Shan Fu", "Jyun-Cheng Yao"],
                    "title": "On q-Counting of Noncrossing Chains and Parking Functions",
                    "public_copy": "https://arxiv.org/abs/2312.07351",
                    "used_for": "Explicit cycle-structure map from NC(B_n,c) to Reiner's type-B model",
                },
                {
                    "author": "Jang Soo Kim",
                    "title": "New interpretations for noncrossing partitions of classical types",
                    "public_copy": "https://arxiv.org/abs/0910.2036",
                    "used_for": "Explicit integer-partition type convention and restatement of the type count",
                },
            ],
        },
        "definitions": {
            "coxeter_element": "c=(2,3,...,n,-1), the balanced n-cycle",
            "kreweras": "K(w)=c w^(-1)",
            "nc": "l_T(w)+l_T(K(w))=n",
            "transported_area": "l_S(rev(w)); rev reverses only the negative one-line subsequence",
            "family": "w_(n,j)=(1,...,j-1,-j,j+1,...,n), 1<=j<=n",
            "family_zero_block": "{j,-j}",
            "family_nonzero_blocks": "{{i},{-i}} for i != j",
            "family_reiner_type": "lambda=(1^(n-1)); zero half-size n-|lambda|=1",
            "family_areas": "2j-1, hence 1,3,...,2n-1",
            "block_type_count_formula": "n!/(m_lambda (n-length(lambda))!)",
        },
        "closed_form_family": formulas,
        "exhaustive_orders": orders,
        "order_two_explicit_records": order_two,
        "isolated_audit": audit,
        "summary": {
            "exhaustive_order_range": [1, EXHAUSTIVE_MAX_ORDER],
            "formula_order_range": [1, FORMULA_MAX_ORDER],
            "signed_permutations_scanned": sum(row["signed_permutations_scanned"] for row in orders),
            "nc_elements_checked": sum(row["nc_count"] for row in orders),
            "block_type_fibers_checked": sum(row["block_type_count"] for row in orders),
            "collision_block_types_found": sum(row["collision_block_type_count"] for row in orders),
            "closed_form_family_members_checked": sum(row["members_checked"] for row in formulas),
            "distinguished_fiber_size": "n",
            "distinguished_fiber_areas": "1,3,...,2n-1",
            "area_nonrecoverability_orders_proved": "every n>=2",
            "area_partner_exclusion_proved": False,
            "saved_target_coefficients_used": False,
            "natural_area_partner_constructed": False,
            "actual_individual_second_exponent_identified": False,
            "arbitrary_order_saved_target_proved": False,
            "complete_target_decomposition_constructed": False,
            "original_problem_solved": False,
        },
        "evidence_boundary": {
            "arbitrary_order_results": [
                "w_(n,j) is NC because its two reflection lengths are 1 and n-1",
                "K(w_(n,j)) has the explicit positive orbit (1,...,j,-(j+1),...,-n)",
                "all n family members have the same Reiner block type",
                "the transported area of w_(n,j) is 2j-1",
                "the distinguished type fiber is exactly this n-element family",
                "area is not a function of Reiner block type for any n>=2",
            ],
            "finite_computation": (
                "Orders 1 through 6 exhaust all 50362 signed permutations and 1274 NC "
                "elements.  Every finite block-type fiber agrees with the published "
                "count formula.  Formula replay through order 50 checks 1275 family "
                "members; neither computation replaces the arbitrary-order proofs."
            ),
            "not_a_partner_obstruction": (
                "The collision does not force unequal area and statistic marginals and "
                "does not exclude statistics depending only on block sizes, block counts, "
                "or block energies.  Such an exclusion needs a separate theorem."
            ),
            "saved_target_audit": "Not run: no partner statistic or target-matching construction is proposed.",
            "does_not_exclude": [
                "area partners that depend only on Reiner block type",
                "statistics using labeled blocks, cyclic order, or more than block type",
                "the existence of a natural area partner",
            ],
            "stop_rule": (
                "Do not scan block weights, block energies, endpoint repairs, or other "
                "type-only formulas to manufacture a candidate from this collision."
            ),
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
        "status": "ok", "round": 173, "bytes": len(raw),
        "sha256": hashlib.sha256(raw).hexdigest(), "summary": result["summary"],
    }, ensure_ascii=False, sort_keys=True, indent=2))


if __name__ == "__main__":
    main()
