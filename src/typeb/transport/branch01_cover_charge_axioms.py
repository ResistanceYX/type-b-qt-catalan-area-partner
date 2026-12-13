#!/usr/bin/env python3
"""Branch 01, Round 011: axioms for cover--charge selection systems.

Injective member encoding and complete block covers give a coefficientwise
upper envelope.  A rank-charge inequality strengthens it to a rank-only
envelope.  Equality requires saturation of the relaxed selections, and a sharp
cross-order maximum requires termwise attainment.  Explicit finite systems
show which stronger statement fails when each hypothesis is omitted.

The contact path law is an arbitrary-m,r instance after its proved merging.
Finite systems and coefficient scans are audits, not universal proofs.  No
saved target or solver is used, and old formal witnesses are never modified.
"""
from __future__ import annotations

import argparse
from dataclasses import dataclass
import itertools
import json
import math
from pathlib import Path
import sys

from . import branch01_contact_path_cover_rank_law as path

ROOT = Path(__file__).resolve().parents[3]
DEFAULT_WITNESS = ROOT / "见证" / "运输" / "branch01-cover-charge-axioms.json"
VerificationError = path.VerificationError
require = path.require
canonical_bytes = path.canonical_bytes

BRANCH = "01"
ROUND = 11
DATE = "2026-12-11"
PUBLIC_BASE_COMMIT = path.PUBLIC_BASE_COMMIT
PREVIOUS_ROUND_COMMIT = "659ccfdf3a58be315b18878fef3c642a2955d242"
FINITE_AUDIT_MAX_INTERNAL = 2
FINITE_AUDIT_MAX_WEIGHT = 3
CHARGE_AUDIT_MAX_INTERNAL = 6
CHARGE_AUDIT_MAX_RANK = 8
CHARGE_AUDIT_MAX_WEIGHT = 6
CONTACT_AUDIT_MAX_M = 12
CONTACT_REPLAY_SPECS = (
    (1, 1, 0, True),
    (2, 3, 1, True),
    (3, 1, 3, True),
    (3, 0, 3, True),
    (4, 5, 2, False),
)

Polynomial = tuple[int, ...]


def normalize_polynomial(coefficients) -> Polynomial:
    values = list(coefficients)
    require(all(type(value) is int and value >= 0 for value in values), coefficients)
    while values and values[-1] == 0:
        values.pop()
    return tuple(values)


def coefficient(polynomial: Polynomial, degree: int) -> int:
    require(type(degree) is int and degree >= 0, degree)
    return polynomial[degree] if degree < len(polynomial) else 0


def polynomial_product(left: Polynomial, right: Polynomial) -> Polynomial:
    normalize_polynomial(left)
    normalize_polynomial(right)
    if not left or not right:
        return ()
    output = [0] * (len(left) + len(right) - 1)
    for i, a in enumerate(left):
        for j, b in enumerate(right):
            output[i + j] += a * b
    return normalize_polynomial(output)


def polynomial_leq(left: Polynomial, right: Polynomial) -> bool:
    return all(coefficient(left, degree) <= coefficient(right, degree)
               for degree in range(max(len(left), len(right))))


def one_x_power(exponent: int) -> Polynomial:
    require(type(exponent) is int and exponent >= 0, exponent)
    return tuple(math.comb(exponent, degree) for degree in range(exponent + 1))


def block_product(block_polynomials) -> Polynomial:
    blocks = tuple(normalize_polynomial(block) for block in block_polynomials)
    result = (1,)
    for block in blocks:
        result = polynomial_product(result, block)
    return result


def uncharged_envelope(internal_count: int, block_polynomials) -> Polynomial:
    """(1+x)^c prod_i P_i, before using the rank-charge inequality."""
    require(type(internal_count) is int and internal_count >= 0, internal_count)
    return polynomial_product(one_x_power(internal_count), block_product(block_polynomials))


def rank_envelope(rank: int, charge_defect: int, block_polynomials) -> Polynomial:
    """The displayed rank polynomial; validity of c+q<=r is checked separately."""
    require(type(rank) is int and rank >= 0 and
            type(charge_defect) is int and 0 <= charge_defect <= rank,
            (rank, charge_defect))
    return polynomial_product(one_x_power(rank - charge_defect),
                              block_product(block_polynomials))


def charged_envelope(internal_count: int, rank: int, charge_defect: int,
                     block_polynomials) -> Polynomial:
    require(type(internal_count) is int and internal_count >= 0 and
            type(rank) is int and rank >= 0 and
            type(charge_defect) is int and charge_defect >= 0 and
            internal_count + charge_defect <= rank,
            (internal_count, rank, charge_defect, "charge capacity"))
    return rank_envelope(rank, charge_defect, block_polynomials)


def cover_polynomial(covers) -> Polynomial:
    counts = {}
    seen = set()
    for cover in covers:
        cover = frozenset(cover)
        require(cover not in seen, "duplicate cover")
        seen.add(cover)
        counts[len(cover)] = counts.get(len(cover), 0) + 1
    return normalize_polynomial(counts.get(size, 0)
                                for size in range(max(counts, default=-1) + 1))


@dataclass(frozen=True)
class FiniteSelectionSystem:
    """A finite labeled fiber with an encoding into candidate selections."""
    name: str
    weight: int
    rank: int
    charge_defect: int
    internal_candidates: tuple[str, ...]
    external_blocks: tuple[tuple[str, ...], ...]
    covers: tuple[tuple[frozenset[str], ...], ...]
    members: tuple[tuple[str, frozenset[str]], ...]


def validate_system(system: FiniteSelectionSystem) -> None:
    require(type(system) is FiniteSelectionSystem, system)
    require(type(system.weight) is int and system.weight >= 0 and
            type(system.rank) is int and system.rank >= 0 and
            type(system.charge_defect) is int and system.charge_defect >= 0,
            system)
    candidates = list(system.internal_candidates)
    for block in system.external_blocks:
        candidates.extend(block)
    require(all(type(candidate) is str and candidate for candidate in candidates), system)
    require(len(candidates) == len(set(candidates)), (system.name, "candidate collision"))
    require(len(system.external_blocks) == len(system.covers), system.name)
    universe = set(candidates)
    for block, covers in zip(system.external_blocks, system.covers):
        require(len(covers) == len(set(covers)), (system.name, "duplicate cover"))
        for cover in covers:
            require(type(cover) is frozenset and cover <= set(block),
                    (system.name, block, cover))
    labels = [label for label, selected in system.members]
    require(len(labels) == len(set(labels)), (system.name, "duplicate member label"))
    for label, selected in system.members:
        require(type(label) is str and label and type(selected) is frozenset and
                selected <= universe, (system.name, label, selected))


def internal_count(system: FiniteSelectionSystem) -> int:
    return len(system.internal_candidates)


def block_polynomials(system: FiniteSelectionSystem) -> tuple[Polynomial, ...]:
    validate_system(system)
    return tuple(cover_polynomial(covers) for covers in system.covers)


def encoding_valid(system: FiniteSelectionSystem) -> bool:
    validate_system(system)
    selections = [selected for label, selected in system.members]
    return (all(len(selected) == system.weight for selected in selections) and
            len(selections) == len(set(selections)))


def cover_valid(system: FiniteSelectionSystem) -> bool:
    validate_system(system)
    for label, selected in system.members:
        for block, covers in zip(system.external_blocks, system.covers):
            if frozenset(selected.intersection(block)) not in covers:
                return False
    return True


def charge_valid(system: FiniteSelectionSystem) -> bool:
    return internal_count(system) + system.charge_defect <= system.rank


def relaxed_selections(system: FiniteSelectionSystem) -> frozenset[frozenset[str]]:
    """All selections allowed by the block covers and free internal relaxation."""
    validate_system(system)
    output = set()
    for cover_tuple in itertools.product(*system.covers):
        external = frozenset().union(*cover_tuple) if cover_tuple else frozenset()
        remaining = system.weight - len(external)
        if 0 <= remaining <= internal_count(system):
            for chosen in itertools.combinations(system.internal_candidates, remaining):
                output.add(frozenset(external.union(chosen)))
    return frozenset(output)


def saturation_valid(system: FiniteSelectionSystem) -> bool:
    actual = frozenset(selected for label, selected in system.members)
    return (encoding_valid(system) and cover_valid(system) and
            actual == relaxed_selections(system))


def selection_key(selected: frozenset[str]) -> tuple[str, ...]:
    return tuple(sorted(selected))


def make_relaxed_system(name: str, weight: int, rank: int, charge_defect: int,
                        internal_candidates: tuple[str, ...],
                        external_blocks: tuple[tuple[str, ...], ...],
                        covers: tuple[tuple[frozenset[str], ...], ...],
                        pattern: str = "all") -> FiniteSelectionSystem:
    require(pattern in ("all", "even", "odd"), pattern)
    base = FiniteSelectionSystem(name, weight, rank, charge_defect,
                                 internal_candidates, external_blocks, covers, ())
    relaxed = sorted(relaxed_selections(base), key=selection_key)
    indices = range(len(relaxed)) if pattern == "all" else (
        range(0, len(relaxed), 2) if pattern == "even" else range(1, len(relaxed), 2))
    members = tuple((f"w{index:03d}", relaxed[index]) for index in indices)
    return FiniteSelectionSystem(name, weight, rank, charge_defect,
                                 internal_candidates, external_blocks, covers, members)


def analyze_system(system: FiniteSelectionSystem, include_members: bool = False) -> dict:
    validate_system(system)
    blocks = block_polynomials(system)
    uncharged = uncharged_envelope(internal_count(system), blocks)
    uncharged_size = coefficient(uncharged, system.weight)
    rank_size = (coefficient(rank_envelope(system.rank, system.charge_defect, blocks),
                             system.weight)
                 if system.charge_defect <= system.rank else None)
    encoding = encoding_valid(system)
    covering = cover_valid(system)
    charging = charge_valid(system)
    saturated = saturation_valid(system)
    actual = len(system.members)
    relaxed = relaxed_selections(system)
    require(len(relaxed) == uncharged_size,
            (system.name, "relaxed product count", len(relaxed), uncharged_size))
    if encoding and covering:
        require(actual <= uncharged_size, (system.name, "uncharged bound"))
        if charging:
            require(rank_size is not None and actual <= rank_size,
                    (system.name, "charged bound"))
    if saturated:
        require(actual == uncharged_size, (system.name, "saturated equality"))
        if internal_count(system) + system.charge_defect == system.rank:
            require(actual == rank_size, (system.name, "saturated charged equality"))
    if system.rank == 0 and charging:
        require(internal_count(system) == 0 and system.charge_defect == 0,
                (system.name, "rank-zero forced external form"))
    result = {
        "name": system.name, "weight": system.weight, "rank": system.rank,
        "charge_defect": system.charge_defect,
        "internal_count": internal_count(system),
        "block_polynomials": [list(block) for block in blocks],
        "actual_fiber_size": actual,
        "relaxed_selection_count": len(relaxed),
        "uncharged_envelope": list(uncharged),
        "uncharged_bound": uncharged_size,
        "rank_envelope_bound": rank_size,
        "encoding_valid": encoding, "cover_valid": covering,
        "charge_valid": charging, "saturated": saturated,
        "charge_saturated": internal_count(system) + system.charge_defect == system.rank,
    }
    if include_members:
        result["members"] = [{"label": label, "selected": sorted(selected)}
                             for label, selected in system.members]
        result["relaxed_selections"] = [list(selection_key(selected))
                                        for selected in sorted(relaxed, key=selection_key)]
    return result


def example_systems() -> dict:
    """Positive examples and minimal failures of the stronger implications."""
    injection = FiniteSelectionSystem(
        "without_injective_encoding", 1, 1, 0, ("i0",), (), (),
        (("w0", frozenset(("i0",))), ("w1", frozenset(("i0",)))))
    missing_cover = FiniteSelectionSystem(
        "without_complete_block_cover", 1, 0, 0, (), (("e0",),), ((),),
        (("w0", frozenset(("e0",))),))
    missing_charge = FiniteSelectionSystem(
        "without_charge_capacity", 1, 0, 0, ("i0",), (), (),
        (("w0", frozenset(("i0",))),))
    strict = FiniteSelectionSystem(
        "upper_bound_without_saturation", 1, 2, 0, ("i0", "i1"), (), (),
        (("w0", frozenset(("i0",))),))
    binary = make_relaxed_system(
        "saturated_internal_binary", 1, 2, 0, ("i0", "i1"), (), ())
    block = make_relaxed_system(
        "saturated_block_and_charge", 2, 3, 1, ("i0", "i1"),
        (("e0", "e1"),),
        ((frozenset(("e0",)), frozenset(("e1",))),))
    terminal = make_relaxed_system(
        "rank_zero_terminal_block", 1, 0, 0, (), (("e0",),),
        ((frozenset(("e0",)),),))
    empty_weight = make_relaxed_system("empty_weight_empty_product", 0, 0, 0, (), (), ())
    systems = (injection, missing_cover, missing_charge, strict,
               binary, block, terminal, empty_weight)
    rows = {system.name: analyze_system(system, True) for system in systems}

    row = rows[injection.name]
    require(not row["encoding_valid"] and row["cover_valid"] and row["charge_valid"] and
            row["actual_fiber_size"] == 2 and row["uncharged_bound"] == 1, row)
    row = rows[missing_cover.name]
    require(row["encoding_valid"] and not row["cover_valid"] and row["charge_valid"] and
            row["actual_fiber_size"] == 1 and row["uncharged_bound"] == 0, row)
    row = rows[missing_charge.name]
    require(row["encoding_valid"] and row["cover_valid"] and not row["charge_valid"] and
            row["actual_fiber_size"] == 1 and row["uncharged_bound"] == 1 and
            row["rank_envelope_bound"] == 0, row)
    row = rows[strict.name]
    require(row["encoding_valid"] and row["cover_valid"] and row["charge_valid"] and
            not row["saturated"] and row["actual_fiber_size"] == 1 and
            row["uncharged_bound"] == 2, row)
    for system, expected in ((binary, 2), (block, 4), (terminal, 1), (empty_weight, 1)):
        row = rows[system.name]
        require(row["saturated"] and row["actual_fiber_size"] == expected and
                row["uncharged_bound"] == expected and
                row["rank_envelope_bound"] == expected, row)
    require(rows[block.name]["charge_saturated"] and
            rows[terminal.name]["internal_count"] == 0, rows)
    return {
        "systems": rows,
        "failure_separation": {
            "injective_encoding_removed": "2 actual labeled members > 1 relaxed selection",
            "complete_cover_removed": "1 actual member > 0 modeled cover selections",
            "charge_capacity_removed": "1 actual member > 0 rank-capacity weight-one selections",
            "saturation_removed": "upper bound 2 remains valid but actual size is 1",
            "termwise_attainment_removed": "the strict example has envelope maximum 2 but cross-system actual maximum 1",
        },
        "counterexamples_show_the_displayed_implications_cannot_be_strengthened": True,
        "they_do_not_claim_every_system_lacking_a_hypothesis_violates_the_conclusion": True,
    }


def finite_cover_specs() -> tuple[tuple[str, tuple[tuple[str, ...], ...],
                                        tuple[tuple[frozenset[str], ...], ...]], ...]:
    return (
        ("no_external_block", (), ()),
        ("empty_cover_family", (("e0",),), ((),)),
        ("optional_singleton", (("e0",),),
         ((frozenset(), frozenset(("e0",))),)),
        ("two_loops_and_doubleton", (("e0", "e1"),),
         ((frozenset(("e0",)), frozenset(("e1",)), frozenset(("e0", "e1"))),)),
    )


def systematic_finite_audit() -> dict:
    system_count = member_total = relaxed_total = 0
    saturated_count = strict_count = rank_zero_count = 0
    uncharged_checks = charged_checks = equality_checks = 0
    for count in range(FINITE_AUDIT_MAX_INTERNAL + 1):
        internal = tuple(f"i{index}" for index in range(count))
        for spec_name, blocks, covers in finite_cover_specs():
            for weight in range(FINITE_AUDIT_MAX_WEIGHT + 1):
                for defect in range(2):
                    for extra in range(2):
                        rank = count + defect + extra
                        for pattern in ("all", "even", "odd"):
                            name = f"audit_c{count}_{spec_name}_m{weight}_q{defect}_e{extra}_{pattern}"
                            system = make_relaxed_system(name, weight, rank, defect,
                                                         internal, blocks, covers, pattern)
                            row = analyze_system(system)
                            require(row["encoding_valid"] and row["cover_valid"] and
                                    row["charge_valid"], row)
                            system_count += 1
                            member_total += row["actual_fiber_size"]
                            relaxed_total += row["relaxed_selection_count"]
                            uncharged_checks += 1
                            charged_checks += 1
                            if row["saturated"]:
                                saturated_count += 1
                                equality_checks += 1
                            if row["actual_fiber_size"] < row["uncharged_bound"]:
                                strict_count += 1
                            if rank == 0:
                                rank_zero_count += 1
                                require(row["internal_count"] == row["charge_defect"] == 0, row)
    require(system_count == 576 and rank_zero_count == 48,
            (system_count, rank_zero_count))
    return {
        "maximum_internal_count": FINITE_AUDIT_MAX_INTERNAL,
        "maximum_weight": FINITE_AUDIT_MAX_WEIGHT,
        "cover_families": [spec[0] for spec in finite_cover_specs()],
        "realization_patterns": ["all", "even", "odd"],
        "systems_checked": system_count,
        "actual_members_checked": member_total,
        "relaxed_selections_checked": relaxed_total,
        "uncharged_bound_checks": uncharged_checks,
        "charged_bound_checks": charged_checks,
        "saturated_systems": saturated_count,
        "saturated_equality_checks": equality_checks,
        "strict_upper_bound_examples": strict_count,
        "rank_zero_systems": rank_zero_count,
        "rank_zero_forced_internal_and_defect_free_checks": rank_zero_count,
        "violations": 0,
        "finite_audit_not_the_arbitrary_system_proof": True,
    }


def charge_envelope_audit() -> dict:
    comparison_checks = coefficient_checks = rank_zero_checks = 0
    blocks_options = ((), (path.g_polynomial(1),),
                      (path.g_polynomial(2), path.h_polynomial(1)))
    for count in range(CHARGE_AUDIT_MAX_INTERNAL + 1):
        for rank in range(CHARGE_AUDIT_MAX_RANK + 1):
            for defect in range(rank + 1):
                if count + defect > rank:
                    continue
                for blocks in blocks_options:
                    uncharged = uncharged_envelope(count, blocks)
                    charged = charged_envelope(count, rank, defect, blocks)
                    require(polynomial_leq(uncharged, charged),
                            (count, rank, defect, blocks, "envelope monotonicity"))
                    comparison_checks += 1
                    for weight in range(CHARGE_AUDIT_MAX_WEIGHT + 1):
                        require(coefficient(uncharged, weight) <= coefficient(charged, weight),
                                (count, rank, defect, weight))
                        coefficient_checks += 1
                    if rank == 0:
                        require(count == defect == 0, (count, rank, defect))
                        require(uncharged == charged == block_product(blocks),
                                (count, rank, defect, "rank-zero envelope"))
                        rank_zero_checks += 1
    return {
        "maximum_internal_count": CHARGE_AUDIT_MAX_INTERNAL,
        "maximum_rank": CHARGE_AUDIT_MAX_RANK,
        "maximum_weight": CHARGE_AUDIT_MAX_WEIGHT,
        "block_family_count": len(blocks_options),
        "envelope_comparisons": comparison_checks,
        "coefficient_comparisons": coefficient_checks,
        "rank_zero_forced_form_checks": rank_zero_checks,
        "violations": 0,
        "general_proof_is_binomial_monotonicity_in_c_not_this_scan": True,
    }


def contact_type(core_count: int, rank: int, d: int) -> dict:
    """The post-merging contact type as cover--charge data, for arbitrary m,r."""
    m = core_count
    path.contact.validate_core_count(m)
    require(type(rank) is int and rank >= 0 and type(d) is int, (m, rank, d))
    if rank == 0:
        require(1 <= d <= 2 * m, (m, rank, d))
        count, defect = 0, 0
        blocks = (path.h_polynomial(d),)
        kind = "zero_rank_terminal_H"
        attainment = "Round 009 zero-rank terminal path, for every positive coefficient"
    elif d == 0:
        require(d <= 2 * m, (m, rank, d))
        count, defect, blocks = rank, 0, ()
        kind = "positive_rank_periodic_free_internal"
        attainment = "Round 009 period-three chain whenever C(r,m)>0"
    else:
        require(1 <= d <= 2 * m, (m, rank, d))
        count, defect = rank - 1, 1
        blocks = (path.g_polynomial(d),)
        kind = "positive_rank_single_G_block"
        attainment = "Round 009 path and period-three construction, for every positive coefficient"
    envelope = charged_envelope(count, rank, defect, blocks)
    value = coefficient(envelope, m)
    require(value == path.path_cover_value(m, rank, d),
            (m, rank, d, value, path.path_cover_value(m, rank, d)))
    return {
        "core_count": m, "rank": rank, "path_d": d, "type": kind,
        "internal_count": count, "charge_defect": defect,
        "block_polynomials": [list(block) for block in blocks],
        "charged_envelope": list(envelope), "coefficient_at_m": value,
        "positive_coefficient_requires_attainment": value > 0,
        "attainment_theorem": attainment,
        "matches_round009_path_value": True,
    }


def exact_maximum_from_attained_types(weight: int, types) -> int:
    """The maximum coefficient after the upper-bound/attainment hypotheses."""
    require(type(weight) is int and weight >= 0, weight)
    envelopes = tuple(types)
    require(envelopes, "at least one type")
    return max(coefficient(normalize_polynomial(envelope), weight)
               for envelope in envelopes)


def contact_type_audit() -> dict:
    type_count = positive_count = zero_count = maximum_checks = 0
    rank_zero_count = 0
    for m in range(1, CONTACT_AUDIT_MAX_M + 1):
        for rank in range(3 * m + 2):
            start = 1 if rank == 0 else 0
            rows = [contact_type(m, rank, d) for d in range(start, 2 * m + 1)]
            type_count += len(rows)
            positive_count += sum(row["coefficient_at_m"] > 0 for row in rows)
            zero_count += sum(row["coefficient_at_m"] == 0 for row in rows)
            maximum = exact_maximum_from_attained_types(
                m, (row["charged_envelope"] for row in rows))
            require(maximum == path.exact_rank_maximum(m, rank),
                    (m, rank, maximum, path.exact_rank_maximum(m, rank)))
            maximum_checks += 1
            if rank == 0:
                rank_zero_count += 1
                require(all(row["internal_count"] == row["charge_defect"] == 0
                            for row in rows), rows)
    return {
        "maximum_core_count": CONTACT_AUDIT_MAX_M,
        "maximum_rank_exclusive_by_m": "3m+2",
        "types_checked": type_count,
        "positive_coefficient_types": positive_count,
        "zero_coefficient_types_requiring_no_realization": zero_count,
        "cross_order_maximum_checks": maximum_checks,
        "rank_zero_families_checked": rank_zero_count,
        "violations": 0,
        "arbitrary_m_r_proof_is_the_axiom_instantiation_plus_round009_attainment": True,
        "finite_scan_does_not_prove_a_second_independent_model": True,
    }


def contact_actual_replays() -> list[dict]:
    rows = []
    for m, rank, d, enumerate_fiber in CONTACT_REPLAY_SPECS:
        row = contact_type(m, rank, d)
        require(row["coefficient_at_m"] > 0, (m, rank, d, row))
        replay = path.path_formula_replay(m, rank, d, enumerate_fiber)
        require(replay["path_cover_value"] == row["coefficient_at_m"] and
                replay["complete_fiber_enumerated"] == enumerate_fiber,
                (m, rank, d, replay))
        rows.append({
            "core_count": m, "rank": rank, "path_d": d,
            "abstract_type": row["type"],
            "actual_path_cover_value": replay["path_cover_value"],
            "construction": replay["construction"],
            "complete_fiber_enumerated": enumerate_fiber,
            "candidate_start_count": replay["candidate_start_count"],
            "representative_check_level": replay["representative_check_level"],
            "representative_word_sha256": replay["representative_word_sha256"],
            "representative_signature_sha256": replay["representative_signature_sha256"],
        })
    return rows


def arbitrary_order_theorems() -> list[dict]:
    return [
        {"id": "B01-T054", "name": "injective selection encoding and block-cover envelope",
         "statement": "Let a finite fiber have distinct members encoded by m-subsets of a candidate set, injectively. Split candidates into c internal candidates and disjoint external blocks. If every member's projection to block i belongs to an enumerated cover family with size-generating polynomial P_i, then the fiber size is at most [x^m](1+x)^c prod_i P_i. The proof counts external cover tuples by the product polynomial and internal choices by binomial coefficients; injectivity prevents distinct members from collapsing in this count."},
        {"id": "B01-T055", "name": "rank-charge capacity and the forced rank-zero form",
         "statement": "If a nonnegative charge defect q satisfies c+q<=r, then coefficientwise (1+x)^c<=(1+x)^(r-q), so the block-cover bound strengthens to [x^m](1+x)^(r-q)prod_iP_i. At r=0 the hypothesis forces c=q=0 and the envelope is exactly prod_iP_i. Omitting injection, cover completeness, or c+q<=r invalidates the corresponding displayed implication, as shown by explicit finite labeled systems."},
        {"id": "B01-T056", "name": "saturation and termwise attainment separate bounds from exact laws",
         "statement": "A cover--charge system is saturated when its encoded members are exactly all selections in the relaxed cover/internal product. Saturation gives equality in the uncharged coefficient bound, and c+q=r upgrades it to equality in the charged envelope. For a finite set of envelope types, if every actual fiber is bounded by one type and every positive-coefficient type has a saturated realization, the cross-order maximum is exactly the maximum type coefficient; zero types need no realization. Without saturation an upper bound can be strict, and without termwise attainment a phantom envelope can overstate the global maximum."},
        {"id": "B01-T057", "name": "the contact path law is an arbitrary-m,r axiomatic instance",
         "statement": "After Round 009 merging, each positive-rank d>=1 contact type has c=r-1,q=1 and one G_d block; d=0 has c=r,q=0 and no external block; rank zero has c=q=0 and one H_d block. Thus the general envelopes are exactly the Round 009 formulas. Its explicit path, period-three, and terminal constructions supply saturation for every positive coefficient, so the axiomatic exact-maximum criterion recovers M_m^CH(r) for arbitrary m,r. Rank zero is the forced c=q=0 case rather than a logical exception. This instantiation is not a second independent model."},
    ]


def build_analysis() -> dict:
    examples = example_systems()
    finite = systematic_finite_audit()
    charge = charge_envelope_audit()
    contact = contact_type_audit()
    replays = contact_actual_replays()
    return {
        "metadata": {
            "branch": BRANCH, "round": ROUND, "date": DATE,
            "title": "axiomatic stratification of cover-charge selection systems",
            "public_base_commit": PUBLIC_BASE_COMMIT,
            "previous_round_commit": PREVIOUS_ROUND_COMMIT,
            "target_file_read": False, "saved_target_compared": False,
            "solver_used": False, "old_formal_witnesses_modified": False,
            "root_readme_modified": False, "main_registry_modified": False,
            "full_repository_tests_run": False, "cloud_operations_performed": False,
            "next_round_started": False,
            "injective_block_cover_bound_proved": True,
            "rank_charge_envelope_proved": True,
            "rank_zero_forced_external_form_proved": True,
            "saturation_and_termwise_attainment_criterion_proved": True,
            "hypothesis_failure_counterexamples_classified": True,
            "contact_path_arbitrary_instance_formalized": True,
            "second_independent_model_classified": False,
            "new_polynomial_merging_theorem_claimed": False,
            "general_dominance_threshold_theorem_claimed": False,
            "pointwise_optimal_periodic_threshold_classified": False,
            "unrestricted_gap_three_m_classified_for_m_at_least_three": False,
            "arbitrary_gap_closed_form_multiplicities_classified": False,
            "natural_area_partner_constructed": False, "original_problem_solved": False,
        },
        "arbitrary_order_theorems": arbitrary_order_theorems(),
        "definitions": {
            "member_encoding": "distinct labeled fiber members -> m-subsets of candidates; the map must be injective",
            "block_cover": "each member's projection to external block i belongs to the declared cover family P_i",
            "uncharged_envelope": "U(x)=(1+x)^c prod_i P_i(x)",
            "rank_charge": "c+q<=r with c,q,r nonnegative integers",
            "charged_envelope": "E(x)=(1+x)^(r-q) prod_i P_i(x)",
            "saturation": "the encoded member selections equal the entire relaxed product at weight m",
            "termwise_attainment": "every type with positive [x^m]E has a saturated realization; zero types are exempt",
            "rank_zero_corollary": "c+q<=0 implies c=q=0, hence E=prod_iP_i",
        },
        "positive_and_negative_examples": examples,
        "finite_system_audit": finite,
        "charge_envelope_audit": charge,
        "contact_axiomatic_instance_audit": contact,
        "contact_actual_construction_replays": replays,
        "evidence_summary": {
            "named_finite_systems": len(examples["systems"]),
            "hypothesis_failure_counterexamples": 3,
            "strict_nonsaturated_examples": 1,
            "systematic_finite_systems": finite["systems_checked"],
            "systematic_actual_members": finite["actual_members_checked"],
            "systematic_relaxed_selections": finite["relaxed_selections_checked"],
            "charged_envelope_comparisons": charge["envelope_comparisons"],
            "charged_coefficient_comparisons": charge["coefficient_comparisons"],
            "contact_types_checked": contact["types_checked"],
            "contact_cross_order_maximum_checks": contact["cross_order_maximum_checks"],
            "actual_contact_replays": len(replays),
            "complete_contact_fibers_enumerated": sum(row["complete_fiber_enumerated"]
                                                     for row in replays),
            "finite_audits_are_not_the_arbitrary_system_or_m_r_proof": True,
            "second_independent_model_not_claimed": True,
        },
        "scope_boundary": "The axioms separate upper envelopes from saturated exact laws for finite selection systems. They do not assert that every keyed combinatorial class admits such an encoding, do not prove a new polynomial merging or dominance theorem, and do not supply the planned second independent model. The contact example remains a contact-subfamily result after Round 009 merging; unrestricted gap-(3m) fibers, pointwise-optimal periodic thresholds, arbitrary-gap multiplicities, a natural area partner, and the original problem remain outside this round.",
    }


def write_new(result: dict, path=DEFAULT_WITNESS) -> None:
    path = Path(path)
    require(not path.exists(), (str(path), "refuse to overwrite"))
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_bytes(canonical_bytes(result))


def verify_witness(path=DEFAULT_WITNESS) -> None:
    path = Path(path)
    raw = path.read_bytes()
    result = json.loads(raw)
    require(raw == canonical_bytes(result), (str(path), "noncanonical bytes"))
    require(raw == canonical_bytes(build_analysis()), (str(path), "content mismatch"))


def main(argv=None) -> None:
    parser = argparse.ArgumentParser()
    parser.add_argument("--write", action="store_true")
    parser.add_argument("--verify", action="store_true")
    args = parser.parse_args(argv)
    if args.verify:
        verify_witness()
        print(f"verified {DEFAULT_WITNESS}", file=sys.stderr)
        return
    result = build_analysis()
    if args.write:
        write_new(result)
    sys.stdout.buffer.write(canonical_bytes(result))


if __name__ == "__main__":
    main()
