#!/usr/bin/env python3
"""Independent standard-library verification for Branch 01, Round 012.

This file self-containedly rebuilds cover-charge systems, relaxed and actual
selection transports, fan-in attainment, Pascal splitting, and block refinement.
Normal construction reads no repository file; --verify alone reads the witness.
"""
from __future__ import annotations

import argparse
from dataclasses import dataclass
import itertools
import json
import math
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[1]
DEFAULT_WITNESS = ROOT / "见证" / "运输" / "branch01-selection-transport-attainment.json"
PUBLIC_BASE_COMMIT = "eee958eed7ef3f7eaac50a209b41e2283861bed5"


class VerificationError(Exception):
    pass


def require(condition, message):
    if not condition:
        raise VerificationError(message)


def canonical_bytes(value):
    return (json.dumps(value, ensure_ascii=False, sort_keys=True,
                       separators=(",", ":")) + "\n").encode("utf-8")


def normalize_polynomial(coefficients):
    values = list(coefficients)
    require(all(type(value) is int and value >= 0 for value in values), coefficients)
    while values and values[-1] == 0:
        values.pop()
    return tuple(values)


def coefficient(polynomial, degree):
    require(type(degree) is int and degree >= 0, degree)
    return polynomial[degree] if degree < len(polynomial) else 0


def polynomial_product(left, right):
    left, right = normalize_polynomial(left), normalize_polynomial(right)
    if not left or not right:
        return ()
    result = [0] * (len(left) + len(right) - 1)
    for i, a in enumerate(left):
        for j, b in enumerate(right):
            result[i + j] += a * b
    return normalize_polynomial(result)


def polynomial_leq(left, right):
    return all(coefficient(left, degree) <= coefficient(right, degree)
               for degree in range(max(len(left), len(right))))


def one_x_power(exponent):
    require(type(exponent) is int and exponent >= 0, exponent)
    return tuple(math.comb(exponent, degree) for degree in range(exponent + 1))


def block_product(polynomials):
    result = (1,)
    for polynomial in polynomials:
        result = polynomial_product(result, polynomial)
    return result


def uncharged_envelope(internal_count, block_polynomials):
    require(type(internal_count) is int and internal_count >= 0, internal_count)
    return polynomial_product(one_x_power(internal_count),
                              block_product(block_polynomials))


def rank_envelope(rank, charge_defect, block_polynomials):
    require(type(rank) is int and rank >= 0 and type(charge_defect) is int and
            0 <= charge_defect <= rank, (rank, charge_defect))
    return polynomial_product(one_x_power(rank - charge_defect),
                              block_product(block_polynomials))


def charged_envelope(internal_count, rank, charge_defect, block_polynomials):
    require(type(internal_count) is int and internal_count >= 0 and
            type(rank) is int and rank >= 0 and type(charge_defect) is int and
            charge_defect >= 0 and internal_count + charge_defect <= rank,
            (internal_count, rank, charge_defect))
    return rank_envelope(rank, charge_defect, block_polynomials)


def cover_polynomial(covers):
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
    name: str
    weight: int
    rank: int
    charge_defect: int
    internal_candidates: tuple[str, ...]
    external_blocks: tuple[tuple[str, ...], ...]
    covers: tuple[tuple[frozenset[str], ...], ...]
    members: tuple[tuple[str, frozenset[str]], ...]


def validate_system(system):
    require(type(system) is FiniteSelectionSystem, system)
    require(type(system.weight) is int and system.weight >= 0 and
            type(system.rank) is int and system.rank >= 0 and
            type(system.charge_defect) is int and system.charge_defect >= 0, system)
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


def internal_count(system):
    return len(system.internal_candidates)


def block_polynomials(system):
    validate_system(system)
    return tuple(cover_polynomial(covers) for covers in system.covers)


def encoding_valid(system):
    validate_system(system)
    selections = [selected for label, selected in system.members]
    return (all(len(selected) == system.weight for selected in selections) and
            len(selections) == len(set(selections)))


def cover_valid(system):
    validate_system(system)
    for label, selected in system.members:
        for block, covers in zip(system.external_blocks, system.covers):
            if frozenset(selected.intersection(block)) not in covers:
                return False
    return True


def charge_valid(system):
    return internal_count(system) + system.charge_defect <= system.rank


def relaxed_selections(system):
    validate_system(system)
    result = set()
    for cover_tuple in itertools.product(*system.covers):
        external = frozenset().union(*cover_tuple) if cover_tuple else frozenset()
        remaining = system.weight - len(external)
        if 0 <= remaining <= internal_count(system):
            for chosen in itertools.combinations(system.internal_candidates, remaining):
                result.add(frozenset(external.union(chosen)))
    return frozenset(result)


def saturation_valid(system):
    actual = frozenset(selected for label, selected in system.members)
    return (encoding_valid(system) and cover_valid(system) and
            actual == relaxed_selections(system))


def selection_key(selected):
    return tuple(sorted(selected))


def make_relaxed_system(name, weight, rank, charge_defect, internal_candidates,
                        external_blocks, covers, pattern="all"):
    require(pattern in ("all", "even", "odd"), pattern)
    shell = FiniteSelectionSystem(name, weight, rank, charge_defect,
                                  internal_candidates, external_blocks, covers, ())
    relaxed = sorted(relaxed_selections(shell), key=selection_key)
    indices = (range(len(relaxed)) if pattern == "all" else
               range(0, len(relaxed), 2) if pattern == "even" else
               range(1, len(relaxed), 2))
    members = tuple((f"w{index:03d}", relaxed[index]) for index in indices)
    return FiniteSelectionSystem(name, weight, rank, charge_defect,
                                 internal_candidates, external_blocks, covers, members)


BRANCH = "01"
ROUND = 12
DATE = "2026-12-11"
PUBLIC_BASE_COMMIT = PUBLIC_BASE_COMMIT
PREVIOUS_ROUND_COMMIT = "6cb69fed4b0df10d72f7a0dc3e726fa493829ee6"
FINITE_TRANSPORT_MAX_INTERNAL = 3
FINITE_TRANSPORT_MAX_WEIGHT = 2
FINITE_REFINEMENT_MAX_WEIGHT = 2
PASCAL_AUDIT_MAX_RANK = 12

Selection = frozenset[str]
SelectionMap = tuple[tuple[Selection, Selection], ...]


@dataclass(frozen=True)
class SelectionTransport:
    name: str
    source: FiniteSelectionSystem
    target: FiniteSelectionSystem
    mapping: SelectionMap


@dataclass(frozen=True)
class FanInTransport:
    name: str
    sources: tuple[FiniteSelectionSystem, ...]
    target: FiniteSelectionSystem
    mappings: tuple[SelectionMap, ...]


@dataclass(frozen=True)
class BlockRefinement:
    name: str
    block_index: int
    subblocks: tuple[tuple[str, ...], ...]
    merged: FiniteSelectionSystem
    refined: FiniteSelectionSystem


def actual_selections(system: FiniteSelectionSystem) -> frozenset[Selection]:
    validate_system(system)
    return frozenset(selected for label, selected in system.members)


def selection_sort(selections) -> tuple[Selection, ...]:
    return tuple(sorted(selections, key=selection_key))


def internal_system(name: str, weight: int, candidates: tuple[str, ...],
                    pattern: str = "all") -> FiniteSelectionSystem:
    """A charge-saturated free-internal system, used for transport audits."""
    return make_relaxed_system(
        name, weight, len(candidates), 0, candidates, (), (), pattern)


def transport_from_images(name: str, source: FiniteSelectionSystem,
                          target: FiniteSelectionSystem,
                          images) -> SelectionTransport:
    source_relaxed = selection_sort(relaxed_selections(source))
    images = tuple(images)
    require(len(images) == len(source_relaxed), (name, "map length"))
    return SelectionTransport(name, source, target,
                              tuple(zip(source_relaxed, images)))


def map_dictionary(mapping: SelectionMap) -> dict[Selection, Selection]:
    dictionary = {}
    for source, target in mapping:
        require(type(source) is frozenset and type(target) is frozenset,
                (source, target, "selection map entry"))
        require(source not in dictionary, (source, "duplicate map domain"))
        dictionary[source] = target
    return dictionary


def image_of(dictionary: dict[Selection, Selection], selections) -> frozenset[Selection]:
    return frozenset(dictionary[selected] for selected in selections)


def collapse_defect(dictionary: dict[Selection, Selection],
                    selections) -> tuple[int, int]:
    """Return |S|-|tau(S)| and the equivalent sum of nontrivial fiber excesses."""
    selections = frozenset(selections)
    require(selections <= dictionary.keys(), "defect outside map domain")
    fibers = {}
    for selected in selections:
        target = dictionary[selected]
        fibers[target] = fibers.get(target, 0) + 1
    defect = sum(size - 1 for size in fibers.values())
    return len(selections) - len(fibers), defect


def charge_saturated(system: FiniteSelectionSystem) -> bool:
    return (charge_valid(system) and
            internal_count(system) + system.charge_defect == system.rank)


def uncharged_coefficient(system: FiniteSelectionSystem) -> int:
    polynomial = uncharged_envelope(internal_count(system),
                                         block_polynomials(system))
    value = coefficient(polynomial, system.weight)
    require(value == len(relaxed_selections(system)),
            (system.name, "relaxed coefficient"))
    return value


def saturated_rank_coefficient(system: FiniteSelectionSystem) -> int | None:
    if not charge_saturated(system):
        return None
    polynomial = charged_envelope(
        internal_count(system), system.rank, system.charge_defect,
        block_polynomials(system))
    value = coefficient(polynomial, system.weight)
    require(value == uncharged_coefficient(system),
            (system.name, "charge-saturated coefficient"))
    return value


def displayed_rank_coefficient(system: FiniteSelectionSystem) -> int | None:
    """The rank-envelope coefficient, including possible slack ghost capacity."""
    if system.charge_defect > system.rank:
        return None
    polynomial = rank_envelope(system.rank, system.charge_defect,
                               block_polynomials(system))
    return coefficient(polynomial, system.weight)


def mapping_output(mapping: SelectionMap) -> list[dict]:
    return [{"source": list(selection_key(source)),
             "target": list(selection_key(target))}
            for source, target in mapping]


def analyze_transport(transport: SelectionTransport, include_map: bool = False) -> dict:
    source, target = transport.source, transport.target
    validate_system(source)
    validate_system(target)
    source_relaxed = relaxed_selections(source)
    target_relaxed = relaxed_selections(target)
    source_actual = actual_selections(source)
    target_actual = actual_selections(target)
    dictionary = map_dictionary(transport.mapping)
    domain_valid = frozenset(dictionary) == source_relaxed
    codomain_valid = all(image in target_relaxed for image in dictionary.values())
    map_valid = domain_valid and codomain_valid
    source_encoding_cover = encoding_valid(source) and cover_valid(source)
    target_encoding_cover = encoding_valid(target) and cover_valid(target)
    actual_axioms = source_encoding_cover and target_encoding_cover
    source_saturation = saturation_valid(source)
    target_saturation = saturation_valid(target)

    row = {
        "name": transport.name,
        "source": source.name, "target": target.name,
        "source_weight": source.weight, "target_weight": target.weight,
        "source_actual_size": len(source.members),
        "target_actual_size": len(target.members),
        "source_relaxed_size": len(source_relaxed),
        "target_relaxed_size": len(target_relaxed),
        "domain_valid": domain_valid, "codomain_valid": codomain_valid,
        "map_valid": map_valid,
        "source_encoding_cover_valid": source_encoding_cover,
        "target_encoding_cover_valid": target_encoding_cover,
        "source_saturated": source_saturation,
        "target_saturated": target_saturation,
        "source_uncharged_coefficient": uncharged_coefficient(source),
        "target_uncharged_coefficient": uncharged_coefficient(target),
        "source_saturated_rank_coefficient": saturated_rank_coefficient(source),
        "target_saturated_rank_coefficient": saturated_rank_coefficient(target),
        "source_displayed_rank_coefficient": displayed_rank_coefficient(source),
        "target_displayed_rank_coefficient": displayed_rank_coefficient(target),
    }
    if include_map:
        row["mapping"] = mapping_output(transport.mapping)
    if not map_valid:
        row.update({
            "relaxed_injective": False, "relaxed_surjective": False,
            "relaxed_bijective": False, "injective_on_actual": False,
            "actual_image_contained": False, "actual_image_covers": False,
            "actual_image_exact": False, "saturation_transported": False,
            "bijection_gives_saturation_equivalence": False,
            "invalid_maps_do_not_transport_a_conclusion": True,
        })
        return row

    relaxed_image = image_of(dictionary, source_relaxed)
    actual_image = image_of(dictionary, source_actual)
    relaxed_injective = len(relaxed_image) == len(source_relaxed)
    relaxed_surjective = relaxed_image == target_relaxed
    relaxed_bijective = relaxed_injective and relaxed_surjective
    injective_on_actual = len(actual_image) == len(source_actual)
    actual_contained = actual_image <= target_actual
    actual_covers = target_actual <= actual_image
    actual_exact = actual_image == target_actual
    relaxed_defect, relaxed_fiber_defect = collapse_defect(dictionary, source_relaxed)
    actual_defect, actual_fiber_defect = collapse_defect(dictionary, source_actual)
    target_remainder = len(target_relaxed - relaxed_image)

    if relaxed_injective:
        require(len(source_relaxed) <= len(target_relaxed), transport.name)
        require(target_remainder == len(target_relaxed) - len(source_relaxed),
                (transport.name, "injective remainder"))
    if relaxed_surjective:
        require(len(source_relaxed) >= len(target_relaxed), transport.name)
        require(relaxed_defect == len(source_relaxed) - len(target_relaxed),
                (transport.name, "surjective defect"))
    if relaxed_bijective:
        require(len(source_relaxed) == len(target_relaxed) and relaxed_defect == 0,
                (transport.name, "bijective coefficient"))
    require(relaxed_defect == relaxed_fiber_defect >= 0,
            (transport.name, "relaxed defect ledger"))
    require(actual_defect == actual_fiber_defect >= 0,
            (transport.name, "actual defect ledger"))

    if actual_axioms:
        require(len(source.members) == len(source_actual) and
                len(target.members) == len(target_actual), transport.name)
        if actual_covers:
            require(len(target.members) <= len(actual_image) <= len(source.members),
                    (transport.name, "actual upper transport"))
        if actual_contained and injective_on_actual:
            require(len(source.members) <= len(target.members),
                    (transport.name, "actual lower transport"))
        if actual_exact:
            transported_defect = len(source.members) - len(target.members)
            require(len(target.members) == len(actual_image), transport.name)
            require(transported_defect == actual_defect,
                    (transport.name, "transported actual defect"))
            require((transported_defect == 0) == injective_on_actual,
                    (transport.name, "actual equality iff injective"))

    saturation_transported = (actual_axioms and source_saturation and
                              relaxed_surjective and actual_exact)
    if saturation_transported:
        require(target_saturation, (transport.name, "saturation transport"))
    bijection_equivalence = actual_axioms and relaxed_bijective and actual_exact
    if bijection_equivalence:
        require(source_saturation == target_saturation and
                len(source.members) == len(target.members),
                (transport.name, "bijective saturation equivalence"))

    source_rank_value = row["source_saturated_rank_coefficient"]
    target_rank_value = row["target_saturated_rank_coefficient"]
    if source_rank_value is not None and target_rank_value is not None:
        if relaxed_injective:
            require(source_rank_value <= target_rank_value,
                    (transport.name, "charged injection"))
        if relaxed_surjective:
            require(source_rank_value >= target_rank_value,
                    (transport.name, "charged surjection"))

    row.update({
        "relaxed_image_size": len(relaxed_image),
        "actual_image_size": len(actual_image),
        "relaxed_injective": relaxed_injective,
        "relaxed_surjective": relaxed_surjective,
        "relaxed_bijective": relaxed_bijective,
        "injective_on_actual": injective_on_actual,
        "actual_image_contained": actual_contained,
        "actual_image_covers": actual_covers,
        "actual_image_exact": actual_exact,
        "relaxed_collapse_defect": relaxed_defect,
        "actual_collapse_defect": actual_defect,
        "target_relaxed_remainder": target_remainder,
        "transported_actual_defect": (len(source.members) - len(target.members)
                                       if actual_axioms and actual_exact else None),
        "saturation_transported": saturation_transported,
        "bijection_gives_saturation_equivalence": bijection_equivalence,
        "invalid_maps_do_not_transport_a_conclusion": False,
    })
    if include_map:
        row["relaxed_image"] = [list(selection_key(selected))
                                for selected in selection_sort(relaxed_image)]
        row["actual_image"] = [list(selection_key(selected))
                               for selected in selection_sort(actual_image)]
    return row


def named_transport_examples() -> dict:
    rows = []

    source = internal_system("rename_source", 1, ("s0",))
    target = internal_system("rename_target", 1, ("t0",))
    transport = transport_from_images("bijective_renaming", source, target,
                                      (frozenset(("t0",)),))
    row = analyze_transport(transport, True)
    require(row["relaxed_bijective"] and row["actual_image_exact"] and
            row["saturation_transported"] and row["transported_actual_defect"] == 0,
            row)
    rows.append(row)

    source = internal_system("quotient_source", 1, ("s0", "s1"))
    target = internal_system("quotient_target", 1, ("t0",))
    transport = transport_from_images("surjective_quotient_defect", source, target,
                                      (frozenset(("t0",)), frozenset(("t0",))))
    row = analyze_transport(transport, True)
    require(row["relaxed_surjective"] and not row["relaxed_injective"] and
            row["source_actual_size"] == 2 and row["target_actual_size"] == 1 and
            row["relaxed_collapse_defect"] == row["transported_actual_defect"] == 1 and
            row["saturation_transported"], row)
    rows.append(row)

    source = internal_system("padding_source", 1, ("s0",))
    target = internal_system("padding_target", 1, ("t0", "t1"), "even")
    transport = transport_from_images("injective_padding_not_saturation", source, target,
                                      (frozenset(("t0",)),))
    row = analyze_transport(transport, True)
    require(row["relaxed_injective"] and not row["relaxed_surjective"] and
            row["actual_image_exact"] and row["source_saturated"] and
            not row["target_saturated"] and row["target_relaxed_remainder"] == 1 and
            not row["saturation_transported"], row)
    rows.append(row)

    source = internal_system("proper_source", 1, ("s0",))
    target = internal_system("proper_target", 1, ("t0", "t1"))
    transport = transport_from_images("injective_proper_actual_image", source, target,
                                      (frozenset(("t0",)),))
    row = analyze_transport(transport, True)
    require(row["actual_image_contained"] and not row["actual_image_covers"] and
            row["injective_on_actual"] and row["source_actual_size"] == 1 and
            row["target_actual_size"] == 2, row)
    rows.append(row)

    source = internal_system("nonsaturated_fan_source", 1, ("s0", "s1", "s2"), "even")
    target = internal_system("nonsaturated_fan_target", 1, ("t0", "t1"), "even")
    transport = transport_from_images(
        "surjection_without_source_saturation", source, target,
        (frozenset(("t0",)), frozenset(("t1",)), frozenset(("t0",))))
    row = analyze_transport(transport, True)
    require(row["relaxed_surjective"] and row["actual_image_exact"] and
            not row["source_saturated"] and not row["target_saturated"] and
            not row["saturation_transported"] and row["actual_collapse_defect"] == 1,
            row)
    rows.append(row)

    source = make_relaxed_system(
        "charge_tight_source", 1, 1, 0, ("s0",), (), ())
    target = make_relaxed_system(
        "charge_slack_target", 1, 2, 0, ("t0",), (), ())
    transport = transport_from_images(
        "relaxed_bijection_does_not_remove_charge_slack", source, target,
        (frozenset(("t0",)),))
    row = analyze_transport(transport, True)
    require(row["relaxed_bijective"] and row["source_saturated"] and
            row["target_saturated"] and row["source_actual_size"] ==
            row["target_actual_size"] == 1 and
            row["source_saturated_rank_coefficient"] == 1 and
            row["target_saturated_rank_coefficient"] is None and
            row["source_displayed_rank_coefficient"] == 1 and
            row["target_displayed_rank_coefficient"] == 2, row)
    rows.append(row)

    source = internal_system("invalid_weight_source", 2, ("s0", "s1"))
    target = internal_system("invalid_weight_target", 2, ("t0",))
    transport = SelectionTransport(
        "candidate_collapse_is_not_a_selection_map", source, target,
        ((frozenset(("s0", "s1")), frozenset(("t0",))),))
    row = analyze_transport(transport, True)
    require(row["domain_valid"] and not row["codomain_valid"] and
            not row["map_valid"] and row["target_relaxed_size"] == 0, row)
    rows.append(row)

    return {
        "transports": rows,
        "named_transport_count": len(rows),
        "invalid_transport_count": sum(not row["map_valid"] for row in rows),
        "surjective_defect_example": "2 saturated source selections -> 1 target selection; defect 1",
        "injective_non_attainment_example": "inclusion into a larger relaxed set does not realize the new selection",
        "proper_actual_image_example": "1 source member injects into a 2-member target, but gives no target upper bound",
        "source_saturation_is_separate_from_relaxed_surjectivity": True,
        "charge_slack_example": "a relaxed bijection preserves actual size 1, but slack rank capacities are 1 and 2",
        "candidate_level_collapse_requires_an_explicit_valid_selection_map": True,
    }


def analyze_fan_in(fan: FanInTransport, include_legs: bool = False) -> dict:
    require(len(fan.sources) == len(fan.mappings) and fan.sources, fan.name)
    legs = [SelectionTransport(f"{fan.name}_leg_{index}", source, fan.target, mapping)
            for index, (source, mapping) in enumerate(zip(fan.sources, fan.mappings))]
    rows = [analyze_transport(leg, include_legs) for leg in legs]
    map_valid = all(row["map_valid"] for row in rows)
    target_relaxed = relaxed_selections(fan.target)
    target_actual = actual_selections(fan.target)
    result = {
        "name": fan.name,
        "source_count": len(fan.sources),
        "target": fan.target.name,
        "map_valid": map_valid,
        "source_actual_sizes": [len(source.members) for source in fan.sources],
        "source_relaxed_sizes": [len(relaxed_selections(source))
                                 for source in fan.sources],
        "target_actual_size": len(fan.target.members),
        "target_relaxed_size": len(target_relaxed),
        "target_saturated": saturation_valid(fan.target),
    }
    if include_legs:
        result["legs"] = rows
    if not map_valid:
        result.update({"relaxed_images_disjoint": False, "relaxed_images_cover": False,
                       "actual_images_disjoint": False, "actual_images_cover": False,
                       "sum_law_certified": False, "saturation_transported": False})
        return result

    relaxed_images = []
    actual_images = []
    for source, mapping in zip(fan.sources, fan.mappings):
        dictionary = map_dictionary(mapping)
        relaxed_images.append(image_of(dictionary, relaxed_selections(source)))
        actual_images.append(image_of(dictionary, actual_selections(source)))
    relaxed_union = frozenset().union(*relaxed_images)
    actual_union = frozenset().union(*actual_images)
    relaxed_disjoint = sum(map(len, relaxed_images)) == len(relaxed_union)
    actual_disjoint = sum(map(len, actual_images)) == len(actual_union)
    relaxed_cover = relaxed_union == target_relaxed
    actual_cover = actual_union == target_actual
    actual_axioms = all(encoding_valid(source) and cover_valid(source)
                        for source in fan.sources) and (
                            encoding_valid(fan.target) and cover_valid(fan.target))
    sum_law = relaxed_disjoint and relaxed_cover
    if sum_law:
        require(len(target_relaxed) == sum(map(len, relaxed_images)), fan.name)
        defect = sum(len(relaxed_selections(source)) - len(image)
                     for source, image in zip(fan.sources, relaxed_images))
        require(defect == sum(len(relaxed_selections(source))
                              for source in fan.sources) - len(target_relaxed),
                (fan.name, "fan-in defect"))
        if all(len(image) == len(relaxed_selections(source))
               for source, image in zip(fan.sources, relaxed_images)):
            require(len(target_relaxed) == sum(len(relaxed_selections(source))
                                               for source in fan.sources),
                    (fan.name, "fan-in coefficient sum"))
    if actual_axioms and actual_disjoint and actual_cover:
        require(len(fan.target.members) == sum(map(len, actual_images)), fan.name)
        if all(len(image) == len(source.members)
               for source, image in zip(fan.sources, actual_images)):
            require(len(fan.target.members) == sum(len(source.members)
                                                   for source in fan.sources),
                    (fan.name, "fan-in actual sum"))
    saturation_transported = (actual_axioms and relaxed_cover and actual_cover and
                              all(saturation_valid(source) for source in fan.sources))
    if saturation_transported:
        require(saturation_valid(fan.target), (fan.name, "fan-in saturation"))
    if relaxed_disjoint:
        require(actual_disjoint, (fan.name, "actual inherits disjointness"))
    result.update({
        "relaxed_image_sizes": list(map(len, relaxed_images)),
        "actual_image_sizes": list(map(len, actual_images)),
        "relaxed_images_disjoint": relaxed_disjoint,
        "relaxed_images_cover": relaxed_cover,
        "actual_images_disjoint": actual_disjoint,
        "actual_images_cover": actual_cover,
        "sum_law_certified": sum_law,
        "saturation_transported": saturation_transported,
        "fan_in_collapse_defect": (sum(result["source_relaxed_sizes"]) - len(target_relaxed)
                                    if sum_law else None),
    })
    return result


def pascal_transport(previous_rank: int, weight: int,
                     name: str | None = None) -> FanInTransport:
    """The two canonical sources for C(r+1,m)=C(r,m)+C(r,m-1)."""
    require(type(previous_rank) is int and previous_rank >= 0 and
            type(weight) is int and 1 <= weight <= previous_rank + 1,
            (previous_rank, weight))
    name = name or f"pascal_r{previous_rank}_m{weight}"
    old = tuple(f"s{index}" for index in range(previous_rank))
    new = tuple(f"t{index}" for index in range(previous_rank + 1))
    rename = dict(zip(old, new))
    added = new[-1]
    without = internal_system(f"{name}_without_new", weight, old)
    with_new = internal_system(f"{name}_with_new", weight - 1, old)
    target = internal_system(f"{name}_target", weight, new)

    def renamed(selected, add_new):
        image = frozenset(rename[candidate] for candidate in selected)
        return frozenset(image.union((added,))) if add_new else image

    mappings = []
    for source, add_new in ((without, False), (with_new, True)):
        mappings.append(tuple((selected, renamed(selected, add_new))
                              for selected in selection_sort(relaxed_selections(source))))
    return FanInTransport(name, (without, with_new), target, tuple(mappings))


def pascal_certificate(previous_rank: int, weight: int) -> dict:
    import math
    fan = pascal_transport(previous_rank, weight)
    row = analyze_fan_in(fan)
    require(row["map_valid"] and row["relaxed_images_disjoint"] and
            row["relaxed_images_cover"] and row["actual_images_cover"] and
            row["sum_law_certified"] and row["saturation_transported"] and
            row["fan_in_collapse_defect"] == 0, row)
    expected = (math.comb(previous_rank, weight) if weight <= previous_rank else 0)
    second = math.comb(previous_rank, weight - 1)
    require(row["source_relaxed_sizes"] == [expected, second] and
            row["target_relaxed_size"] == expected + second ==
            math.comb(previous_rank + 1, weight), row)
    return {
        "name": row["name"], "previous_rank": previous_rank, "weight": weight,
        "without_new_coefficient": expected, "with_new_coefficient": second,
        "target_coefficient": row["target_relaxed_size"],
        "all_three_systems_charge_saturated": all(
            charge_saturated(source) for source in fan.sources) and charge_saturated(fan.target),
        "relaxed_images_disjoint_and_cover": True,
        "all_sources_saturated": all(saturation_valid(source) for source in fan.sources),
        "target_saturated_by_fan_in": row["saturation_transported"],
        "actual_target_size": row["target_actual_size"],
    }


def named_fan_in_examples() -> list[dict]:
    pascal = pascal_transport(3, 2, "pascal_r3_m2_named")
    pascal_row = analyze_fan_in(pascal, True)
    require(pascal_row["target_relaxed_size"] == 6 and
            pascal_row["source_relaxed_sizes"] == [3, 3] and
            pascal_row["sum_law_certified"] and pascal_row["saturation_transported"],
            pascal_row)

    left = internal_system("overlap_left", 1, ("a0",))
    right = internal_system("overlap_right", 1, ("b0",))
    target = internal_system("overlap_target", 1, ("t0",))
    mapping_left = ((frozenset(("a0",)), frozenset(("t0",))),)
    mapping_right = ((frozenset(("b0",)), frozenset(("t0",))),)
    overlap = FanInTransport("overlapping_fan_in_overcounts", (left, right), target,
                             (mapping_left, mapping_right))
    overlap_row = analyze_fan_in(overlap, True)
    require(not overlap_row["relaxed_images_disjoint"] and
            overlap_row["relaxed_images_cover"] and overlap_row["actual_images_cover"] and
            not overlap_row["sum_law_certified"] and
            overlap_row["target_actual_size"] == 1 and
            sum(overlap_row["source_actual_sizes"]) == 2, overlap_row)
    return [pascal_row, overlap_row]


def paired_two_element_refinement(
        name: str, weight: int, merged_covers, subcovers,
        pattern: str = "all") -> BlockRefinement:
    """Two singleton refinements of one external block, with identical members."""
    require(pattern in ("all", "even", "odd"), pattern)
    empty = frozenset()
    merged = FiniteSelectionSystem(
        name + "_merged", weight, 0, 0, (), (("a", "b"),),
        (tuple(merged_covers),), ())
    relaxed = selection_sort(relaxed_selections(merged))
    indices = (range(len(relaxed)) if pattern == "all" else
               range(0, len(relaxed), 2) if pattern == "even" else
               range(1, len(relaxed), 2))
    members = tuple((f"w{index:03d}", relaxed[index]) for index in indices)
    merged = FiniteSelectionSystem(
        name + "_merged", weight, 0, 0, (), (("a", "b"),),
        (tuple(merged_covers),), members)
    refined = FiniteSelectionSystem(
        name + "_refined", weight, 0, 0, (), (("a",), ("b",)),
        (tuple(subcovers[0]), tuple(subcovers[1])), members)
    return BlockRefinement(name, 0, (("a",), ("b",)), merged, refined)


def validate_refinement(certificate: BlockRefinement) -> None:
    merged, refined = certificate.merged, certificate.refined
    validate_system(merged)
    validate_system(refined)
    index = certificate.block_index
    subblocks = certificate.subblocks
    require(type(index) is int and 0 <= index < len(merged.external_blocks) and
            len(subblocks) >= 1, certificate.name)
    require(merged.weight == refined.weight and merged.rank == refined.rank and
            merged.charge_defect == refined.charge_defect and
            merged.internal_candidates == refined.internal_candidates and
            merged.members == refined.members, (certificate.name, "paired data"))
    require(len(refined.external_blocks) ==
            len(merged.external_blocks) - 1 + len(subblocks), certificate.name)
    require(refined.external_blocks[:index] == merged.external_blocks[:index] and
            refined.external_blocks[index + len(subblocks):] ==
            merged.external_blocks[index + 1:] and
            refined.covers[:index] == merged.covers[:index] and
            refined.covers[index + len(subblocks):] == merged.covers[index + 1:],
            (certificate.name, "other blocks"))
    require(refined.external_blocks[index:index + len(subblocks)] == subblocks,
            (certificate.name, "subblock positions"))
    flattened = tuple(candidate for block in subblocks for candidate in block)
    require(flattened == merged.external_blocks[index] and
            len(frozenset(flattened)) == len(flattened),
            (certificate.name, "ordered partition"))


def analyze_refinement(certificate: BlockRefinement,
                       include_covers: bool = False) -> dict:
    validate_refinement(certificate)
    merged, refined = certificate.merged, certificate.refined
    index = certificate.block_index
    subblocks = certificate.subblocks
    old_covers = merged.covers[index]
    new_covers = refined.covers[index:index + len(subblocks)]

    projection_valid = all(
        frozenset(cover.intersection(block)) in allowed
        for cover in old_covers
        for block, allowed in zip(subblocks, new_covers))
    combination_valid = all(
        frozenset().union(*cover_tuple) in old_covers
        for cover_tuple in itertools.product(*new_covers))
    merged_relaxed = relaxed_selections(merged)
    refined_relaxed = relaxed_selections(refined)
    old_polynomial = cover_polynomial(old_covers)
    new_polynomial = polynomial_product(
        one_x_power(0),
        block_product(cover_polynomial(covers) for covers in new_covers))
    merged_envelope = uncharged_envelope(internal_count(merged),
                                              block_polynomials(merged))
    refined_envelope = uncharged_envelope(internal_count(refined),
                                               block_polynomials(refined))
    if projection_valid:
        require(merged_relaxed <= refined_relaxed and
                polynomial_leq(old_polynomial, new_polynomial) and
                polynomial_leq(merged_envelope, refined_envelope),
                (certificate.name, "projection direction"))
        if cover_valid(merged):
            require(cover_valid(refined),
                    (certificate.name, "projected actual cover"))
    if combination_valid:
        require(refined_relaxed <= merged_relaxed and
                polynomial_leq(new_polynomial, old_polynomial) and
                polynomial_leq(refined_envelope, merged_envelope),
                (certificate.name, "combination direction"))
        if cover_valid(refined):
            require(cover_valid(merged),
                    (certificate.name, "combined actual cover"))
    exact = projection_valid and combination_valid
    if exact:
        require(merged_relaxed == refined_relaxed and
                old_polynomial == new_polynomial and
                merged_envelope == refined_envelope and
                cover_valid(merged) == cover_valid(refined) and
                saturation_valid(merged) == saturation_valid(refined),
                (certificate.name, "refinement bijection"))
    row = {
        "name": certificate.name,
        "weight": merged.weight,
        "block_index": index,
        "subblock_count": len(subblocks),
        "projection_valid": projection_valid,
        "combination_valid": combination_valid,
        "exact_bijection": exact,
        "merged_cover_count": len(old_covers),
        "refined_cover_product_count": (math.prod(map(len, new_covers))
                                         if new_covers else 1),
        "merged_block_polynomial": list(old_polynomial),
        "refined_block_product_polynomial": list(new_polynomial),
        "merged_relaxed_size": len(merged_relaxed),
        "refined_relaxed_size": len(refined_relaxed),
        "refinement_signed_excess": len(refined_relaxed) - len(merged_relaxed),
        "merged_actual_size": len(merged.members),
        "refined_actual_size": len(refined.members),
        "merged_cover_valid": cover_valid(merged),
        "refined_cover_valid": cover_valid(refined),
        "merged_saturated": saturation_valid(merged),
        "refined_saturated": saturation_valid(refined),
        "charge_data_unchanged": (merged.rank, merged.charge_defect,
                                   internal_count(merged)) ==
                                  (refined.rank, refined.charge_defect,
                                   internal_count(refined)),
    }
    if include_covers:
        row["merged_covers"] = [list(selection_key(cover)) for cover in old_covers]
        row["refined_covers"] = [
            [list(selection_key(cover)) for cover in covers]
            for covers in new_covers]
    return row


def named_refinement_examples() -> list[dict]:
    empty = frozenset()
    a, b = frozenset(("a",)), frozenset(("b",))
    ab = frozenset(("a", "b"))
    full_old = (empty, a, b, ab)
    full_new = ((empty, a), (empty, b))

    exact = paired_two_element_refinement(
        "exact_block_refinement", 2, full_old, full_new)
    exact_row = analyze_refinement(exact, True)
    require(exact_row["exact_bijection"] and
            exact_row["merged_block_polynomial"] == [1, 2, 1] and
            exact_row["merged_saturated"] and exact_row["refined_saturated"], exact_row)

    projection = paired_two_element_refinement(
        "projection_only_strict_refinement", 2, (a, b), full_new)
    projection_row = analyze_refinement(projection, True)
    require(projection_row["projection_valid"] and
            not projection_row["combination_valid"] and
            projection_row["merged_relaxed_size"] == 0 and
            projection_row["refined_relaxed_size"] == 1 and
            projection_row["refinement_signed_excess"] == 1, projection_row)

    combination = paired_two_element_refinement(
        "combination_only_strict_refinement", 1, (empty, a),
        ((empty,), (empty,)))
    combination_row = analyze_refinement(combination, True)
    require(combination_row["combination_valid"] and
            not combination_row["projection_valid"] and
            combination_row["merged_relaxed_size"] == 1 and
            combination_row["refined_relaxed_size"] == 0 and
            combination_row["merged_saturated"] and
            not combination_row["refined_cover_valid"], combination_row)

    nonsaturated = paired_two_element_refinement(
        "exact_refinement_does_not_create_saturation", 1,
        full_old, full_new, "even")
    nonsaturated_row = analyze_refinement(nonsaturated, True)
    require(nonsaturated_row["exact_bijection"] and
            not nonsaturated_row["merged_saturated"] and
            not nonsaturated_row["refined_saturated"] and
            nonsaturated_row["merged_actual_size"] == 1 and
            nonsaturated_row["merged_relaxed_size"] == 2, nonsaturated_row)
    return [exact_row, projection_row, combination_row, nonsaturated_row]


def systematic_transport_audit() -> dict:
    pair_count = maps_checked = injective_count = surjective_count = 0
    bijective_count = actual_exact_count = upper_count = lower_count = 0
    saturation_count = bijection_saturation_count = charged_comparison_count = 0
    source_relaxed_total = target_relaxed_total = source_actual_total = 0
    for source_count in range(FINITE_TRANSPORT_MAX_INTERNAL + 1):
        for target_count in range(FINITE_TRANSPORT_MAX_INTERNAL + 1):
            for source_weight in range(FINITE_TRANSPORT_MAX_WEIGHT + 1):
                for target_weight in range(FINITE_TRANSPORT_MAX_WEIGHT + 1):
                    for source_pattern in ("all", "even", "odd"):
                        for target_pattern in ("all", "even", "odd"):
                            pair_count += 1
                            stem = (f"c{source_count}_d{target_count}_m{source_weight}_"
                                    f"n{target_weight}_{source_pattern}_{target_pattern}")
                            source = internal_system(
                                "audit_source_" + stem, source_weight,
                                tuple(f"s{index}" for index in range(source_count)),
                                source_pattern)
                            target = internal_system(
                                "audit_target_" + stem, target_weight,
                                tuple(f"t{index}" for index in range(target_count)),
                                target_pattern)
                            source_relaxed = selection_sort(relaxed_selections(source))
                            target_relaxed = selection_sort(relaxed_selections(target))
                            for images in itertools.product(target_relaxed,
                                                            repeat=len(source_relaxed)):
                                transport = transport_from_images(
                                    "audit_" + stem, source, target, images)
                                row = analyze_transport(transport)
                                require(row["map_valid"] and
                                        row["source_encoding_cover_valid"] and
                                        row["target_encoding_cover_valid"], row)
                                maps_checked += 1
                                source_relaxed_total += row["source_relaxed_size"]
                                target_relaxed_total += row["target_relaxed_size"]
                                source_actual_total += row["source_actual_size"]
                                injective_count += row["relaxed_injective"]
                                surjective_count += row["relaxed_surjective"]
                                bijective_count += row["relaxed_bijective"]
                                actual_exact_count += row["actual_image_exact"]
                                upper_count += row["actual_image_covers"]
                                lower_count += (row["actual_image_contained"] and
                                                row["injective_on_actual"])
                                saturation_count += row["saturation_transported"]
                                bijection_saturation_count += \
                                    row["bijection_gives_saturation_equivalence"]
                                if ((row["relaxed_injective"] or row["relaxed_surjective"]) and
                                        row["source_saturated_rank_coefficient"] is not None and
                                        row["target_saturated_rank_coefficient"] is not None):
                                    charged_comparison_count += 1
    require(pair_count == 1296 and maps_checked == 2556,
            (pair_count, maps_checked))
    return {
        "maximum_internal_count": FINITE_TRANSPORT_MAX_INTERNAL,
        "maximum_source_or_target_weight": FINITE_TRANSPORT_MAX_WEIGHT,
        "realization_patterns": ["all", "even", "odd"],
        "system_pairs_considered": pair_count,
        "total_selection_maps_checked": maps_checked,
        "map_validity_checks": maps_checked,
        "relaxed_defect_ledger_checks": maps_checked,
        "actual_defect_ledger_checks": maps_checked,
        "relaxed_injective_maps": injective_count,
        "relaxed_surjective_maps": surjective_count,
        "relaxed_bijective_maps": bijective_count,
        "actual_image_exact_maps": actual_exact_count,
        "actual_upper_transport_checks": upper_count,
        "actual_lower_transport_checks": lower_count,
        "saturation_transport_checks": saturation_count,
        "bijection_saturation_equivalence_checks": bijection_saturation_count,
        "charge_saturated_coefficient_comparisons": charged_comparison_count,
        "source_relaxed_selection_occurrences": source_relaxed_total,
        "target_relaxed_selection_occurrences": target_relaxed_total,
        "source_actual_member_occurrences": source_actual_total,
        "violations": 0,
        "finite_total_maps_are_an_audit_not_the_arbitrary_transport_proof": True,
    }


def cover_family(covers, mask: int) -> tuple[frozenset[str], ...]:
    return tuple(cover for index, cover in enumerate(covers) if mask & (1 << index))


def systematic_refinement_audit() -> dict:
    empty = frozenset()
    a, b = frozenset(("a",)), frozenset(("b",))
    ab = frozenset(("a", "b"))
    old_options = (empty, a, b, ab)
    a_options = (empty, a)
    b_options = (empty, b)
    certificates = projection_count = combination_count = exact_count = 0
    strict_projection_count = strict_combination_count = 0
    directional_checks = saturation_checks = actual_member_total = 0
    for old_mask in range(16):
        old_covers = cover_family(old_options, old_mask)
        for a_mask in range(4):
            for b_mask in range(4):
                new_covers = (cover_family(a_options, a_mask),
                              cover_family(b_options, b_mask))
                for weight in range(FINITE_REFINEMENT_MAX_WEIGHT + 1):
                    for pattern in ("all", "even", "odd"):
                        name = (f"refine_o{old_mask}_a{a_mask}_b{b_mask}_"
                                f"m{weight}_{pattern}")
                        certificate = paired_two_element_refinement(
                            name, weight, old_covers, new_covers, pattern)
                        row = analyze_refinement(certificate)
                        certificates += 1
                        projection_count += row["projection_valid"]
                        combination_count += row["combination_valid"]
                        exact_count += row["exact_bijection"]
                        directional_checks += row["projection_valid"]
                        directional_checks += row["combination_valid"]
                        saturation_checks += row["exact_bijection"]
                        actual_member_total += row["merged_actual_size"]
                        strict_projection_count += (
                            row["projection_valid"] and not row["combination_valid"] and
                            row["refinement_signed_excess"] > 0)
                        strict_combination_count += (
                            row["combination_valid"] and not row["projection_valid"] and
                            row["refinement_signed_excess"] < 0)
                        if row["exact_bijection"]:
                            require(row["merged_saturated"] == row["refined_saturated"] and
                                    row["merged_block_polynomial"] ==
                                    row["refined_block_product_polynomial"], row)
    require(certificates == 2304, certificates)
    return {
        "merged_cover_families": 16,
        "refined_cover_family_pairs": 16,
        "maximum_weight": FINITE_REFINEMENT_MAX_WEIGHT,
        "realization_patterns": ["all", "even", "odd"],
        "paired_refinements_checked": certificates,
        "projection_valid_certificates": projection_count,
        "combination_valid_certificates": combination_count,
        "exact_bijection_certificates": exact_count,
        "directional_relaxed_and_polynomial_checks": directional_checks,
        "exact_saturation_equivalence_checks": saturation_checks,
        "strict_projection_only_certificates": strict_projection_count,
        "strict_combination_only_certificates": strict_combination_count,
        "actual_member_occurrences_per_side": actual_member_total,
        "violations": 0,
        "finite_refinements_are_an_audit_not_the_arbitrary_block_proof": True,
    }


def pascal_audit() -> tuple[list[dict], dict]:
    rows = []
    for rank in range(PASCAL_AUDIT_MAX_RANK + 1):
        for weight in range(1, rank + 2):
            rows.append(pascal_certificate(rank, weight))
    require(len(rows) == 91, len(rows))
    summary = {
        "maximum_previous_rank": PASCAL_AUDIT_MAX_RANK,
        "certificates_checked": len(rows),
        "source_systems_checked": 2 * len(rows),
        "target_relaxed_selection_total": sum(row["target_coefficient"] for row in rows),
        "charge_saturated_pascal_certificates": sum(
            row["all_three_systems_charge_saturated"] for row in rows),
        "fan_in_sum_law_checks": len(rows),
        "fan_in_saturation_transport_checks": len(rows),
        "violations": 0,
        "arbitrary_r_m_proof_is_partition_by_membership_of_the_new_candidate": True,
        "finite_table_is_not_the_arbitrary_r_m_proof": True,
    }
    return rows, summary


def arbitrary_order_theorems() -> list[dict]:
    return [
        {"id": "B01-T058", "name": "relaxed selection transport and exact defect ledgers",
         "statement": "Let R and R' be the finite relaxed selection sets of two encoded systems, at possibly different weights, and let tau:R->R' be a total map. Injectivity gives |R|<=|R'| with remainder |R'|-tau(R); surjectivity gives |R|>=|R'|; bijectivity gives equality. In every case |R|-|tau(R)|=sum_{T in tau(R)}(|tau^-1(T)|-1). These are transport theorems for the uncharged coefficients. If c+q=r on both sides, the same comparisons apply to the charged rank coefficients."},
        {"id": "B01-T059", "name": "actual image law separates upper, lower, and exact transport",
         "statement": "Let A and A' be the actual encoded subsets of R and R'. If A' is contained in tau(A), then the target fiber size is at most the source fiber size. If tau(A) is contained in A' and tau is injective on A, the source size is at most the target size. If tau(A)=A', the target size is exactly |tau(A)| and the source-minus-target difference is the actual collapse defect sum_{T in A'}(|A cap tau^-1(T)|-1); equality holds exactly when tau is injective on A. An injection into a proper actual image gives no target upper bound."},
        {"id": "B01-T060", "name": "fan-in sum law, transported attainment, and Pascal splitting",
         "statement": "For maps tau_theta:R_theta->R', pairwise disjoint images covering R' give |R'|=sum_theta|tau_theta(R_theta)|, which equals the sum of source coefficients exactly when every map is injective. If the target actual encoded set is the union of the actual images, disjointness gives the analogous actual sum. If all sources are saturated and the relaxed images cover R', the target is saturated. Partitioning m-subsets of [r+1] by membership of the new candidate gives the two canonical injections from m-subsets and (m-1)-subsets of [r], hence C(r+1,m)=C(r,m)+C(r,m-1), and transports saturation for arbitrary r,m."},
        {"id": "B01-T061", "name": "two-sided block refinement transport and saturation equivalence",
         "statement": "Split an external block into ordered disjoint subblocks. If every old cover projects to an allowed subcover in each piece, old relaxed selections inject into the refined relaxation and the old block polynomial is coefficientwise at most the product of subblock polynomials. If every tuple of allowed subcovers combines to an old cover, the reverse inclusion and polynomial inequality hold. Both conditions give a bijection, coefficient identity, unchanged charge data, and saturation equivalence for identical actual members. Either condition alone can be strict, as shown by explicit opposite one-way examples; exact refinement alone does not create saturation."},
    ]


def build_analysis() -> dict:
    examples = named_transport_examples()
    fan_examples = named_fan_in_examples()
    refinement_examples = named_refinement_examples()
    finite = systematic_transport_audit()
    refinements = systematic_refinement_audit()
    pascal_rows, pascal = pascal_audit()
    return {
        "metadata": {
            "branch": BRANCH, "round": ROUND, "date": DATE,
            "title": "selection transport, defect ledgers, and attainment",
            "public_base_commit": PUBLIC_BASE_COMMIT,
            "previous_round_commit": PREVIOUS_ROUND_COMMIT,
            "target_file_read": False, "saved_target_compared": False,
            "solver_used": False, "old_formal_witnesses_modified": False,
            "root_readme_modified": False, "main_registry_modified": False,
            "full_repository_tests_run": False, "cloud_operations_performed": False,
            "next_round_started": False,
            "relaxed_selection_transport_proved": True,
            "actual_image_defect_law_proved": True,
            "fan_in_attainment_and_pascal_transport_proved": True,
            "two_sided_block_refinement_proved": True,
            "transport_failure_counterexamples_classified": True,
            "charge_slack_transport_boundary_classified": True,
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
            "relaxed_transport": "a total map tau:R->R' between relaxed selection sets; source and target weights may differ",
            "relaxed_collapse_defect": "|R|-|tau(R)|=sum over target images of (fiber size minus one)",
            "actual_encoded_sets": "A=sigma(F) and A'=sigma'(F'); encoding and complete cover make these subsets of R and R'",
            "actual_upper_transport": "A' contained in tau(A) implies |F'|<=|F|",
            "actual_lower_transport": "tau(A) contained in A' and tau injective on A implies |F|<=|F'|",
            "fan_in_sum": "pairwise disjoint relaxed images covering R' give an exact sum of image sizes",
            "fan_in_attainment": "saturated sources plus covering relaxed and actual images give a saturated target",
            "projection_condition": "each old block cover projects to an allowed cover in every refined subblock",
            "combination_condition": "every allowed subcover tuple has its union in the old block cover family",
            "charged_transport_boundary": "rank coefficients coincide with relaxed coefficients here only under c+q=r on the relevant side",
        },
        "named_transport_examples": examples,
        "named_fan_in_examples": fan_examples,
        "named_refinement_examples": refinement_examples,
        "finite_transport_audit": finite,
        "finite_refinement_audit": refinements,
        "pascal_transport_certificates": pascal_rows,
        "pascal_transport_audit": pascal,
        "evidence_summary": {
            "named_single_transports": examples["named_transport_count"],
            "invalid_named_transports": examples["invalid_transport_count"],
            "named_fan_in_transports": len(fan_examples),
            "named_block_refinements": len(refinement_examples),
            "finite_total_selection_maps": finite["total_selection_maps_checked"],
            "finite_system_pairs": finite["system_pairs_considered"],
            "finite_paired_refinements": refinements["paired_refinements_checked"],
            "pascal_certificates": pascal["certificates_checked"],
            "finite_audits_are_not_the_arbitrary_system_or_r_m_proof": True,
            "second_independent_model_not_claimed": True,
            "general_dominance_threshold_not_claimed": True,
        },
        "scope_boundary": "This round proves finite-set transport, exact collapse and remainder ledgers, fan-in attainment, and two-sided block refinement for encoded selection systems. It does not assert that an arbitrary candidate-level map induces a legal selection map, does not turn one-way refinement into an identity, and does not replace direct attainment by injection alone. Pascal splitting is a canonical transport inside the same binomial selection model, not the planned second independent model. No new general polynomial merging or dominance threshold theorem is claimed; unrestricted gap-(3m) fibers, arbitrary-gap multiplicities, a natural area partner, and the original problem remain outside this round.",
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
