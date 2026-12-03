"""Round 93: audit direct area pullbacks through existing global dynamics.

The construction layer reads no target coefficients.  It builds promotion,
rowmotion, evacuation and folded-zeta maps from their target-independent
definitions.  Only ``audit_against_targets`` receives stored target counters,
and its exact finite comparisons are kept separate from the general exclusion
certificates.  The area marginal required by q,t symmetry is recorded as
necessary, never sufficient; it is not the Gaussian binomial marginal.
"""

from __future__ import annotations

import argparse
import collections
import hashlib
import json
from pathlib import Path

from typeb.core import research
from typeb.core import zeta_maps as zm
from typeb.coordinates import two_row as tr
from typeb.rowmotion import band_refinement as br
from typeb.rowmotion import central_dynamics as cd
from typeb.transport import promotion_transport as pt

ROOT = Path(__file__).resolve().parents[3]
DEFAULT_WITNESS = ROOT / "见证/运输/global-bijection-area-audit.json"
DEFAULT_POLYNOMIALS = ROOT / "data/polynomials.json"


class VerificationError(ValueError):
    """A candidate, domain, collision, or saved-witness check failed."""


def require(condition: bool, message: object) -> None:
    if not condition:
        raise VerificationError(message)


def validate_order(n: int) -> None:
    require(type(n) is int and n >= 1, n)


def zero_word(n: int) -> str:
    validate_order(n)
    return "NE" * n


def full_word(n: int) -> str:
    require(type(n) is int and n >= 1, n)
    return "N" * (2 * n)


def canonical_terms(counter: collections.Counter) -> list[list[int]]:
    return [[a, s, counter[a, s]] for a, s in sorted(counter)]


def counter_from_terms(terms: list[list[int]]) -> collections.Counter:
    answer = collections.Counter()
    for term in terms:
        require(type(term) is list and len(term) == 3, term)
        a, s, multiplicity = term
        require(all(type(x) is int for x in term) and multiplicity > 0, term)
        answer[a, s] += multiplicity
    return answer


def joint_distribution(paths: list[str], mapping: dict[str, str]) -> collections.Counter:
    require(set(mapping) == set(paths), "mapping domain differs from path set")
    require(len(set(mapping.values())) == len(paths), "mapping is not bijective")
    require(set(mapping.values()) <= set(paths), "mapping image is not legal")
    return collections.Counter(
        (research.area(word), research.area(mapping[word])) for word in paths
    )


def inverse_mapping(mapping: dict[str, str]) -> dict[str, str]:
    require(len(set(mapping.values())) == len(mapping), "cannot invert non-bijection")
    return {image: word for word, image in mapping.items()}


def mapping_power(mapping: dict[str, str], exponent: int) -> dict[str, str]:
    require(type(exponent) is int and exponent >= 0, exponent)
    result = {word: word for word in mapping}
    for _ in range(exponent):
        result = {word: mapping[result[word]] for word in mapping}
    return result


def base_mappings(n: int) -> tuple[list[str], dict[str, dict[str, str]]]:
    """Build the three old global dynamics without reading target data."""
    validate_order(n)
    paths = research.enumerate_paths(n)
    legal = set(paths)
    promotion = {word: pt.formula_promotion(word) for word in paths}
    evacuation = {word: tr.evacuated_word(word) for word in paths}
    require(set(promotion.values()) == legal, (n, "promotion"))
    require(set(evacuation.values()) == legal, (n, "evacuation"))

    poset = research.root_poset_cells(n)
    below, _ = cd.relation_data(poset)
    lookup = {research.path_cells(word): word for word in paths}
    require(len(lookup) == len(paths), (n, "ideal lookup collision"))
    rowmotion = {}
    for word in paths:
        image = cd.rowmotion(research.path_cells(word), poset, below)
        require(image in lookup, (n, word, "rowmotion image missing"))
        rowmotion[word] = lookup[image]
    require(set(rowmotion.values()) == legal, (n, "rowmotion"))
    return paths, {
        "promotion": promotion,
        "rowmotion": rowmotion,
        "evacuation": evacuation,
    }


def endpoint_record(n: int, paths: list[str], mapping: dict[str, str]) -> dict:
    zero, full = zero_word(n), full_word(n)
    require(zero in paths and full in paths, n)
    zero_image, full_image = mapping[zero], mapping[full]
    return {
        "zero_image": zero_image,
        "zero_image_area": research.area(zero_image),
        "full_image": full_image,
        "full_image_area": research.area(full_image),
        "endpoint_compatible": zero_image == full and full_image == zero,
    }


def candidate_record(name: str, family: str, exponent: int | None,
                     n: int, paths: list[str], mapping: dict[str, str]) -> dict:
    joint = joint_distribution(paths, mapping)
    area_marginal = collections.Counter()
    partner_marginal = collections.Counter()
    for (area, partner), multiplicity in joint.items():
        area_marginal[area] += multiplicity
        partner_marginal[partner] += multiplicity
    # q,t symmetry requires the partner marginal to equal the area marginal.
    # That marginal is not the Gaussian binomial: already at n=2 they differ.
    require(partner_marginal == area_marginal, (n, name, "area pullback marginal"))
    record = {
        "name": name,
        "family": family,
        "exponent": exponent,
        "n": n,
        "path_count": len(paths),
        "is_global_bijection": True,
        "symmetric_area_partner_marginal": True,
        "area_marginal_terms": [[key, area_marginal[key]] for key in sorted(area_marginal)],
        "endpoints": endpoint_record(n, paths, mapping),
        "joint_terms": canonical_terms(joint),
        "joint_sha256": hashlib.sha256(
            json.dumps(canonical_terms(joint), separators=(",", ":")).encode()
        ).hexdigest(),
    }
    return record


def build_candidate_order(n: int) -> dict:
    """Target-independent candidate generation for one order.

    Promotion powers are reduced to identity, promotion and inverse: promotion
    and evacuation fix the full path, while promotion preserves its two-row
    shape.  Those facts exclude every other power without enumerating the very
    large global permutation order.  Every rowmotion power is retained because
    its order is exactly 2n.
    """
    paths, bases = base_mappings(n)
    candidates = []
    candidates.append(candidate_record(
        "identity", "identity", 0, n, paths, {word: word for word in paths}
    ))
    candidates.append(candidate_record(
        "promotion", "promotion", 1, n, paths, bases["promotion"]
    ))
    candidates.append(candidate_record(
        "inverse_promotion", "promotion", -1, n, paths,
        inverse_mapping(bases["promotion"])
    ))
    candidates.append(candidate_record(
        "evacuation", "evacuation", 1, n, paths, bases["evacuation"]
    ))
    row = bases["rowmotion"]
    for exponent in range(2 * n):
        name = "rowmotion_identity" if exponent == 0 else f"rowmotion_power_{exponent}"
        candidates.append(candidate_record(
            name, "rowmotion", exponent, n, paths, mapping_power(row, exponent)
        ))
    return {
        "n": n,
        "path_count": len(paths),
        "candidate_count": len(candidates),
        "candidates": candidates,
    }


def build_candidate_records(max_n: int = 5) -> dict:
    require(type(max_n) is int and 1 <= max_n <= 6, max_n)
    return {
        "max_n": max_n,
        "construction_reads_target_coefficients": False,
        "orders": [build_candidate_order(n) for n in range(1, max_n + 1)],
    }


def endpoint_obstruction_certificate(n: int) -> dict:
    """General necessary endpoint conditions, independent of stored targets."""
    validate_order(n)
    zero, full = zero_word(n), full_word(n)
    require(research.area(zero) == 0 and research.area(full) == n * n, n)
    promoted_full = pt.formula_promotion(full)
    evacuated_full = tr.evacuated_word(full)
    promoted_zero = pt.formula_promotion(zero)
    require(promoted_full == full and evacuated_full == full, n)
    require(tr.shape_of(promoted_zero) == tr.shape_of(zero), n)
    require(tr.shape_of(zero) != tr.shape_of(full), n)

    zero_to_full_exponents = [2 * n - 1]
    image_at_forced_exponent = br.principal_word(n, 2 * n - 2)
    image_area = br.band_area(n, 2 * n - 2)
    require(image_area == n * n - 1, (n, image_area))
    if n == 1:
        require(image_at_forced_exponent == zero and image_area == 0, n)
    else:
        require(image_area > 0 and image_at_forced_exponent != zero, n)
    return {
        "n": n,
        "zero": zero,
        "full": full,
        "zero_area": 0,
        "full_area": n * n,
        "necessary_partner_values": {"zero": n * n, "full": 0},
        "necessary_bijection_images": {"zero": full, "full": zero},
        "promotion": {
            "full_fixed": True,
            "zero_shape": list(tr.shape_of(zero)),
            "full_shape": list(tr.shape_of(full)),
            "all_integer_powers_excluded": True,
            "reason": "full is fixed; independently, promotion preserves two-row shape",
        },
        "evacuation": {
            "full_fixed": True,
            "all_integer_powers_excluded": True,
            "reason": "the unique one-row standard tableau is evacuated to itself",
        },
        "rowmotion": {
            "order": 2 * n,
            "zero_to_full_exponents_mod_order": zero_to_full_exponents,
            "full_image_at_forced_exponent": image_at_forced_exponent,
            "full_image_area_at_forced_exponent": image_area,
            "all_integer_powers_excluded": n >= 2,
            "sole_exception": n == 1,
        },
    }


def _zeta_function(kind: str):
    require(kind in {"B", "C"}, kind)
    return zm.zeta_b if kind == "B" else zm.zeta_c


def folded_zeta_image(word: str, kind: str) -> dict:
    """Close centrally, apply zeta, and take the first half of its ballot image."""
    tr.shape_of(word)
    closure = tr.central_closure(word)
    image = _zeta_function(kind)(closure)
    require(len(image) == 2 * len(word), (kind, word, image))
    half = image[:len(word)]
    tr.shape_of(half)
    return {
        "input": word,
        "closure": closure,
        "zeta_image": image,
        "first_half": half,
        "zeta_image_is_central": image == tr.central_closure(half),
    }


def central_zeta_closed_form(n: int, kind: str) -> dict:
    """The explicit non-central family N^(2n-1)E, for either zeta spelling."""
    validate_order(n)
    word = "N" * (2 * n - 1) + "E"
    record = folded_zeta_image(word, kind)
    expected = "NNEE" + "NE" * (2 * n - 2)
    require(record["zeta_image"] == expected, (n, kind, record, expected))
    expected_half = "NN" if n == 1 else "NNEE" + "NE" * (n - 2)
    require(record["first_half"] == expected_half, (n, kind, record))
    if n >= 2:
        require(not record["zeta_image_is_central"], (n, kind, record))
    record.update({"n": n, "kind": kind, "expected_zeta_image": expected,
                   "general_noncentral_for_n_at_least_2": n >= 2})
    return record


def folded_zeta_collision_certificate(n: int, kind: str) -> dict:
    """A uniform collision after first-half truncation, for every n >= 2."""
    validate_order(n)
    require(n >= 2, n)
    if n == 2:
        left, right, expected = "NNEE", "NENN", "NNEN"
    elif n == 3:
        left, right, expected = "NNNNEE", "NNNEEE", "NNENEN"
    else:
        left = full_word(n)
        right = "NE" + "N" * (2 * n - 2)
        expected = zero_word(n)
    require(left != right, (n, left, right))
    left_record = folded_zeta_image(left, kind)
    right_record = folded_zeta_image(right, kind)
    require(left_record["first_half"] == expected, (n, kind, left_record, expected))
    require(right_record["first_half"] == expected, (n, kind, right_record, expected))
    return {
        "n": n,
        "kind": kind,
        "left": left,
        "right": right,
        "common_first_half": expected,
        "left_zeta_image": left_record["zeta_image"],
        "right_zeta_image": right_record["zeta_image"],
        "distinct_inputs": True,
        "not_injective": True,
    }


def folded_zeta_order(n: int) -> dict:
    paths = research.enumerate_paths(n)
    records = []
    for kind in ("B", "C"):
        images = {word: folded_zeta_image(word, kind) for word in paths}
        fibers = collections.defaultdict(list)
        for word in paths:
            fibers[images[word]["first_half"]].append(word)
        collisions = [
            {"output": output, "inputs": sorted(inputs)}
            for output, inputs in sorted(fibers.items()) if len(inputs) > 1
        ]
        records.append({
            "n": n,
            "kind": kind,
            "path_count": len(paths),
            "distinct_first_half_count": len(fibers),
            "is_global_bijection": len(fibers) == len(paths),
            "all_first_halves_legal": True,
            "central_zeta_image_count": sum(
                image["zeta_image_is_central"] for image in images.values()
            ),
            "collision_count": len(collisions),
            "collision_examples": collisions[:8],
            "uniform_collision": (
                folded_zeta_collision_certificate(n, kind) if n >= 2 else None
            ),
            "noncentral_family": central_zeta_closed_form(n, kind),
        })
    return {"n": n, "types": records}


def build_folded_zeta_records(max_n: int = 5, formula_max_n: int = 30) -> dict:
    require(type(max_n) is int and 1 <= max_n <= 6, max_n)
    require(type(formula_max_n) is int and formula_max_n >= max_n, formula_max_n)
    return {
        "max_n": max_n,
        "formula_max_n": formula_max_n,
        "orders": [folded_zeta_order(n) for n in range(1, max_n + 1)],
        "closed_form_regression": [
            central_zeta_closed_form(n, kind)
            for n in range(1, formula_max_n + 1) for kind in ("B", "C")
        ],
        "construction_reads_target_coefficients": False,
    }


def _counter_difference(left: collections.Counter,
                        right: collections.Counter) -> collections.Counter:
    return collections.Counter({
        key: value for key, value in (left - right).items() if value > 0
    })


def audit_against_targets(candidate_records: dict, targets: dict) -> dict:
    """Separate finite falsification layer; never called during map construction."""
    require(candidate_records.get("construction_reads_target_coefficients") is False,
            "construction provenance missing")
    audited = json.loads(json.dumps(candidate_records, ensure_ascii=False, sort_keys=True))
    for order in audited["orders"]:
        n = order["n"]
        require(n in targets, ("target missing", n))
        target = targets[n]
        for candidate in order["candidates"]:
            joint = counter_from_terms(candidate["joint_terms"])
            missing = _counter_difference(target, joint)
            extra = _counter_difference(joint, target)
            candidate["target_audit"] = {
                "exact_match": not missing and not extra,
                "missing_terms": canonical_terms(missing),
                "extra_terms": canonical_terms(extra),
                "target_status": (
                    "published_or_cyclic_record" if n <= 4 else
                    "reported_direct_computation_not_independently_recomputed"
                ),
                "comparison_is_finite_not_general_proof": True,
            }
    return audited


def _json_bytes(payload: dict) -> bytes:
    return (json.dumps(payload, ensure_ascii=False, sort_keys=True, indent=2) + "\n").encode()


def build_analysis(max_n: int = 5, formula_max_n: int = 30,
                   polynomials: str | Path = DEFAULT_POLYNOMIALS) -> dict:
    require(type(max_n) is int and 1 <= max_n <= 6, max_n)
    require(type(formula_max_n) is int and formula_max_n >= max_n, formula_max_n)
    # Target-independent construction is deliberately completed first.
    candidates = build_candidate_records(max_n)
    folded_zeta = build_folded_zeta_records(max_n, formula_max_n)
    endpoint_certificates = [
        endpoint_obstruction_certificate(n) for n in range(1, formula_max_n + 1)
    ]
    # Stored coefficients enter only this explicitly separated audit stage.
    targets = research.load_targets(Path(polynomials))
    audited = audit_against_targets(candidates, targets)
    exact_matches = [
        {"n": order["n"], "name": candidate["name"]}
        for order in audited["orders"] for candidate in order["candidates"]
        if candidate["target_audit"]["exact_match"]
    ]
    require(exact_matches == [{"n": 1, "name": "rowmotion_power_1"}], exact_matches)
    for order in audited["orders"]:
        if order["n"] >= 2:
            require(all(not candidate["target_audit"]["exact_match"]
                        for candidate in order["candidates"]), order["n"])
    for order in folded_zeta["orders"]:
        for record in order["types"]:
            require(record["is_global_bijection"] == (order["n"] == 1), record)
    return {
        "metadata": {
            "witness_kind": "global-bijection-area-audit",
            "round": 93,
            "max_n": max_n,
            "formula_max_n": formula_max_n,
            "construction_reads_target_coefficients": False,
            "target_comparison_is_separate": True,
            "target_file_read_by_final_comparison_only": True,
            "target_scope": "orders 1 through max_n only",
            "target_provenance_note": (
                "n<=4 published/cyclic records; n>=5 reported direct computation "
                "without recomputation code in this repository"
            ),
            "new_chain_constructed": False,
            "natural_area_partner_constructed": False,
            "original_problem_solved": False,
        },
        "candidate_audit": audited,
        "endpoint_obstructions": endpoint_certificates,
        "folded_zeta": folded_zeta,
        "summary": {
            "candidate_count": sum(order["candidate_count"] for order in audited["orders"]),
            "exact_target_matches": exact_matches,
            "rowmotion_sole_low_order_exception": {"n": 1, "power": 1},
            "promotion_and_evacuation_pure_powers_excluded_for_all_n": True,
            "rowmotion_pure_powers_excluded_for_all_n_at_least_2": True,
            "folded_zeta_first_half_bijective_only_at_order_one_in_regression": True,
            "uniform_folded_zeta_nonbijection_for_all_n_at_least_2": True,
            "direct_area_pullback_subroute_closed": True,
            "all_bijections_or_conjugates_excluded": False,
            "all_nonarea_statistics_excluded": False,
        },
    }


def verify_witness(path: str | Path = DEFAULT_WITNESS) -> dict:
    path = Path(path)
    raw = path.read_bytes()
    saved = json.loads(raw)
    metadata = saved.get("metadata", {})
    require(metadata.get("witness_kind") == "global-bijection-area-audit", metadata)
    expected = build_analysis(
        metadata["max_n"], metadata["formula_max_n"], DEFAULT_POLYNOMIALS
    )
    require(saved == expected, "saved global-bijection audit differs from reconstruction")
    return {
        "status": "ok",
        "round": 93,
        "max_n": metadata["max_n"],
        "formula_max_n": metadata["formula_max_n"],
        "candidate_count": saved["summary"]["candidate_count"],
        "bytes": len(raw),
        "sha256": hashlib.sha256(raw).hexdigest(),
    }


def _refuse_optimized() -> None:
    if not __debug__:
        raise VerificationError("optimized Python disables assertions; run without -O")


def main(argv: list[str] | None = None) -> None:
    _refuse_optimized()
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--max-n", type=int, default=5)
    parser.add_argument("--formula-max-n", type=int, default=30)
    parser.add_argument("--polynomials", type=Path, default=DEFAULT_POLYNOMIALS)
    parser.add_argument("--output", type=Path, default=DEFAULT_WITNESS)
    parser.add_argument("--verify", action="store_true")
    parser.add_argument("--force", action="store_true")
    args = parser.parse_args(argv)
    if args.verify:
        print(json.dumps(verify_witness(args.output), ensure_ascii=False, sort_keys=True))
        return
    require(not args.output.exists() or args.force,
            f"refusing to overwrite {args.output}; use --force")
    payload = build_analysis(args.max_n, args.formula_max_n, args.polynomials)
    args.output.parent.mkdir(parents=True, exist_ok=True)
    args.output.write_bytes(_json_bytes(payload))
    print(json.dumps({"status": "written", "output": str(args.output),
                      "bytes": args.output.stat().st_size}, ensure_ascii=False))


if __name__ == "__main__":
    main()
