#!/usr/bin/env python3
"""Round 171: HLLL successor on the self-conjugate doubled-path locus.

The only structural question is whether the Han--Lee--Li--Loehr successor map
nu transports to actual Type-B paths through gamma(D)=double(mu(D)).  We
classify the arrows whose source and image are both self-conjugate, determine
when the original area drops by one, and test whether two such arrows compose.

No saved target polynomial is read.  The raw Type-A dinv increment is a chain
property, not a proposed Type-B area partner.  The arbitrary-order proofs are
in section 177; finite enumeration only checks their implementation.
"""
from __future__ import annotations

import argparse
import hashlib
import json
import math
import sys
from pathlib import Path
from typing import Sequence

from typeb.core import research
from typeb.rowmotion import global_strict_partition as gsp
from typeb.transport import central_dyck_cell_fold as fold


ROOT = Path(__file__).resolve().parents[3]
DEFAULT_WITNESS = ROOT / "见证" / "运输" / "self-conjugate-successor.json"
EXHAUSTIVE_MAX_ORDER = 7
FORMULA_MAX_FAMILY = 50
ENDPOINT_MAX_ORDER = 50
Partition = tuple[int, ...]


class VerificationError(ValueError):
    """A successor, doubled-diagram, path, formula, or witness check failed."""


def require(condition: bool, message: object) -> None:
    if not condition:
        raise VerificationError(message)


def canonical_bytes(value: object) -> bytes:
    return (json.dumps(value, ensure_ascii=False, sort_keys=True,
                       separators=(",", ":")) + "\n").encode("utf-8")


def validate_order(n: int) -> None:
    require(type(n) is int and n >= 1, n)


def validate_partition(gamma: Sequence[int]) -> Partition:
    return fold.validate_partition(gamma)


def conjugate(gamma: Sequence[int]) -> Partition:
    return fold.conjugate_partition(gamma)


def self_conjugate(gamma: Sequence[int]) -> bool:
    gamma = validate_partition(gamma)
    return conjugate(gamma) == gamma


def in_successor_domain(gamma: Sequence[int]) -> bool:
    gamma = validate_partition(gamma)
    return not gamma or gamma[0] <= len(gamma) + 2


def successor(gamma: Sequence[int]) -> Partition:
    """Remove the left column and prepend a row one cell longer."""
    gamma = validate_partition(gamma)
    require(in_successor_domain(gamma), ("outside successor domain", gamma))
    length = len(gamma)
    raw = (length + 1,) + tuple(row - 1 for row in gamma)
    return validate_partition(tuple(row for row in raw if row > 0))


def fits_triangle(gamma: Sequence[int], triangle_order: int) -> bool:
    """Return whether gamma is contained in Delta_triangle_order."""
    gamma = validate_partition(gamma)
    require(type(triangle_order) is int and triangle_order >= 1, triangle_order)
    return all(row <= triangle_order - 1 - i
               for i, row in enumerate(gamma))


def dinv(gamma: Sequence[int]) -> int:
    return len(fold.dinv_cells(gamma))


def deficit(gamma: Sequence[int]) -> int:
    gamma = validate_partition(gamma)
    return sum(gamma) - dinv(gamma)


def even_pair_staircase(m: int) -> Partition:
    """E_m=(2m,2m,2m-2,2m-2,...,2,2)."""
    require(type(m) is int and m >= 1, m)
    return tuple(value for value in range(2 * m, 0, -2)
                 for _ in range(2))


def odd_pair_staircase(m: int) -> Partition:
    """O_m=(2m+1,2m-1,2m-1,...,1,1)=nu(E_m)."""
    require(type(m) is int and m >= 1, m)
    return (2 * m + 1,) + tuple(
        value for value in range(2 * m - 1, 0, -2) for _ in range(2)
    )


def alternating_dyck_vector(m: int) -> tuple[int, ...]:
    require(type(m) is int and m >= 1, m)
    return (0, 1) * (m + 1)


def alternating_dinv_formula(m: int) -> int:
    """Dinv of the Dyck vector (0,1)^(m+1), in one-based pair convention."""
    require(type(m) is int and m >= 1, m)
    return 3 * m * (m + 1) // 2


def strict_source(m: int) -> Partition:
    return fold.strict_upper_partition(even_pair_staircase(m))


def strict_target(m: int) -> Partition:
    return fold.strict_upper_partition(odd_pair_staircase(m))


def expected_source_size(m: int) -> int:
    require(type(m) is int and m >= 1, m)
    return m * (m + 1) + (m + 1) // 2


def expected_target_size(m: int) -> int:
    require(type(m) is int and m >= 1, m)
    return m * (m + 1) + 1 + m // 2


def minimal_source_word(m: int) -> str:
    """The first 2m+2 letters of the periodic word (NNEE)^infinity."""
    require(type(m) is int and m >= 1, m)
    return ("NNEE" * (m + 1))[:2 * m + 2]


def empty_arrow_certificate(n: int) -> dict:
    """The empty doubled diagram arrow F_n -> H_n, with no second arrow."""
    validate_order(n)
    source_word = "N" * (2 * n)
    target_word = gsp.path_from_partition(n, (1,))
    source = fold.local_fold_coordinates(source_word)
    target = fold.local_fold_coordinates(target_word)
    gamma = tuple(source["gamma"])
    image = successor(gamma)
    require(gamma == () and image == (1,), (n, gamma, image))
    require(target["gamma"] == list(image), (n, target))
    require(source["area"] == n * n and target["area"] == n * n - 1, n)
    require(source["raw_dinv"] == 0 and target["raw_dinv"] == 1, n)
    second = successor(image)
    require(second == (2,) and not self_conjugate(second), second)
    return {
        "order": n,
        "source_word": source_word,
        "target_word": target_word,
        "gamma": [],
        "successor_gamma": [1],
        "mu": [],
        "rho": [1],
        "area": n * n,
        "successor_area": n * n - 1,
        "area_drop": 1,
        "dinv": 0,
        "successor_dinv": 1,
        "deficit": 0,
        "successor_deficit": 0,
        "second_successor_gamma": [2],
        "second_image_self_conjugate": False,
    }


def family_certificate(m: int) -> dict:
    """Replay E_m -> O_m on actual paths at the minimal order n=m+1."""
    require(type(m) is int and 1 <= m <= FORMULA_MAX_FAMILY, m)
    n = m + 1
    gamma = even_pair_staircase(m)
    image = successor(gamma)
    expected_image = odd_pair_staircase(m)
    require(image == expected_image, (m, image, expected_image))
    require(self_conjugate(gamma) and self_conjugate(image), m)
    require(fits_triangle(gamma, 2 * n) and fits_triangle(image, 2 * n), m)
    require(not fits_triangle(gamma, 2 * n - 1), m)

    mu = strict_source(m)
    rho = strict_target(m)
    require(fold.double_strict_partition(mu) == gamma, (m, mu, gamma))
    require(fold.double_strict_partition(rho) == image, (m, rho, image))
    require(len(gamma) == 2 * m and len(image) == 2 * m + 1, m)
    require(sum(gamma) == 2 * m * (m + 1), m)
    require(sum(image) == sum(gamma) + 1, m)
    require(sum(mu) == expected_source_size(m), (m, mu))
    require(sum(rho) == expected_target_size(m), (m, rho))
    require(len(mu) == 2 * ((m + 1) // 2), (m, mu))
    require(len(rho) == 1 + 2 * (m // 2), (m, rho))

    source_word = minimal_source_word(m)
    reconstructed_source = gsp.path_from_partition(n, mu)
    target_word = gsp.path_from_partition(n, rho)
    require(reconstructed_source == source_word, (m, source_word, reconstructed_source))
    source = fold.local_fold_coordinates(source_word)
    target = fold.local_fold_coordinates(target_word)
    require(source["gamma"] == list(gamma) and source["mu"] == list(mu), m)
    require(target["gamma"] == list(image) and target["mu"] == list(rho), m)
    require(source["area"] == n * n - sum(mu), (m, source))
    require(target["area"] == n * n - sum(rho), (m, target))

    vector = alternating_dyck_vector(m)
    pairs = sum(vector[i] - vector[j] in (0, 1)
                for i in range(len(vector)) for j in range(i + 1, len(vector)))
    expected_dinv = alternating_dinv_formula(m)
    require(pairs == expected_dinv, (m, pairs, expected_dinv))
    require(dinv(gamma) == expected_dinv == source["raw_dinv"], m)
    require(dinv(image) == expected_dinv + 1 == target["raw_dinv"], m)
    expected_deficit = m * (m + 1) // 2
    require(deficit(gamma) == deficit(image) == expected_deficit, m)
    area_drop = source["area"] - target["area"]
    require(area_drop == int(m % 2 == 0), (m, area_drop))
    second = successor(image)
    require(not self_conjugate(second), (m, second))
    return {
        "m": m,
        "minimal_type_b_order": n,
        "gamma": list(gamma),
        "successor_gamma": list(image),
        "mu": list(mu),
        "rho": list(rho),
        "gamma_size": sum(gamma),
        "successor_gamma_size": sum(image),
        "mu_size": sum(mu),
        "rho_size": sum(rho),
        "mu_length": len(mu),
        "rho_length": len(rho),
        "strict_size_delta": sum(rho) - sum(mu),
        "dinv": expected_dinv,
        "successor_dinv": expected_dinv + 1,
        "deficit": expected_deficit,
        "successor_deficit": expected_deficit,
        "source_word": source_word,
        "target_word": target_word,
        "area": source["area"],
        "successor_area": target["area"],
        "area_drop": area_drop,
        "area_compatible": area_drop == 1,
        "second_successor_gamma": list(second),
        "second_image_self_conjugate": False,
    }


def path_successor_record(n: int, word: str) -> dict:
    """Audit one actual path; only a self-conjugate image defines a transported arrow."""
    validate_order(n)
    source = fold.local_fold_coordinates(word)
    gamma = tuple(source["gamma"])
    mu = tuple(source["mu"])
    require(self_conjugate(gamma), (n, word, gamma))
    require(fits_triangle(gamma, 2 * n), (n, word, gamma))
    require(in_successor_domain(gamma), (n, word, gamma))
    image = successor(gamma)
    image_dinv = dinv(image)
    require(sum(image) == sum(gamma) + 1, (n, word, gamma, image))
    require(image_dinv == source["raw_dinv"] + 1, (n, word, gamma, image))
    require(deficit(image) == deficit(gamma), (n, word, gamma, image))
    record = {
        "order": n,
        "source_word": word,
        "area": source["area"],
        "gamma": list(gamma),
        "mu": list(mu),
        "successor_gamma": list(image),
        "successor_size_delta": 1,
        "dinv": source["raw_dinv"],
        "successor_dinv": image_dinv,
        "deficit": deficit(gamma),
        "successor_deficit": deficit(image),
        "successor_fits_same_triangle": fits_triangle(image, 2 * n),
        "successor_self_conjugate": self_conjugate(image),
        "transported_arrow": False,
        "area_compatible": False,
    }
    if not record["successor_self_conjugate"]:
        return record

    # Section 177 proves that this exhaustive-looking branch is in fact exact:
    # only the empty diagram and E_m can occur here.
    require(record["successor_fits_same_triangle"], (n, word, gamma, image))
    rho = fold.strict_upper_partition(image)
    require(fold.double_strict_partition(rho) == image, (n, word, rho, image))
    target_word = gsp.path_from_partition(n, rho)
    target = fold.local_fold_coordinates(target_word)
    require(target["gamma"] == list(image) and target["mu"] == list(rho), n)
    area_drop = source["area"] - target["area"]
    second = successor(image)
    require(not self_conjugate(second), (n, word, gamma, image, second))
    if gamma == ():
        family = "empty"
        m = 0
        require(area_drop == 1, (n, word, area_drop))
    else:
        require(len(gamma) % 2 == 0, (n, word, gamma))
        m = len(gamma) // 2
        require(1 <= m <= n - 1, (n, word, gamma, m))
        require(gamma == even_pair_staircase(m), (n, word, gamma, m))
        require(image == odd_pair_staircase(m), (n, word, image, m))
        require(mu == strict_source(m) and rho == strict_target(m), (n, word, m))
        require(area_drop == int(m % 2 == 0), (n, word, m, area_drop))
        family = "even_pair_staircase"
    record.update({
        "transported_arrow": True,
        "family": family,
        "m": m,
        "rho": list(rho),
        "target_word": target_word,
        "successor_area": target["area"],
        "area_drop": area_drop,
        "area_compatible": area_drop == 1,
        "strict_size_delta": sum(rho) - sum(mu),
        "second_successor_gamma": list(second),
        "second_image_self_conjugate": False,
    })
    return record


def verify_order(n: int) -> dict:
    require(type(n) is int and 1 <= n <= EXHAUSTIVE_MAX_ORDER, n)
    records = [path_successor_record(n, word) for word in research.enumerate_paths(n)]
    transported = [row for row in records if row["transported_arrow"]]
    compatible = [row for row in transported if row["area_compatible"]]
    stationary = [row for row in transported if not row["area_compatible"]]
    require(len(records) == math.comb(2 * n, n), n)
    require(len(transported) == n, (n, len(transported)))
    require(len(compatible) == (n + 1) // 2, (n, len(compatible)))
    require(len(stationary) == n // 2, (n, len(stationary)))
    require({row["m"] for row in transported} == set(range(n)), n)
    require(all(not row["second_image_self_conjugate"] for row in transported), n)
    return {
        "order": n,
        "paths_checked": len(records),
        "successor_size_dinv_deficit_checks": len(records),
        "successor_images_in_same_triangle": sum(
            row["successor_fits_same_triangle"] for row in records),
        "self_conjugate_successor_arrows": len(transported),
        "area_decreasing_arrows": len(compatible),
        "area_stationary_arrows": len(stationary),
        "two_step_self_conjugate_chains": 0,
        "transported_records": transported,
    }


def build_analysis() -> dict:
    # All definitions and structural checks precede every interpretation.
    endpoints = [empty_arrow_certificate(n) for n in range(1, ENDPOINT_MAX_ORDER + 1)]
    families = [family_certificate(m) for m in range(1, FORMULA_MAX_FAMILY + 1)]
    orders = [verify_order(n) for n in range(1, EXHAUSTIVE_MAX_ORDER + 1)]
    order_two = [path_successor_record(2, word) for word in research.enumerate_paths(2)]
    return {
        "metadata": {
            "round": 171,
            "section": 177,
            "title": "Self-conjugate HLLL successor transport and the no-two-step-chain obstruction",
            "target_file_read": False,
            "saved_target_compared": False,
            "solver_used": False,
            "central_closure_and_doubled_coordinate_used": True,
            "successor_dinv_proposed_as_partner": False,
            "natural_area_partner_constructed": False,
            "individual_second_exponent_identified": False,
            "original_problem_solved": False,
            "literature_boundary": (
                "The successor definition and its size/dinv/deficit properties explicitly "
                "reproduce Han--Lee--Li--Loehr, arXiv:2003.03896, section 2.3. Their "
                "general global-chain decomposition remains a conjecture; their deficit "
                "at most 11 theorem is not a complete Type-A or Type-B partner theorem."
            ),
            "novelty_search": (
                "Public searches for the successor restricted to self-conjugate partitions "
                "did not detect the paired-staircase classification. This is 'not detected "
                "in public searches', not an external-priority claim."
            ),
        },
        "definitions": {
            "successor_domain": "gamma_1 <= ell(gamma)+2",
            "successor": "nu(gamma)=(ell(gamma)+1,gamma_1-1,...,gamma_ell-1), deleting zero parts",
            "dinv": "number of cells with arm-leg in {0,1}",
            "deficit": "|gamma|-dinv(gamma)",
            "type_b_coordinate": "gamma(D)=double(mu(D)); area(D)=n^2-|mu(D)|",
            "E_m": "(2m,2m,2m-2,2m-2,...,2,2)",
            "O_m": "nu(E_m)=(2m+1,2m-1,2m-1,...,1,1)",
            "transported_arrow": (
                "D and the unique path of strict_upper(nu(gamma(D))) both exist at the "
                "same order, and nu(gamma(D)) is self-conjugate"
            ),
            "area_compatible": "the transported arrow lowers the original Type-B area by exactly one",
            "two_step_chain": "two consecutive transported arrows, equivalently three actual paths",
        },
        "empty_arrow_certificates": endpoints,
        "paired_staircase_certificates": families,
        "exhaustive_orders": orders,
        "order_two_explicit_records": order_two,
        "summary": {
            "exhaustive_order_range": [1, EXHAUSTIVE_MAX_ORDER],
            "paths_checked": sum(row["paths_checked"] for row in orders),
            "successor_size_dinv_deficit_checks": sum(
                row["successor_size_dinv_deficit_checks"] for row in orders),
            "successor_images_in_same_triangle": sum(
                row["successor_images_in_same_triangle"] for row in orders),
            "self_conjugate_successor_arrows": sum(
                row["self_conjugate_successor_arrows"] for row in orders),
            "area_decreasing_arrows": sum(row["area_decreasing_arrows"] for row in orders),
            "area_stationary_arrows": sum(row["area_stationary_arrows"] for row in orders),
            "two_step_self_conjugate_chains": 0,
            "empty_arrow_formula_orders": len(endpoints),
            "paired_staircase_formula_families": len(families),
            "area_compatible_formula_families": sum(row["area_compatible"] for row in families),
            "partner_candidates_constructed": 0,
        },
        "evidence_boundary": {
            "arbitrary_order_results": [
                "on self-conjugate gamma, nu(gamma) is self-conjugate exactly for gamma=empty or E_m",
                "nu(empty)=(1) and nu(E_m)=O_m; neither image has a self-conjugate successor",
                "E_m and O_m occur on actual Type-B paths at order n exactly when n>=m+1",
                "with mu_m=strict_upper(E_m), |mu_m|=m(m+1)+ceil(m/2)",
                "with rho_m=strict_upper(O_m), |rho_m|=m(m+1)+1+floor(m/2)",
                "the E_m arrow lowers Type-B area by one exactly when m is even; odd m preserves area",
                "at fixed order n there are n transported arrows, (n+1)//2 lower area by one, and n//2 preserve area",
                "no two transported arrows compose, so direct successor transport gives no three-path chain",
                "dinv(E_m)=3m(m+1)/2 and dinv(O_m)=dinv(E_m)+1",
            ],
            "finite_computation": (
                "All 4706 actual paths through order 7 check successor size, dinv and deficit; "
                "28 transported arrows and their next images are enumerated. Empty-arrow formulas "
                "are replayed through order 50 and paired staircases through m=50 at minimal order. "
                "These computations do not replace the section-177 proofs."
            ),
            "saved_target_audit": (
                "Not run: no new individual second exponent or partner statistic is proposed. "
                "Saved target coefficients are not an input to this witness or its tests."
            ),
            "does_not_exclude": [
                "other HLLL local-chain operations or non-successor links",
                "a modified map not equal to the fixed successor studied here",
                "nonlocal Type-B chain constructions or a natural area partner",
                "the general Type-A global-chain conjecture",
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
        "status": "ok", "round": 171, "bytes": len(raw),
        "sha256": hashlib.sha256(raw).hexdigest(), "summary": result["summary"],
    }, ensure_ascii=False, sort_keys=True, indent=2))


if __name__ == "__main__":
    main()
