#!/usr/bin/env python3
"""Round 166: two-diagonal area ranks and their affine obstruction.

Each north step contributes its distance to the nearer of y=x and
x+y=2n.  Splitting at the nth north step gives lower/upper area ranks.
Every valley cover raises exactly one rank by one, and every terminal
cover raises the upper rank by one.  Sharp fixed-layer bounds follow from
the numbers b_i of east steps before successive north steps.

Only after this target-independent construction, an isolated audit studies
real affine combinations of the two ranks and k=#N-n.  Three necessary
endpoint values leave one parameter lambda.  Order-two joint symmetry
uniquely selects lambda=1; an arbitrary-order high/low area count excludes
that survivor for every n>=3.  No saved target file or solver is used.
"""
from __future__ import annotations

import argparse
import hashlib
import json
import math
import sys
from collections import Counter
from fractions import Fraction
from pathlib import Path

from typeb.core import research

ROOT = Path(__file__).resolve().parents[3]
DEFAULT_WITNESS = ROOT / "见证" / "运输" / "dual-diagonal-area-rank.json"
EXHAUSTIVE_MAX_ORDER = 8
FORMULA_MAX_ORDER = 50


class VerificationError(ValueError):
    """A rank, cover, formula, isolated audit, or witness check failed."""


def require(condition: bool, message: object) -> None:
    if not condition:
        raise VerificationError(message)


def canonical_bytes(value: object) -> bytes:
    return (json.dumps(value, ensure_ascii=False, sort_keys=True,
                       separators=(",", ":")) + "\n").encode("utf-8")


def digest_update(digest: "hashlib._Hash", value: object) -> None:
    digest.update(json.dumps(value, sort_keys=True, separators=(",", ":")).encode())
    digest.update(b"\n")


def comb(n: int, k: int) -> int:
    return math.comb(n, k) if 0 <= k <= n else 0


def validate_word(n: int, word: str) -> None:
    require(type(n) is int and n >= 1, n)
    require(type(word) is str and len(word) == 2 * n, (n, word))
    require(set(word) <= {"N", "E"}, word)
    height = 0
    for step in word:
        height += 1 if step == "N" else -1
        require(height >= 0, (n, word))
    require(height >= 0 and height % 2 == 0, (n, word))


def raw_data(n: int, word: str) -> dict:
    """Direct definition replay, independent of the b_i formulas."""
    validate_word(n, word)
    x = y = 0
    area_vector = []
    boundaries = []
    east_before_north = []
    for step in word:
        if step == "N":
            lower_distance = y - x
            upper_distance = 2 * n - x - y
            require(lower_distance >= 0 and upper_distance >= 0,
                    (n, word, x, y))
            require(min(lower_distance, upper_distance) ==
                    (y if y < n else 2 * n - y) - x, (n, word, x, y))
            area_vector.append(min(lower_distance, upper_distance))
            boundaries.append("lower" if y < n else "upper")
            east_before_north.append(x)
            y += 1
        else:
            x += 1
    require(boundaries == ["lower"] * min(n, len(boundaries)) +
            ["upper"] * max(0, len(boundaries) - n), (n, word, boundaries))
    lower = sum(area_vector[:n])
    upper = sum(area_vector[n:])
    k = len(area_vector) - n
    require(0 <= k <= n, (n, word, k))
    require(tuple(area_vector) == research.area_word(word), (n, word))
    return {
        "word": word,
        "order": n,
        "k": k,
        "lower_area": lower,
        "upper_area": upper,
        "area": lower + upper,
        "area_vector": area_vector,
        "boundary_labels": "".join("L" if b == "lower" else "U"
                                      for b in boundaries),
        "east_before_north": east_before_north,
    }


def coordinate_bounds(n: int, k: int) -> tuple[int, int, int, int]:
    require(type(n) is int and n >= 1 and type(k) is int and 0 <= k <= n,
            (n, k))
    return comb(k, 2), comb(n, 2), comb(k + 1, 2), k * (2 * n - k + 1) // 2


def lower_statistic(n: int, word: str) -> int:
    row = raw_data(n, word)
    return n * n - 2 * row["lower_area"] - row["k"]


def upper_statistic(n: int, word: str) -> int:
    row = raw_data(n, word)
    return n * n - 2 * row["upper_area"] + row["k"]


def affine_statistic(n: int, word: str, lam: Fraction) -> Fraction:
    row = raw_data(n, word)
    return (n * n - 2 * lam * row["lower_area"]
            - 2 * (1 - lam) * row["upper_area"]
            + (1 - 2 * lam) * row["k"])


def check_path_record(n: int, word: str) -> dict:
    row = raw_data(n, word)
    k = row["k"]
    b = row["east_before_north"]
    lower_formula = comb(n, 2) - sum(b[:n])
    upper_formula = k * (2 * n - k + 1) // 2 - sum(b[n:])
    require((row["lower_area"], row["upper_area"]) ==
            (lower_formula, upper_formula), (n, word, row))
    require(row["area"] == research.area(word), (n, word))
    lo_l, hi_l, lo_u, hi_u = coordinate_bounds(n, k)
    require(lo_l <= row["lower_area"] <= hi_l, (n, word, "lower bound"))
    require(lo_u <= row["upper_area"] <= hi_u, (n, word, "upper bound"))
    row["lower_from_b_formula"] = lower_formula
    row["upper_from_b_formula"] = upper_formula
    row["lower_statistic"] = n * n - 2 * row["lower_area"] - k
    row["upper_statistic"] = n * n - 2 * row["upper_area"] + k
    row["coarea"] = n * n - row["area"]
    require(row["lower_statistic"] >= n - k >= 0, (n, word, "s_low"))
    require(row["upper_statistic"] >= (n - k) ** 2, (n, word, "s_up"))
    return row


def layer_words(n: int, k: int) -> tuple[str, str]:
    q = n - k
    return (NE_WORD * q + "N" * (2 * k),
            "N" * (n + k) + "E" * q)


NE_WORD = "NE"


def area_one_words(n: int) -> list[str]:
    require(type(n) is int and n >= 2, n)
    regular = [NE_WORD * j + "NNEE" + NE_WORD * (n - j - 2)
               for j in range(n - 1)]
    return regular + [NE_WORD * (n - 1) + "NN"]


def endpoint_words(n: int) -> dict[str, str]:
    require(type(n) is int and n >= 2, n)
    return {
        "zero": NE_WORD * n,
        "full": "N" * (2 * n),
        "high": "N" * (2 * n - 1) + "E",
        "second_high": "N" * (2 * n - 2) + "EN",
        "w1": "NN" + "EN" * (n - 1),
    }


def cover_law(n: int, word: str) -> list[dict]:
    source = check_path_record(n, word)
    records = []
    for position in range(2 * n - 1):
        if word[position:position + 2] != "EN":
            continue
        cover = word[:position] + "NE" + word[position + 2:]
        target = check_path_record(n, cover)
        north_rank = word[:position + 2].count("N")
        kind = "valley_lower" if north_rank <= n else "valley_upper"
        delta = (target["k"] - source["k"],
                 target["lower_area"] - source["lower_area"],
                 target["upper_area"] - source["upper_area"])
        expected = (0, 1, 0) if kind == "valley_lower" else (0, 0, 1)
        require(delta == expected, (n, word, position, delta, expected))
        records.append({"source": word, "cover": cover, "kind": kind,
                        "position": position, "north_rank": north_rank,
                        "delta_k_lower_upper": list(delta)})
    if word.endswith("E"):
        cover = word[:-1] + "N"
        target = check_path_record(n, cover)
        delta = (target["k"] - source["k"],
                 target["lower_area"] - source["lower_area"],
                 target["upper_area"] - source["upper_area"])
        require(delta == (1, 0, 1), (n, word, "terminal", delta))
        records.append({"source": word, "cover": cover, "kind": "terminal",
                        "position": 2 * n - 1, "north_rank": len(source["area_vector"]) + 1,
                        "delta_k_lower_upper": list(delta)})
    return records


def closed_form_certificate(n: int) -> dict:
    words = endpoint_words(n)
    rows = {name: check_path_record(n, word) for name, word in words.items()}
    a = comb(n, 2)
    b = comb(n + 1, 2)
    expected = {
        "zero": (0, 0, 0, 0),
        "full": (n, a, b, n * n),
        "high": (n - 1, a, b - 1, n * n - 1),
        "second_high": (n - 1, a, b - 2, n * n - 2),
        "w1": (1, n - 1, 1, n),
    }
    for name, row in rows.items():
        actual = (row["k"], row["lower_area"], row["upper_area"], row["area"])
        require(actual == expected[name], (n, name, actual, expected[name]))
    expected_statistics = {
        "zero": (n * n, n * n, n * n),
        "full": (0, 0, 0),
        "high": (1, 1, 1),
        "second_high": (1, 3, 2),
        "w1": ((n - 1) ** 2, n * n - 1, n * n - n),
    }
    for name, row in rows.items():
        actual = (row["lower_statistic"], row["upper_statistic"], row["coarea"])
        require(actual == expected_statistics[name], (n, name, actual))
    for lam in (Fraction(0), Fraction(1, 2), Fraction(1)):
        for name in ("zero", "full", "high"):
            required = {"zero": n * n, "full": 0, "high": 1}[name]
            require(affine_statistic(n, words[name], lam) == required,
                    (n, lam, name))
        require(affine_statistic(n, words["w1"], lam) ==
                n * n - 1 - 2 * lam * (n - 1), (n, lam, "w1"))
    one_rows = [check_path_record(n, word) for word in area_one_words(n)]
    require(len({row["word"] for row in one_rows}) == n, n)
    require(all(row["area"] == 1 for row in one_rows), n)
    require(all((row["k"], row["lower_area"], row["upper_area"]) == (0, 1, 0)
                for row in one_rows[:-1]), n)
    require((one_rows[-1]["k"], one_rows[-1]["lower_area"],
             one_rows[-1]["upper_area"]) == (1, 0, 1), n)
    require(all(row["lower_statistic"] == n * n - 2 for row in one_rows[:-1]), n)
    require(one_rows[-1]["lower_statistic"] == n * n - 1, n)
    for k in range(n + 1):
        low_word, high_word = layer_words(n, k)
        low = check_path_record(n, low_word)
        high = check_path_record(n, high_word)
        lo_l, hi_l, lo_u, hi_u = coordinate_bounds(n, k)
        require((low["lower_area"], low["upper_area"], low["area"]) ==
                (lo_l, lo_u, k * k), (n, k, "minimum"))
        require((high["lower_area"], high["upper_area"], high["area"]) ==
                (hi_l, hi_u, n * n - comb(n - k + 1, 2)), (n, k, "maximum"))
    compact = {}
    for name, row in rows.items():
        compact[name] = {key: row[key] for key in
                         ("word", "k", "lower_area", "upper_area", "area",
                          "lower_statistic", "upper_statistic", "coarea")}
    return {
        "order": n,
        "endpoints_and_separation": compact,
        "area_one": {
            "total_paths": len(one_rows),
            "regular_paths": len(one_rows) - 1,
            "regular_coordinates_k_lower_upper": [0, 1, 0],
            "terminal_coordinates_k_lower_upper": [1, 0, 1],
            "regular_s_low": n * n - 2,
            "terminal_s_low": n * n - 1,
        },
        "fixed_layers_checked": n + 1,
        "layer_maximum_area_formula": "n^2-binom(n-k+1,2)",
        "w1_affine_formula": "s_lambda(W_n,1)=n^2-1-2*lambda*(n-1)",
    }


def verify_order(n: int) -> dict:
    path_digest = hashlib.sha256()
    cover_digest = hashlib.sha256()
    cover_counts = Counter()
    high_cell = low_cell = high_area_paths = 0
    layer_checks = 0
    for word in research.enumerate_paths(n):
        row = check_path_record(n, word)
        digest_update(path_digest, row)
        for edge in cover_law(n, word):
            digest_update(cover_digest, edge)
            cover_counts[edge["kind"]] += 1
        if n >= 2:
            high_area_paths += row["area"] == n * n - 2
            high_cell += (row["area"] == n * n - 2 and
                          row["lower_statistic"] == 1)
            low_cell += (row["area"] == 1 and
                         row["lower_statistic"] == n * n - 2)
    for k in range(n + 1):
        for word in layer_words(n, k):
            check_path_record(n, word)
            layer_checks += 1
    if n >= 2:
        require((high_area_paths, high_cell, low_cell) == (1, 1, n - 1),
                (n, high_area_paths, high_cell, low_cell))
        if n >= 3:
            require(high_cell != low_cell, (n, high_cell, low_cell))
    return {
        "order": n,
        "paths_checked": math.comb(2 * n, n),
        "coordinate_formula_checks": math.comb(2 * n, n),
        "coordinate_bound_checks": 2 * math.comb(2 * n, n),
        "nonnegative_statistic_checks": 2 * math.comb(2 * n, n),
        "fixed_layer_endpoint_words_checked": layer_checks,
        "cover_edges_checked": sum(cover_counts.values()),
        "valley_lower_edges": cover_counts["valley_lower"],
        "valley_upper_edges": cover_counts["valley_upper"],
        "terminal_edges": cover_counts["terminal"],
        "near_top_area_paths": high_area_paths if n >= 2 else None,
        "high_cell_area_n2_minus_2_s_low_1": high_cell if n >= 2 else None,
        "transposed_cell_area_1_s_low_n2_minus_2": low_cell if n >= 2 else None,
        "path_records_sha256": path_digest.hexdigest(),
        "cover_records_sha256": cover_digest.hexdigest(),
    }


def order_two_symmetry_audit() -> dict:
    words = endpoint_words(2)
    ordered = [words["zero"], words["full"], words["high"], words["w1"],
               "NNEE", "NENN"]
    require(ordered == ["NENE", "NNNN", "NNNE", "NNEN", "NNEE", "NENN"],
            ordered)
    rows = [check_path_record(2, word) for word in ordered]
    expected_pairs = [(0, 4), (4, 0), (3, 1), (2, 1), (1, 2), (1, 3)]
    actual_pairs = [(row["area"], row["lower_statistic"]) for row in rows]
    require(actual_pairs == expected_pairs, actual_pairs)
    for lam, symmetric in ((Fraction(0), False), (Fraction(1, 2), False),
                           (Fraction(1), True)):
        counts = Counter((row["area"], affine_statistic(2, row["word"], lam))
                         for row in rows)
        actual = all(counts[key] == counts[(key[1], key[0])] for key in counts)
        require(actual == symmetric, (lam, counts))
    return {
        "audit_phase": "post-construction isolated necessary-symmetry audit",
        "saved_target_file_read": False,
        "words": ordered,
        "affine_pairs": [
            "(0,4)", "(4,0)", "(3,1)", "(2,3-2*lambda)",
            "(1,4-2*lambda)", "(1,3)"
        ],
        "s_low_pairs": [list(pair) for pair in actual_pairs],
        "residual_pairs_after_removing_symmetric_base": [
            "X=(2,3-2*lambda)", "Y=(1,4-2*lambda)"
        ],
        "transpose_match_equations": "X^T=Y iff 3-2*lambda=1 and 2=4-2*lambda",
        "unique_solution": "lambda=1",
        "why_not_two_separate_fixed_points": (
            "X fixed requires lambda=1/2; Y fixed requires lambda=3/2"
        ),
        "sample_checks_not_used_as_proof": [0, "1/2", 1],
        "unique_order_two_symmetric_member": "s_low=n^2-2*A_--k",
    }


def order_three_real_affine_obstruction() -> dict:
    """Close the quantifier gap when lambda is allowed to depend on n.

    This standalone certificate is intentionally outside the frozen witness
    object.  The original witness remains byte-for-byte unchanged; the formal
    theorem carries the five-path proof and this function replays it.
    """
    constant_word = "NENNNN"
    constant = check_path_record(3, constant_word)
    require((constant["area"], constant["lower_statistic"],
             constant["upper_statistic"]) == (4, 5, 5), constant)
    area_five = [word for word in research.enumerate_paths(3)
                 if research.area(word) == 5]
    require(area_five == ["NNNENE", "NNENNN"], area_five)
    require([affine_statistic(3, word, Fraction(0)) for word in area_five]
            == [Fraction(6), Fraction(5)], area_five)
    require([affine_statistic(3, word, Fraction(1)) -
             affine_statistic(3, word, Fraction(0)) for word in area_five]
            == [Fraction(-4), Fraction(-2)], area_five)
    # Either area-five second exponent equals 4 only at lambda=1/2.
    half = Fraction(1, 2)
    left = [word for word in research.enumerate_paths(3)
            if research.area(word) == 4
            and affine_statistic(3, word, half) == 5]
    right = [word for word in research.enumerate_paths(3)
             if research.area(word) == 5
             and affine_statistic(3, word, half) == 4]
    require(left == ["NNNEEN", "NNENNE", "NENNNN"], left)
    require(right == area_five, right)
    require((len(left), len(right)) == (3, 2), (left, right))
    return {
        "order": 3,
        "constant_pair": {"word": constant_word, "area": 4, "s_lambda": 5},
        "area_five_words": area_five,
        "area_five_second_exponents": ["6-4*lambda", "5-2*lambda"],
        "transpose_requires": "at least one area-five exponent equals 4",
        "forced_parameter": "1/2",
        "at_forced_parameter": {
            "area_4_s_5_words": left, "area_4_s_5_multiplicity": len(left),
            "area_5_s_4_words": right, "area_5_s_4_multiplicity": len(right),
        },
        "conclusion": (
            "No real lambda gives order-three joint symmetry. This excludes "
            "the global class even when every order has an independent lambda_n."),
        "saved_target_file_read": False,
    }


def isolated_audit() -> dict:
    return {
        "audit_phase": "post-construction isolated necessary-endpoint and symmetry audit",
        "saved_target_file_read": False,
        "class": "c_n+alpha_n*A_-+beta_n*A_++gamma_n*k with real coefficients",
        "necessary_endpoint_values": {
            "Z_n=(NE)^n": "n^2", "F_n=N^(2n)": "0",
            "H_n=N^(2n-1)E": "1 for n>=2"
        },
        "endpoint_equations": [
            "c_n=n^2", "beta_n+gamma_n=-1",
            "alpha_n+beta_n=-2 for n>=2"
        ],
        "parametrization": (
            "lambda=(beta_n+2)/2; s_lambda=n^2-2*lambda*A_-"
            "-2*(1-lambda)*A_++(1-2*lambda)*k"
        ),
        "convex_form": "s_lambda=lambda*s_low+(1-lambda)*s_up",
        "nonnegative_members": {
            "interval": "0<=lambda<=1",
            "s_low_lower_bound": "n-k>=0",
            "s_up_lower_bound": "(n-k)^2>=0",
            "note": "nonnegativity and endpoints are not partner evidence"
        },
        "order_two": order_two_symmetry_audit(),
        "survivor_arbitrary_order_obstruction": {
            "member": "s_low",
            "high_cell": {
                "path": "P_n=N^(2n-2)EN", "area": "n^2-2",
                "s_low": 1, "multiplicity": 1,
                "uniqueness_reason": (
                    "layer maximum is n^2-binom(n-k+1,2); only k=n-1 can "
                    "reach n^2-2 below the full layer, and its one-E second "
                    "maximum is unique"
                )
            },
            "transposed_low_cell": {
                "area": 1, "s_low": "n^2-2", "multiplicity": "n-1",
                "paths": "A_{n,j}=(NE)^j N^2E^2 (NE)^(n-j-2), 0<=j<=n-2",
                "excluded_terminal_path": "B_n=(NE)^(n-1)N^2 has s_low=n^2-1"
            },
            "symmetry_requires": "1=n-1",
            "fails_exactly_for": "every n>=3",
            "order_two_boundary": "1=n-1 holds at n=2"
        },
        "conclusion": (
            "No member of the stated real affine class can be a correct area "
            "partner: lambda!=1 already fails order-two joint symmetry, while "
            "lambda=1 fails the required transposed multiplicities for every n>=3."
        ),
        "does_not_exclude": [
            "nonlinear or nonseparable functions of A_-,A_+,k",
            "other boundary weights, position weights, or nonlocal statistics",
            "general direct-path mechanisms outside this real affine class"
        ],
        "partner_candidates_constructed": 0,
    }


def build_analysis() -> dict:
    orders = [verify_order(n) for n in range(1, EXHAUSTIVE_MAX_ORDER + 1)]
    formulas = [closed_form_certificate(n) for n in range(2, FORMULA_MAX_ORDER + 1)]
    examples = [check_path_record(3, word)
                for word in ("NENENE", "NNEENN", "NENNEN", "NNNNEN")]
    # Necessary endpoint and symmetry conditions enter only after construction.
    audit = isolated_audit()
    return {
        "metadata": {
            "round": 166,
            "section": 172,
            "title": "two-diagonal area ranks and affine symmetry obstruction",
            "target_file_read": False,
            "solver_used": False,
            "natural_area_partner_constructed": False,
            "individual_second_exponent_identified": False,
            "original_problem_solved": False,
            "literature_boundary": (
                "Type B path area and ordinary Dyck area/rank distributions are "
                "published background. Public searches did not locate this exact "
                "two-boundary split, two-color cover law, and affine exclusion as "
                "one formulation; this is a search boundary, not a priority claim."
            ),
        },
        "definitions": {
            "path_set": "ballot N/E words of length 2n",
            "north_step_area": "min(y-x,2*n-x-y) at the start (x,y) of an N step",
            "A_minus": "sum of the first n N-step contributions (y<n)",
            "A_plus": "sum of the remaining k N-step contributions (y>=n)",
            "k": "#N-n, so #N=n+k and #E=n-k",
            "b_i": "number of E steps before the ith N step",
            "audited_affine_class": "c_n+alpha_n*A_-+beta_n*A_++gamma_n*k",
        },
        "structural_formulas": {
            "A_minus_from_b": "binom(n,2)-sum_{i=1}^n b_i",
            "A_plus_from_b": "k*(2n-k+1)/2-sum_{i=n+1}^{n+k}b_i",
            "coordinate_bounds": (
                "binom(k,2)<=A_-<=binom(n,2); "
                "binom(k+1,2)<=A_+<=k*(2n-k+1)/2"
            ),
            "fixed_layer_minimum_word": "(NE)^(n-k)N^(2k)",
            "fixed_layer_maximum_word": "N^(n+k)E^(n-k)",
            "valley_cover": (
                "EN->NE at the ith N changes only b_i to b_i-1: "
                "A_- increases by 1 if i<=n, otherwise A_+ increases by 1"
            ),
            "terminal_cover": "PE->PN has new N rank at least n+1; (k,A_-,A_+)->(k+1,A_-,A_++1)",
        },
        "exhaustive_orders": orders,
        "closed_form_orders": formulas,
        "examples": examples,
        "isolated_audit": audit,
        "summary": {
            "exhaustive_order_range": [1, EXHAUSTIVE_MAX_ORDER],
            "paths_checked": sum(row["paths_checked"] for row in orders),
            "coordinate_formula_checks": sum(row["coordinate_formula_checks"] for row in orders),
            "cover_edges_checked": sum(row["cover_edges_checked"] for row in orders),
            "valley_lower_edges": sum(row["valley_lower_edges"] for row in orders),
            "valley_upper_edges": sum(row["valley_upper_edges"] for row in orders),
            "terminal_edges": sum(row["terminal_edges"] for row in orders),
            "closed_form_orders_checked": len(formulas),
            "fixed_layers_checked": sum(row["fixed_layers_checked"] for row in formulas),
            "order_two_symmetric_affine_members": 1,
            "whole_affine_class_survivors": 0,
            "survivor_failure_range": "every n>=3",
            "partner_candidates_constructed": 0,
        },
        "evidence_boundary": {
            "arbitrary_order_results": [
                "nearest-boundary area split and exact b_i formulas",
                "sharp fixed-layer coordinate bounds and simultaneous extremal words",
                "two-color valley law and upper-only terminal law",
                "one-real-parameter affine family from three necessary endpoints",
                "unique order-two symmetric member s_low",
                "arbitrary-order exclusion of s_low for every n>=3",
            ],
            "finite_computation": (
                "Orders 1 through 8 are exhaustive; explicit closed-form words and "
                "formulas are replayed through order 50. Neither range limits the proofs."
            ),
            "endpoint_compatibility_is_not_target_match": True,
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
        "status": "ok", "round": 166, "bytes": len(raw),
        "sha256": hashlib.sha256(raw).hexdigest(), "summary": result["summary"],
    }, ensure_ascii=False, sort_keys=True, indent=2))


if __name__ == "__main__":
    main()
