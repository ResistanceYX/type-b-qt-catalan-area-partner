#!/usr/bin/env python3
"""Independent standard-library replay of the round-166 public witness.

No project module is imported, no saved target is read, no solver is called,
and no file is written.  All binary words are generated independently by
itertools.product rather than by the project's path generator.
"""
from __future__ import annotations

import hashlib
import itertools
import json
import math
from collections import Counter
from fractions import Fraction
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
WITNESS = ROOT / "见证" / "运输" / "dual-diagonal-area-rank.json"
MAX_ORDER = 8
FORMULA_ORDER = 50
NE_WORD = "NE"


def require(condition: bool, message: object) -> None:
    if not condition:
        raise ValueError(message)


def canonical(value: object) -> bytes:
    return (json.dumps(value, ensure_ascii=False, sort_keys=True,
                       separators=(",", ":")) + "\n").encode("utf-8")


def update(digest: "hashlib._Hash", value: object) -> None:
    digest.update(json.dumps(value, sort_keys=True, separators=(",", ":")).encode())
    digest.update(b"\n")


def comb(n: int, k: int) -> int:
    return math.comb(n, k) if 0 <= k <= n else 0


def paths(n: int) -> list[str]:
    answer = []
    for letters in itertools.product(("N", "E"), repeat=2 * n):
        height = 0
        legal = True
        for letter in letters:
            height += 1 if letter == "N" else -1
            if height < 0:
                legal = False
                break
        if legal and height >= 0 and height % 2 == 0:
            answer.append("".join(letters))
    require(len(answer) == math.comb(2 * n, n), n)
    return answer


def valid(n: int, word: str) -> None:
    require(type(word) is str and len(word) == 2 * n and set(word) <= {"N", "E"},
            (n, word))
    level = 0
    for letter in word:
        level += 1 if letter == "N" else -1
        require(level >= 0, (n, word))
    require(level >= 0 and level % 2 == 0, (n, word))


def raw(n: int, word: str) -> dict:
    valid(n, word)
    # Independent definition: locate each N by its character position, then
    # count preceding E characters directly instead of carrying project state.
    north_positions = [i for i, letter in enumerate(word) if letter == "N"]
    vector = []
    before = []
    for i, position in enumerate(north_positions):
        x = word[:position].count("E")
        y = i
        d = y - x
        a = 2 * n - x - y
        require(d >= 0 and a >= 0, (n, word, position))
        vector.append(min(d, a))
        before.append(x)
    count = len(vector)
    k = count - n
    require(0 <= k <= n, (n, word))
    lower = sum(vector[:n])
    upper = sum(vector[n:])
    return {
        "word": word,
        "order": n,
        "k": k,
        "lower_area": lower,
        "upper_area": upper,
        "area": lower + upper,
        "area_vector": vector,
        "boundary_labels": "L" * min(n, count) + "U" * max(0, count - n),
        "east_before_north": before,
    }


def bounds(n: int, k: int) -> tuple[int, int, int, int]:
    return comb(k, 2), comb(n, 2), comb(k + 1, 2), k * (2 * n - k + 1) // 2


def checked(n: int, word: str) -> dict:
    row = raw(n, word)
    k = row["k"]
    b = row["east_before_north"]
    lower_formula = comb(n, 2) - sum(b[:n])
    upper_formula = k * (2 * n - k + 1) // 2 - sum(b[n:])
    require((row["lower_area"], row["upper_area"]) ==
            (lower_formula, upper_formula), (n, word))
    lo_l, hi_l, lo_u, hi_u = bounds(n, k)
    require(lo_l <= row["lower_area"] <= hi_l, (n, word))
    require(lo_u <= row["upper_area"] <= hi_u, (n, word))
    row["lower_from_b_formula"] = lower_formula
    row["upper_from_b_formula"] = upper_formula
    row["lower_statistic"] = n * n - 2 * row["lower_area"] - k
    row["upper_statistic"] = n * n - 2 * row["upper_area"] + k
    row["coarea"] = n * n - row["area"]
    require(row["lower_statistic"] >= n - k >= 0, (n, word))
    require(row["upper_statistic"] >= (n - k) ** 2, (n, word))
    return row


def affine(n: int, word: str, lam: Fraction) -> Fraction:
    row = raw(n, word)
    return (n * n - 2 * lam * row["lower_area"]
            - 2 * (1 - lam) * row["upper_area"] + (1 - 2 * lam) * row["k"])


def layer_words(n: int, k: int) -> tuple[str, str]:
    q = n - k
    return NE_WORD * q + "N" * (2 * k), "N" * (n + k) + "E" * q


def area_one(n: int) -> list[str]:
    return ([NE_WORD * j + "NNEE" + NE_WORD * (n - j - 2)
             for j in range(n - 1)] + [NE_WORD * (n - 1) + "NN"])


def special(n: int) -> dict[str, str]:
    return {
        "zero": NE_WORD * n,
        "full": "N" * (2 * n),
        "high": "N" * (2 * n - 1) + "E",
        "second_high": "N" * (2 * n - 2) + "EN",
        "w1": "NN" + "EN" * (n - 1),
    }


def covers(n: int, word: str) -> list[dict]:
    source = checked(n, word)
    result = []
    for p in range(2 * n - 1):
        if word[p:p + 2] != "EN":
            continue
        image = word[:p] + "NE" + word[p + 2:]
        target = checked(n, image)
        rank = word[:p + 2].count("N")
        kind = "valley_lower" if rank <= n else "valley_upper"
        delta = (target["k"] - source["k"],
                 target["lower_area"] - source["lower_area"],
                 target["upper_area"] - source["upper_area"])
        require(delta == ((0, 1, 0) if kind == "valley_lower" else (0, 0, 1)),
                (n, word, p))
        result.append({"source": word, "cover": image, "kind": kind,
                       "position": p, "north_rank": rank,
                       "delta_k_lower_upper": list(delta)})
    if word.endswith("E"):
        image = word[:-1] + "N"
        target = checked(n, image)
        delta = (target["k"] - source["k"],
                 target["lower_area"] - source["lower_area"],
                 target["upper_area"] - source["upper_area"])
        require(delta == (1, 0, 1), (n, word, "terminal"))
        result.append({"source": word, "cover": image, "kind": "terminal",
                       "position": 2 * n - 1, "north_rank": len(source["area_vector"]) + 1,
                       "delta_k_lower_upper": list(delta)})
    return result


def formula(n: int) -> dict:
    words = special(n)
    rows = {name: checked(n, word) for name, word in words.items()}
    a, b = comb(n, 2), comb(n + 1, 2)
    expected = {
        "zero": (0, 0, 0, 0), "full": (n, a, b, n * n),
        "high": (n - 1, a, b - 1, n * n - 1),
        "second_high": (n - 1, a, b - 2, n * n - 2),
        "w1": (1, n - 1, 1, n),
    }
    stats = {
        "zero": (n * n, n * n, n * n), "full": (0, 0, 0),
        "high": (1, 1, 1), "second_high": (1, 3, 2),
        "w1": ((n - 1) ** 2, n * n - 1, n * n - n),
    }
    for name, row in rows.items():
        require((row["k"], row["lower_area"], row["upper_area"], row["area"])
                == expected[name], (n, name))
        require((row["lower_statistic"], row["upper_statistic"], row["coarea"])
                == stats[name], (n, name))
    for lam in (Fraction(0), Fraction(1, 2), Fraction(1)):
        for name, value in (("zero", n * n), ("full", 0), ("high", 1)):
            require(affine(n, words[name], lam) == value, (n, lam, name))
        require(affine(n, words["w1"], lam) ==
                n * n - 1 - 2 * lam * (n - 1), (n, lam))
    one = [checked(n, word) for word in area_one(n)]
    require(len({row["word"] for row in one}) == n, n)
    require(all(row["area"] == 1 for row in one), n)
    require(all((r["k"], r["lower_area"], r["upper_area"]) == (0, 1, 0)
                for r in one[:-1]), n)
    require((one[-1]["k"], one[-1]["lower_area"], one[-1]["upper_area"])
            == (1, 0, 1), n)
    require(all(r["lower_statistic"] == n * n - 2 for r in one[:-1]), n)
    require(one[-1]["lower_statistic"] == n * n - 1, n)
    for k in range(n + 1):
        lo_word, hi_word = layer_words(n, k)
        lo, hi = checked(n, lo_word), checked(n, hi_word)
        ll, lh, ul, uh = bounds(n, k)
        require((lo["lower_area"], lo["upper_area"], lo["area"]) ==
                (ll, ul, k * k), (n, k))
        require((hi["lower_area"], hi["upper_area"], hi["area"]) ==
                (lh, uh, n * n - comb(n - k + 1, 2)), (n, k))
    compact = {name: {key: row[key] for key in
                      ("word", "k", "lower_area", "upper_area", "area",
                       "lower_statistic", "upper_statistic", "coarea")}
               for name, row in rows.items()}
    return {
        "order": n,
        "endpoints_and_separation": compact,
        "area_one": {
            "total_paths": len(one), "regular_paths": len(one) - 1,
            "regular_coordinates_k_lower_upper": [0, 1, 0],
            "terminal_coordinates_k_lower_upper": [1, 0, 1],
            "regular_s_low": n * n - 2, "terminal_s_low": n * n - 1,
        },
        "fixed_layers_checked": n + 1,
        "layer_maximum_area_formula": "n^2-binom(n-k+1,2)",
        "w1_affine_formula": "s_lambda(W_n,1)=n^2-1-2*lambda*(n-1)",
    }


def exhaustive(n: int) -> dict:
    pd = hashlib.sha256()
    cd = hashlib.sha256()
    counts = Counter()
    high = low = high_total = 0
    layers = 0
    words = paths(n)
    for word in words:
        row = checked(n, word)
        update(pd, row)
        for edge in covers(n, word):
            update(cd, edge)
            counts[edge["kind"]] += 1
        if n >= 2:
            high_total += row["area"] == n * n - 2
            high += row["area"] == n * n - 2 and row["lower_statistic"] == 1
            low += row["area"] == 1 and row["lower_statistic"] == n * n - 2
    for k in range(n + 1):
        for word in layer_words(n, k):
            checked(n, word)
            layers += 1
    if n >= 2:
        require((high_total, high, low) == (1, 1, n - 1), (n, high_total, high, low))
        if n >= 3:
            require(high != low, n)
    size = len(words)
    return {
        "order": n, "paths_checked": size,
        "coordinate_formula_checks": size, "coordinate_bound_checks": 2 * size,
        "nonnegative_statistic_checks": 2 * size,
        "fixed_layer_endpoint_words_checked": layers,
        "cover_edges_checked": sum(counts.values()),
        "valley_lower_edges": counts["valley_lower"],
        "valley_upper_edges": counts["valley_upper"],
        "terminal_edges": counts["terminal"],
        "near_top_area_paths": high_total if n >= 2 else None,
        "high_cell_area_n2_minus_2_s_low_1": high if n >= 2 else None,
        "transposed_cell_area_1_s_low_n2_minus_2": low if n >= 2 else None,
        "path_records_sha256": pd.hexdigest(), "cover_records_sha256": cd.hexdigest(),
    }


def order_two() -> dict:
    words = special(2)
    ordered = [words["zero"], words["full"], words["high"], words["w1"], "NNEE", "NENN"]
    require(ordered == ["NENE", "NNNN", "NNNE", "NNEN", "NNEE", "NENN"], ordered)
    rows = [checked(2, word) for word in ordered]
    actual = [(r["area"], r["lower_statistic"]) for r in rows]
    require(actual == [(0, 4), (4, 0), (3, 1), (2, 1), (1, 2), (1, 3)], actual)
    for lam, expected in ((Fraction(0), False), (Fraction(1, 2), False), (Fraction(1), True)):
        counts = Counter((r["area"], affine(2, r["word"], lam)) for r in rows)
        require(all(counts[key] == counts[(key[1], key[0])] for key in counts)
                == expected, lam)
    return {
        "audit_phase": "post-construction isolated necessary-symmetry audit",
        "saved_target_file_read": False, "words": ordered,
        "affine_pairs": ["(0,4)", "(4,0)", "(3,1)", "(2,3-2*lambda)",
                         "(1,4-2*lambda)", "(1,3)"],
        "s_low_pairs": [list(pair) for pair in actual],
        "residual_pairs_after_removing_symmetric_base": [
            "X=(2,3-2*lambda)", "Y=(1,4-2*lambda)"],
        "transpose_match_equations": "X^T=Y iff 3-2*lambda=1 and 2=4-2*lambda",
        "unique_solution": "lambda=1",
        "why_not_two_separate_fixed_points": (
            "X fixed requires lambda=1/2; Y fixed requires lambda=3/2"),
        "sample_checks_not_used_as_proof": [0, "1/2", 1],
        "unique_order_two_symmetric_member": "s_low=n^2-2*A_--k",
    }


def order_three_obstruction() -> dict:
    """Independent replay of the supplementary five-path proof."""
    constant = checked(3, "NENNNN")
    require((constant["area"], constant["lower_statistic"],
             constant["upper_statistic"]) == (4, 5, 5), constant)
    area_five = [word for word in paths(3) if raw(3, word)["area"] == 5]
    require(area_five == ["NNNENE", "NNENNN"], area_five)
    half = Fraction(1, 2)
    left = [word for word in paths(3) if raw(3, word)["area"] == 4
            and affine(3, word, half) == 5]
    right = [word for word in paths(3) if raw(3, word)["area"] == 5
             and affine(3, word, half) == 4]
    require(left == ["NNNEEN", "NNENNE", "NENNNN"], left)
    require(right == area_five, right)
    # At lambda=0 the area-five exponents are 6,5; their lambda-slopes
    # are respectively -4,-2, so either one equal to 4 forces lambda=1/2.
    require([affine(3, word, Fraction(0)) for word in area_five]
            == [Fraction(6), Fraction(5)], area_five)
    require([affine(3, word, Fraction(1)) -
             affine(3, word, Fraction(0)) for word in area_five]
            == [Fraction(-4), Fraction(-2)], area_five)
    return {"order": 3, "area_4_s_5_multiplicity": len(left),
            "area_5_s_4_multiplicity": len(right), "forced_parameter": "1/2"}


def audit() -> dict:
    return {
        "audit_phase": "post-construction isolated necessary-endpoint and symmetry audit",
        "saved_target_file_read": False,
        "class": "c_n+alpha_n*A_-+beta_n*A_++gamma_n*k with real coefficients",
        "necessary_endpoint_values": {
            "Z_n=(NE)^n": "n^2", "F_n=N^(2n)": "0",
            "H_n=N^(2n-1)E": "1 for n>=2"},
        "endpoint_equations": ["c_n=n^2", "beta_n+gamma_n=-1",
                               "alpha_n+beta_n=-2 for n>=2"],
        "parametrization": (
            "lambda=(beta_n+2)/2; s_lambda=n^2-2*lambda*A_-"
            "-2*(1-lambda)*A_++(1-2*lambda)*k"),
        "convex_form": "s_lambda=lambda*s_low+(1-lambda)*s_up",
        "nonnegative_members": {
            "interval": "0<=lambda<=1", "s_low_lower_bound": "n-k>=0",
            "s_up_lower_bound": "(n-k)^2>=0",
            "note": "nonnegativity and endpoints are not partner evidence"},
        "order_two": order_two(),
        "survivor_arbitrary_order_obstruction": {
            "member": "s_low",
            "high_cell": {
                "path": "P_n=N^(2n-2)EN", "area": "n^2-2", "s_low": 1,
                "multiplicity": 1,
                "uniqueness_reason": (
                    "layer maximum is n^2-binom(n-k+1,2); only k=n-1 can "
                    "reach n^2-2 below the full layer, and its one-E second "
                    "maximum is unique")},
            "transposed_low_cell": {
                "area": 1, "s_low": "n^2-2", "multiplicity": "n-1",
                "paths": "A_{n,j}=(NE)^j N^2E^2 (NE)^(n-j-2), 0<=j<=n-2",
                "excluded_terminal_path": "B_n=(NE)^(n-1)N^2 has s_low=n^2-1"},
            "symmetry_requires": "1=n-1", "fails_exactly_for": "every n>=3",
            "order_two_boundary": "1=n-1 holds at n=2"},
        "conclusion": (
            "No member of the stated real affine class can be a correct area "
            "partner: lambda!=1 already fails order-two joint symmetry, while "
            "lambda=1 fails the required transposed multiplicities for every n>=3."),
        "does_not_exclude": [
            "nonlinear or nonseparable functions of A_-,A_+,k",
            "other boundary weights, position weights, or nonlocal statistics",
            "general direct-path mechanisms outside this real affine class"],
        "partner_candidates_constructed": 0,
    }


def rebuild() -> dict:
    orders = [exhaustive(n) for n in range(1, MAX_ORDER + 1)]
    formulas = [formula(n) for n in range(2, FORMULA_ORDER + 1)]
    examples = [checked(3, word) for word in ("NENENE", "NNEENN", "NENNEN", "NNNNEN")]
    isolated = audit()
    return {
        "metadata": {
            "round": 166, "section": 172,
            "title": "two-diagonal area ranks and affine symmetry obstruction",
            "target_file_read": False, "solver_used": False,
            "natural_area_partner_constructed": False,
            "individual_second_exponent_identified": False,
            "original_problem_solved": False,
            "literature_boundary": (
                "Type B path area and ordinary Dyck area/rank distributions are "
                "published background. Public searches did not locate this exact "
                "two-boundary split, two-color cover law, and affine exclusion as "
                "one formulation; this is a search boundary, not a priority claim.")},
        "definitions": {
            "path_set": "ballot N/E words of length 2n",
            "north_step_area": "min(y-x,2*n-x-y) at the start (x,y) of an N step",
            "A_minus": "sum of the first n N-step contributions (y<n)",
            "A_plus": "sum of the remaining k N-step contributions (y>=n)",
            "k": "#N-n, so #N=n+k and #E=n-k",
            "b_i": "number of E steps before the ith N step",
            "audited_affine_class": "c_n+alpha_n*A_-+beta_n*A_++gamma_n*k"},
        "structural_formulas": {
            "A_minus_from_b": "binom(n,2)-sum_{i=1}^n b_i",
            "A_plus_from_b": "k*(2n-k+1)/2-sum_{i=n+1}^{n+k}b_i",
            "coordinate_bounds": (
                "binom(k,2)<=A_-<=binom(n,2); "
                "binom(k+1,2)<=A_+<=k*(2n-k+1)/2"),
            "fixed_layer_minimum_word": "(NE)^(n-k)N^(2k)",
            "fixed_layer_maximum_word": "N^(n+k)E^(n-k)",
            "valley_cover": (
                "EN->NE at the ith N changes only b_i to b_i-1: "
                "A_- increases by 1 if i<=n, otherwise A_+ increases by 1"),
            "terminal_cover": "PE->PN has new N rank at least n+1; (k,A_-,A_+)->(k+1,A_-,A_++1)"},
        "exhaustive_orders": orders, "closed_form_orders": formulas,
        "examples": examples, "isolated_audit": isolated,
        "summary": {
            "exhaustive_order_range": [1, MAX_ORDER],
            "paths_checked": sum(r["paths_checked"] for r in orders),
            "coordinate_formula_checks": sum(r["coordinate_formula_checks"] for r in orders),
            "cover_edges_checked": sum(r["cover_edges_checked"] for r in orders),
            "valley_lower_edges": sum(r["valley_lower_edges"] for r in orders),
            "valley_upper_edges": sum(r["valley_upper_edges"] for r in orders),
            "terminal_edges": sum(r["terminal_edges"] for r in orders),
            "closed_form_orders_checked": len(formulas),
            "fixed_layers_checked": sum(r["fixed_layers_checked"] for r in formulas),
            "order_two_symmetric_affine_members": 1,
            "whole_affine_class_survivors": 0,
            "survivor_failure_range": "every n>=3",
            "partner_candidates_constructed": 0},
        "evidence_boundary": {
            "arbitrary_order_results": [
                "nearest-boundary area split and exact b_i formulas",
                "sharp fixed-layer coordinate bounds and simultaneous extremal words",
                "two-color valley law and upper-only terminal law",
                "one-real-parameter affine family from three necessary endpoints",
                "unique order-two symmetric member s_low",
                "arbitrary-order exclusion of s_low for every n>=3"],
            "finite_computation": (
                "Orders 1 through 8 are exhaustive; explicit closed-form words and "
                "formulas are replayed through order 50. Neither range limits the proofs."),
            "endpoint_compatibility_is_not_target_match": True,
            "natural_area_partner_constructed": False,
            "actual_individual_second_exponent_identified": False,
            "arbitrary_order_saved_target_proved": False,
            "complete_target_decomposition_constructed": False,
            "original_problem_solved": False}}


def main() -> None:
    raw_bytes = WITNESS.read_bytes()
    saved = json.loads(raw_bytes)
    require(raw_bytes == canonical(saved), "noncanonical saved bytes")
    rebuilt = rebuild()
    require(saved == rebuilt, "independent field mismatch")
    require(raw_bytes == canonical(rebuilt), "independent byte mismatch")
    print(json.dumps({
        "status": "ok", "round": 166, "project_module_imported": False,
        "target_file_read": False, "solver_used": False,
        "bytes": len(raw_bytes), "sha256": hashlib.sha256(raw_bytes).hexdigest(),
        "summary": rebuilt["summary"], "original_problem_solved": False,
    }, ensure_ascii=False, sort_keys=True, indent=2))


if __name__ == "__main__":
    main()
