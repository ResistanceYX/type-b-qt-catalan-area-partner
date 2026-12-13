#!/usr/bin/env python3
"""Independent standard-library verifier for round 231; no project imports."""
from __future__ import annotations

import argparse
import collections
from functools import lru_cache
import hashlib
import itertools
import json
from pathlib import Path
import sys


class VerificationError(ValueError):
    pass


def require(condition: bool, message) -> None:
    if not condition:
        raise VerificationError(message)


def canonical_bytes(payload) -> bytes:
    return (json.dumps(payload, ensure_ascii=False, sort_keys=True, indent=2) + "\n").encode()


def sparse(counter: collections.Counter) -> list[list[int]]:
    return [[key, counter[key]] for key in sorted(counter)]


@lru_cache(maxsize=None)
def words(n: int) -> tuple[str, ...]:
    answer = []
    for ones in itertools.combinations(range(2 * n), n):
        chosen = set(ones)
        answer.append("".join("1" if i in chosen else "0" for i in range(2 * n)))
    return tuple(answer)


@lru_cache(maxsize=None)
def heights(word: str) -> tuple[int, ...]:
    values = [0]
    for bit in word:
        values.append(values[-1] + (1 if bit == "1" else -1))
    return tuple(values)


@lru_cache(maxsize=None)
def depth(word: str) -> int:
    return -min(heights(word))


@lru_cache(maxsize=None)
def b_values(word: str) -> tuple[int, ...]:
    answer = []
    zeros = 0
    for bit in word:
        if bit == "0":
            zeros += 1
        else:
            answer.append(len(answer) + 1 - zeros)
    return tuple(answer)


@lru_cache(maxsize=None)
def statistics(word: str) -> dict:
    b = b_values(word)
    dinv = sum(b[i] - b[j] in (0, 1)
               for i in range(len(b)) for j in range(i + 1, len(b)))
    minus = sum(1 - 2 * value for value in b if value <= 0)
    return {"dinv1": dinv, "A_minus": minus, "U": dinv + minus}


@lru_cache(maxsize=None)
def minimum_cuts(word: str) -> tuple[int, ...]:
    h = heights(word)
    lowest = min(h)
    return tuple(index for index, value in enumerate(h) if value == lowest)


@lru_cache(maxsize=None)
def zero_cuts(word: str) -> tuple[int, ...]:
    return tuple(index for index, value in enumerate(heights(word)) if value == 0)


@lru_cache(maxsize=None)
def dyck_components(word: str) -> tuple[str, ...]:
    require(depth(word) == 0, word)
    cuts = zero_cuts(word)
    return tuple(word[cuts[i]:cuts[i + 1]] for i in range(len(cuts) - 1))


@lru_cache(maxsize=None)
def raney_decomposition(word: str) -> tuple[str, ...]:
    h = heights(word)
    d = -min(h)
    if d == 0:
        return (word,)
    cuts = [h.index(-k) - 1 for k in range(1, d + 1)]
    for k in range(d, 0, -1):
        cuts.append(max(i for i, bit in enumerate(word)
                        if bit == "1" and h[i] == -k and h[i + 1] == -k + 1))
    cuts.sort()
    factors = []
    previous = 0
    for cut in cuts:
        factors.append(word[previous:cut])
        previous = cut + 1
    factors.append(word[previous:])
    require(len(factors) == 2 * d + 1, (word, d, cuts, factors))
    require(all(depth(factor) == 0 for factor in factors), (word, factors))
    return tuple(factors)


def raney_rebuild(factors) -> str:
    factors = tuple(factors)
    require(len(factors) % 2 == 1, factors)
    d = (len(factors) - 1) // 2
    require(all(depth(factor) == 0 for factor in factors), factors)
    if d == 0:
        return factors[0]
    answer = ""
    for i in range(d):
        answer += factors[i] + "0"
    answer += factors[d]
    for i in range(d):
        answer += "1" + factors[d + i + 1]
    return answer


@lru_cache(maxsize=None)
def return_decomposition_certificate(word: str) -> dict:
    d = depth(word)
    require(d >= 1, word)
    h = heights(word)
    tau = h.index(-d)
    s = h.index(1 - d)
    factor = word[s:tau - 1]
    require(depth(factor) == 0, (word, factor))
    zeros = zero_cuts(factor)
    M = sum(value == 1 - d for value in b_values(word))
    return {"M": M, "components": len(zeros) - 1, "D": factor}


ROOT = Path(__file__).resolve().parents[1]
DEFAULT_WITNESS = ROOT / "见证" / "运输" / "oblomkov-codepth-two-raney.json"
ROUND = 231
SECTION = 237
EXPLICIT_ORDERS = tuple(range(2, 21))
EXHAUSTIVE_ORDERS = tuple(range(2, 10))


def closed_next_layer(m: int) -> collections.Counter:
    """Independent implementation of the proved co-depth-one layer."""
    answer = collections.Counter({m * m - 1: 1})
    for k in range(m - 1):
        add(answer, (m - 1) ** 2 + 1 + 2 * k)
    for t in range(1, m):
        add(answer, m * m - 1 - 2 * t)
    return +answer


def add(target: collections.Counter, exponent: int, coefficient: int = 1) -> None:
    target[exponent] += coefficient


def base_increment(d: int, i: int) -> int:
    """Increment a_i for one inserted 10 block."""
    require(type(d) is int and d >= 0 and 0 <= i <= 2 * d, (d, i))
    if i < d:
        return 2 * i + 1
    if i == d:
        return 2 * d
    return 4 * d - 2 * i


def pair_interaction(d: int, i: int, j: int) -> int:
    """The extra cross-dinv between two inserted 10 blocks."""
    require(0 <= i < j <= 2 * d, (d, i, j))
    return int((j == i + 1 and i < d) or i + j in (2 * d - 1, 2 * d))


def single_increment(d: int, i: int, block: str) -> int:
    a = base_increment(d, i)
    if block == "1010":
        return 2 * a + 1
    if block == "1100":
        return 2 * a - 1 - int(1 <= i < d) + int(i == 2 * d)
    raise ValueError(block)


def double_increment(d: int, i: int, j: int) -> int:
    return base_increment(d, i) + base_increment(d, j) + pair_interaction(d, i, j)


def closed_layer(m: int) -> collections.Counter:
    """Q_(m,m-2)=x^(d^2)(L_d+x^(2d+1)K_d), d=m-2."""
    require(type(m) is int and m >= 2, m)
    d = m - 2
    answer = collections.Counter()
    add(answer, d * d)
    add(answer, d * d + 2 * d + 1, d + 1)
    for r in range(1, d + 1):
        add(answer, d * d + 2 * r - 1, r + 1)
        add(answer, d * d + 2 * r, r + 1)
    for s in range(1, d + 1):
        add(answer, d * d + 2 * d + 2 * s, d + 1 - s)
        add(answer, d * d + 2 * d + 2 * s + 1, d + 1 - s)
    return +answer


def explicit_rows(m: int) -> list[dict]:
    """All Raney configurations with total Dyck semilength two."""
    require(type(m) is int and m >= 2, m)
    d = m - 2
    size = 2 * d + 1
    rows = []
    for i in range(size):
        for block in ("1100", "1010"):
            factors = [""] * size
            factors[i] = block
            central = i == d
            returned = i == d - 1
            components = len(dyck_components(block))
            rows.append({
                "family": "single", "i": i, "j": None, "block": block,
                "factor_indices": [i], "word": raney_rebuild(factors),
                "expected_delta": single_increment(d, i, block),
                "expected_alpha": components + 1 if central else 1,
                "expected_M": components + 1 if central else 1,
                "expected_c": components if returned else 0,
                "expected_D": block if returned else "",
            })
    for i in range(size):
        for j in range(i + 1, size):
            factors = [""] * size
            factors[i] = factors[j] = "10"
            central = d in (i, j)
            returned = d - 1 in (i, j)
            rows.append({
                "family": "double", "i": i, "j": j, "block": "10+10",
                "factor_indices": [i, j], "word": raney_rebuild(factors),
                "expected_delta": double_increment(d, i, j),
                "expected_alpha": 2 if central else 1,
                "expected_M": 2 if central else 1,
                "expected_c": int(returned),
                "expected_D": "10" if returned else "",
            })
    require(len(rows) == m * (2 * m - 3), (m, len(rows)))
    require(len({row["word"] for row in rows}) == len(rows), m)
    return rows


def explicit_certificate(m: int) -> dict:
    d = m - 2
    rows = explicit_rows(m)
    layer = collections.Counter()
    alpha_marked = collections.Counter()
    return_marked = collections.Counter()
    checked_rows = []
    for row in rows:
        word = row["word"]
        stats = statistics(word)
        factors = raney_decomposition(word)
        nonempty = [index for index, factor in enumerate(factors) if factor]
        alpha = len(minimum_cuts(word))
        require(len(word) == 2 * m and depth(word) == d, (m, word))
        require(stats["U"] == d * d + row["expected_delta"], (word, stats, row))
        require(alpha == row["expected_alpha"], (word, alpha, row))
        require(nonempty == row["factor_indices"], (word, factors, row))
        require(len(dyck_components(factors[d])) + 1 == alpha, (word, factors, alpha))
        add(layer, stats["U"])
        for mark in range(alpha):
            add(alpha_marked, stats["U"] + mark)
        checked = {
            "family": row["family"], "i": row["i"], "j": row["j"],
            "block": row["block"], "word": word, "U": stats["U"], "alpha": alpha,
        }
        if d >= 1:
            returned = return_decomposition_certificate(word)
            require(returned["M"] == row["expected_M"], (word, returned, row))
            require(returned["components"] == row["expected_c"], (word, returned, row))
            require(returned["D"] == row["expected_D"], (word, returned, row))
            for mark in range(returned["components"] + 1):
                add(return_marked, stats["U"] + returned["M"] - 1 + mark)
            checked.update({
                "M": returned["M"], "c": returned["components"],
                "return_D": returned["D"],
            })
        checked_rows.append(checked)
    next_layer = closed_next_layer(m)
    target = layer + next_layer
    require(layer == closed_layer(m), (m, sparse(layer), sparse(closed_layer(m))))
    require(alpha_marked == target, (m, "alpha", sparse(alpha_marked), sparse(target)))
    if d >= 1:
        require(return_marked == target,
                (m, "return", sparse(return_marked), sparse(target)))
    return {
        "m": m, "d": d, "word_count": len(rows), "words": checked_rows,
        "Q_d": sparse(layer), "Q_next": sparse(next_layer),
        "closed_Q_d": sparse(closed_layer(m)),
        "alpha_marked": sparse(alpha_marked),
        "return_marked": sparse(return_marked) if d >= 1 else None,
        "target_Q_d_plus_Q_next": sparse(target),
        "alpha_candidate_proved_at_codepth_two": True,
        "return_candidate_proved_at_codepth_two": d >= 1,
    }


def exhaustive_census(m: int) -> dict:
    """Finite no-omission check; not a logical premise of the proof."""
    expected = explicit_certificate(m)
    expected_words = {row["word"] for row in expected["words"]}
    actual_words = set()
    actual_layer = collections.Counter()
    actual_next = collections.Counter()
    next_words = set()
    for word in words(m):
        current_depth = depth(word)
        if current_depth == m - 2:
            actual_words.add(word)
            add(actual_layer, statistics(word)["U"])
        elif current_depth == m - 1:
            next_words.add(word)
            add(actual_next, statistics(word)["U"])
    require(actual_words == expected_words,
            (m, actual_words.symmetric_difference(expected_words)))
    require(actual_layer == closed_layer(m), (m, actual_layer, closed_layer(m)))
    require(actual_next == closed_next_layer(m), (m, actual_next))
    digest = hashlib.sha256()
    for word in sorted(actual_words):
        digest.update(word.encode() + b"\n")
    return {
        "m": m, "balanced_words": 0,
        "codepth_two_words": len(actual_words),
        "codepth_one_words": len(next_words),
        "word_set_matches": True, "Q_matches": True, "next_Q_matches": True,
        "sorted_word_sha256": digest.hexdigest(),
    }


def rejected_symmetric_formula(m: int) -> list[int]:
    """The discarded symmetric-trapezoid fit, retained only as a counterexample."""
    d = m - 2
    answer = []
    for j in range(4 * d + 2):
        nearest = min(j, 4 * d + 1 - j)
        answer.append(min(d + 1, (nearest + 3) // 2))
    return answer


def build_analysis() -> dict:
    explicit = [explicit_certificate(m) for m in EXPLICIT_ORDERS]
    exhaustive = []
    for m in EXHAUSTIVE_ORDERS:
        row = exhaustive_census(m)
        row["balanced_words"] = sum(1 for _ in words(m))
        exhaustive.append(row)
    actual = [closed_layer(3)[1 + j] for j in range(6)]
    rejected = rejected_symmetric_formula(3)
    require(actual != rejected and sum(actual) == sum(rejected) - 1, (actual, rejected))
    return {
        "metadata": {
            "witness_kind": "oblomkov-codepth-two-raney-round231-v1",
            "round": ROUND, "section": SECTION, "date": "2026-12-12",
            "title": "Exact co-depth-two U layers and both proved q-Raney identities",
            "construction_reads_target_coefficients": False,
            "target_file_read": False, "saved_target_compared": False,
            "solver_used": False, "old_formal_witnesses_modified": False,
            "github_uploaded": False, "update_package_created": False,
            "full_repository_tests_run": False, "next_round_started": False,
            "natural_area_partner_constructed": False, "original_problem_solved": False,
            "general_marginal_theorem_proved": False, "U_depth_recurrence_proved": False,
            "codepth_two_classification_and_U_proved": True,
            "alpha_q_Raney_codepth_two_proved": True,
            "return_q_Raney_codepth_two_proved": True,
            "general_q_Raney_identities_proved": False,
            "general_depth_primitive_cycle_proved": False,
            "symmetric_trapezoid_conjecture_proved": False,
        },
        "arbitrary_order_results": {
            "classification": "At order m and depth d=m-2, either one Raney factor is 1100 or 1010, or two distinct factors are 10; there are m(2m-3) words.",
            "increment_formulas": "With a_i=2i+1 (i<d), a_d=2d, a_i=4d-2i (i>d), the increments are 2a_i+1 for 1010 and 2a_i-1-1_(1<=i<d)+1_(i=2d) for 1100. Two 10 blocks give a_i+a_j+g_ij, where g_ij=1 exactly for prefix-adjacent pairs or i+j in {2d-1,2d}.",
            "closed_layer": "Q_(m,m-2)=x^(d^2)(L_d+x^(2d+1)K_d), L_d=1+(1+x)sum_(r=1..d)(r+1)x^(2r-1), K_d=d+1+(1+x)sum_(s=1..d)(d+1-s)x^(2s-1).",
            "alpha_identity": "Candidate 234.A at d=m-2 equals Q_(m,d)+Q_(m,d+1); central marked terms give x^(d^2) times one of every exponent 2d+1,...,4d+3.",
            "return_identity": "For m>=3, candidate 234.B at d=m-2 equals the same target; its signed central terms cancel to the same consecutive interval.",
            "proof_location": "文档/定理/Oblomkov余深度二Raney闭包.md, Theorems 237.1--237.3",
        },
        "explicit_certificates": explicit,
        "exhaustive_censuses": exhaustive,
        "rejected_symmetric_trapezoid": {
            "m": 3, "normalized_exponents": list(range(6)),
            "actual_coefficients": actual, "rejected_coefficients": rejected,
            "actual_total": sum(actual), "rejected_total": sum(rejected),
            "reason": "The right tail is ...,2,2,1,1, not the mirror of the left tail; the discarded fit also gives ten coefficients at m=3 although only nine words exist.",
        },
        "evidence_summary": {
            "explicit_orders": list(EXPLICIT_ORDERS),
            "explicit_codepth_two_words": sum(row["word_count"] for row in explicit),
            "exhaustive_orders": list(EXHAUSTIVE_ORDERS),
            "exhaustive_balanced_words": sum(row["balanced_words"] for row in exhaustive),
            "exhaustive_codepth_two_words": sum(row["codepth_two_words"] for row in exhaustive),
            "exhaustive_codepth_one_words": sum(row["codepth_one_words"] for row in exhaustive),
            "arbitrary_order_theorem_depends_on_finite_census": False,
            "general_q_Raney_identities_remain_unproved": True,
            "target_two_step_recurrence_remains_unproved": True,
        },
        "scope_boundary": "Only co-depth two is added. Fixed positive depth, general co-depth, the four-branch recursion, the general marginal, and the original problem remain open. No update package, upload, full-repository test run, or next round is authorized.",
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
    require(result == build_analysis(), (str(path), "content mismatch"))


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
