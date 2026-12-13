#!/usr/bin/env python3
"""Independent standard-library verifier for round 230; no project imports."""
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
DEFAULT_WITNESS = ROOT / "见证" / "运输" / "oblomkov-codepth-one-raney.json"
ROUND = 230
SECTION = 236
EXPLICIT_ORDERS = tuple(range(1, 65))
EXHAUSTIVE_ORDERS = tuple(range(1, 10))


def add(target: collections.Counter, exponent: int, coefficient: int = 1) -> None:
    target[exponent] += coefficient


def closed_layer(m: int) -> collections.Counter:
    """Q_(m,m-1), directly from the proved three families of exponents."""
    require(type(m) is int and m >= 1, m)
    answer = collections.Counter({m * m - 1: 1})
    for k in range(m - 1):
        add(answer, (m - 1) ** 2 + 1 + 2 * k)
    for t in range(1, m):
        add(answer, m * m - 1 - 2 * t)
    return +answer


def explicit_rows(m: int) -> list[dict]:
    """The P_(m,k) and S_(m,t) words, with their proved parameters."""
    require(type(m) is int and m >= 1, m)
    d = m - 1
    rows = []
    for k in range(d + 1):
        central = k == d
        rows.append({
            "family": "central" if central else "prefix",
            "position": k,
            "factor_index": k,
            "word": "0" * k + "1" + "0" * (d - k + 1) + "1" * d,
            "expected_U": m * m - 1 if central else d * d + 1 + 2 * k,
            "expected_alpha": 2 if central else 1,
            "expected_M": (2 if central else 1) if d >= 1 else None,
            "expected_c": int(d >= 1 and k == d - 1),
            "expected_D": "10" if d >= 1 and k == d - 1 else "",
        })
    for t in range(1, d + 1):
        rows.append({
            "family": "suffix", "position": t, "factor_index": d + t,
            "word": "0" * d + "1" * (t + 1) + "0" + "1" * (d - t),
            "expected_U": m * m - 1 - 2 * t,
            "expected_alpha": 1,
            "expected_M": 1 if d >= 1 else None,
            "expected_c": 0, "expected_D": "",
        })
    require(len(rows) == 2 * m - 1, (m, len(rows)))
    require(len({row["word"] for row in rows}) == 2 * m - 1, m)
    return rows


def explicit_certificate(m: int) -> dict:
    d = m - 1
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
        require(stats["U"] == row["expected_U"], (word, stats, row))
        require(alpha == row["expected_alpha"], (word, alpha, row))
        require(nonempty == [row["factor_index"]], (word, factors, row))
        require(factors[row["factor_index"]] == "10", (word, factors))
        require(len(dyck_components(factors[d])) == int(row["family"] == "central"),
                (word, factors))
        add(layer, stats["U"])
        for j in range(alpha):
            add(alpha_marked, stats["U"] + j)
        checked = {
            "family": row["family"], "position": row["position"], "word": word,
            "U": stats["U"], "alpha": alpha,
        }
        if d >= 1:
            returned = return_decomposition_certificate(word)
            require(returned["M"] == row["expected_M"], (word, returned, row))
            require(returned["components"] == row["expected_c"],
                    (word, returned, row))
            require(returned["D"] == row["expected_D"], (word, returned, row))
            for j in range(returned["components"] + 1):
                add(return_marked, stats["U"] + returned["M"] - 1 + j)
            checked.update({
                "M": returned["M"], "c": returned["components"],
                "return_D": returned["D"],
            })
        checked_rows.append(checked)
    maximum_word = "0" * m + "1" * m
    require(depth(maximum_word) == m, maximum_word)
    require(statistics(maximum_word)["U"] == m * m, maximum_word)
    maximum = collections.Counter({m * m: 1})
    target = layer + maximum
    require(layer == closed_layer(m), (m, sparse(layer), sparse(closed_layer(m))))
    require(alpha_marked == target, (m, "alpha", sparse(alpha_marked), sparse(target)))
    if d >= 1:
        require(return_marked == target,
                (m, "return", sparse(return_marked), sparse(target)))
    return {
        "m": m, "d": d, "word_count": len(rows), "words": checked_rows,
        "Q_d": sparse(layer), "Q_maximum": sparse(maximum),
        "closed_Q_d": sparse(closed_layer(m)),
        "alpha_marked": sparse(alpha_marked),
        "return_marked": sparse(return_marked) if d >= 1 else None,
        "target_Q_d_plus_Q_maximum": sparse(target),
        "alpha_candidate_proved_at_codepth_one": True,
        "return_candidate_proved_at_codepth_one": d >= 1,
    }


def exhaustive_census(m: int) -> dict:
    """Finite no-omission check; not a logical premise of the proof."""
    expected = explicit_certificate(m)
    expected_words = {row["word"] for row in expected["words"]}
    actual_words = set()
    maximum_words = set()
    actual_layer = collections.Counter()
    for word in words(m):
        d = depth(word)
        if d == m - 1:
            actual_words.add(word)
            add(actual_layer, statistics(word)["U"])
        elif d == m:
            maximum_words.add(word)
    require(actual_words == expected_words,
            (m, actual_words.symmetric_difference(expected_words)))
    require(maximum_words == {"0" * m + "1" * m}, (m, maximum_words))
    require(actual_layer == closed_layer(m), (m, actual_layer, closed_layer(m)))
    digest = hashlib.sha256()
    for word in sorted(actual_words):
        digest.update(word.encode() + b"\n")
    return {
        "m": m, "balanced_words": 0,
        "codepth_one_words": len(actual_words), "maximum_depth_words": 1,
        "word_set_matches": True, "Q_matches": True,
        "sorted_word_sha256": digest.hexdigest(),
    }


def rejected_full_wrap(word: str, j: int = 1) -> str:
    """Rejected extension R S 0 P L 1 A; external factors are moved naively."""
    d = depth(word)
    factors = list(raney_decomposition(word))
    components = dyck_components(factors[d])
    require(1 <= j <= len(components), (word, j))
    L = "".join(components[:j - 1])
    A = components[j - 1][1:-1]
    R = "".join(components[j:])
    P = "".join(factors[k] + "0" for k in range(d))
    S = "".join("1" + factors[d + 1 + k] for k in range(d))
    require(P + L + "1" + A + "0" + R + S == word, word)
    return R + S + "0" + P + L + "1" + A


def build_analysis() -> dict:
    explicit = [explicit_certificate(m) for m in EXPLICIT_ORDERS]
    exhaustive = []
    for m in EXHAUSTIVE_ORDERS:
        row = exhaustive_census(m)
        row["balanced_words"] = sum(1 for _ in words(m))
        exhaustive.append(row)
    source = "0101"
    image = rejected_full_wrap(source)
    counterexample = {
        "source": source, "image": image,
        "source_depth": depth(source), "image_depth": depth(image),
        "required_image_depth": depth(source) + 1,
        "source_U": statistics(source)["U"], "image_U": statistics(image)["U"],
        "actual_U_delta": statistics(image)["U"] - statistics(source)["U"],
        "required_U_delta": 1,
    }
    require(counterexample["image_depth"] != counterexample["required_image_depth"],
            counterexample)
    require(counterexample["actual_U_delta"] != 1, counterexample)
    return {
        "metadata": {
            "witness_kind": "oblomkov-codepth-one-raney-round230-v1",
            "round": ROUND, "section": SECTION, "date": "2026-12-12",
            "title": "Exact co-depth-one U layers and both proved q-Raney boundary identities",
            "construction_reads_target_coefficients": False,
            "target_file_read": False, "saved_target_compared": False,
            "solver_used": False, "old_formal_witnesses_modified": False,
            "github_uploaded": False, "update_package_created": False,
            "full_repository_tests_run": False, "next_round_started": False,
            "natural_area_partner_constructed": False, "original_problem_solved": False,
            "general_marginal_theorem_proved": False, "U_depth_recurrence_proved": False,
            "codepth_one_classification_and_U_proved": True,
            "alpha_q_Raney_codepth_one_proved": True,
            "return_q_Raney_codepth_one_proved": True,
            "general_q_Raney_identities_proved": False,
            "general_depth_primitive_cycle_proved": False,
        },
        "arbitrary_order_results": {
            "classification": "At order m and depth m-1, exactly one of the 2m-1 Raney Dyck factors is 10; the words are P_(m,k), 0<=k<=m-1, and S_(m,t), 1<=t<=m-1.",
            "U_formulas": "U(P_(m,k))=(m-1)^2+1+2k for k<m-1, U(P_(m,m-1))=m^2-1, and U(S_(m,t))=m^2-1-2t; Q_(m,m)=x^(m^2).",
            "alpha_identity": "Only P_(m,m-1) has an extra minimum mark, so candidate 234.A at d=m-1 is Q_(m,m-1)+x^(m^2).",
            "return_identity": "For m>=2, P_(m,m-2) alone has return factor 10 and c=1; the central word alone has M=2. All others have M=1,c=0. Hence candidate 234.B at d=m-1 is also Q_(m,m-1)+x^(m^2).",
            "proof_location": "文档/定理/Oblomkov余深度一Raney闭包.md, Theorems 236.1--236.3",
        },
        "explicit_certificates": explicit,
        "exhaustive_censuses": exhaustive,
        "rejected_full_wrap_counterexample": counterexample,
        "evidence_summary": {
            "explicit_orders": list(EXPLICIT_ORDERS),
            "explicit_codepth_one_words": sum(row["word_count"] for row in explicit),
            "exhaustive_orders": list(EXHAUSTIVE_ORDERS),
            "exhaustive_balanced_words": sum(row["balanced_words"] for row in exhaustive),
            "exhaustive_codepth_one_words": sum(row["codepth_one_words"] for row in exhaustive),
            "arbitrary_order_theorem_depends_on_finite_census": False,
            "general_q_Raney_identities_remain_unproved": True,
            "target_two_step_recurrence_remains_unproved": True,
        },
        "scope_boundary": "The co-depth-one classification, U polynomials, and both q-Raney identities at d=m-1 are arbitrary-order results. They do not prove any fixed positive depth as m varies, general co-depth, the four-branch recursion, or the general marginal. The naive full wrap is rejected by 0101 -> 1001. No update package, upload, full-repository test run, or next round is authorized.",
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
