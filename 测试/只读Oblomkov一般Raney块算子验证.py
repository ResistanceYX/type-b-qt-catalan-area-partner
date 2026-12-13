#!/usr/bin/env python3
"""Independent standard-library verifier for round 232; no project imports."""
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
def dyck_words(n: int) -> tuple[str, ...]:
    return tuple(word for word in words(n) if depth(word) == 0)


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
DEFAULT_WITNESS = ROOT / "见证" / "运输" / "oblomkov-raney-block-operator.json"
ROUND = 232
SECTION = 238
EXPLICIT_ORDERS = tuple(range(3, 13))
EXHAUSTIVE_ORDERS = tuple(range(3, 10))
OPERATOR_DEPTHS = tuple(range(0, 7))


def closed_next_layer(m: int) -> collections.Counter:
    """Independent co-depth-two formula from round 231."""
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


def add(target: collections.Counter, exponent: int, coefficient: int = 1) -> None:
    target[exponent] += coefficient


def dyck_coordinates(word: str) -> tuple[int, ...]:
    require(depth(word) == 0 and word.count("0") == word.count("1"), word)
    answer = []
    zeros = 0
    for bit in word:
        if bit == "0":
            zeros += 1
        else:
            answer.append(len(answer) + 1 - zeros)
    return tuple(answer)


def coordinate_shift(d: int, i: int) -> int:
    require(type(d) is int and d >= 0 and 0 <= i <= 2 * d, (d, i))
    return -i if i <= d else i - 2 * d


def inserted_coordinates(d: int, i: int, block: str) -> tuple[int, ...]:
    shift = coordinate_shift(d, i)
    return tuple(shift + value for value in dyck_coordinates(block))


def single_increment(d: int, i: int, block: str) -> int:
    """Exact U increment from one Dyck block inserted in the empty skeleton."""
    old = tuple(range(1 - d, 1))
    s = max(0, i - d)
    before, after = old[:s], old[s:]
    answer = statistics(block)["U"]
    for x in inserted_coordinates(d, i, block):
        if x <= 0:
            answer += 1 - 2 * x
        answer += sum(y in (x, x + 1) for y in before)
        answer += sum(y in (x, x - 1) for y in after)
    return answer


def pair_cross(d: int, i: int, left: str, j: int, right: str) -> int:
    require(0 <= i < j <= 2 * d, (d, i, j))
    return sum(x - y in (0, 1)
               for x in inserted_coordinates(d, i, left)
               for y in inserted_coordinates(d, j, right))


def configuration_increment(d: int, factors) -> int:
    factors = tuple(factors)
    require(len(factors) == 2 * d + 1, (d, factors))
    for factor in factors:
        dyck_coordinates(factor)
    answer = sum(single_increment(d, i, factor) for i, factor in enumerate(factors))
    answer += sum(pair_cross(d, i, factors[i], j, factors[j])
                  for i in range(len(factors)) for j in range(i + 1, len(factors)))
    return answer


def configuration_U(d: int, factors) -> int:
    return d * d + configuration_increment(d, factors)


def configuration_markers(d: int, factors) -> dict:
    factors = tuple(factors)
    require(len(factors) == 2 * d + 1, (d, factors))
    central = factors[d]
    returned = factors[d - 1] if d >= 1 else None
    return {
        "alpha": len(dyck_components(central)) + 1,
        "M": 1 + dyck_coordinates(central).count(1) if d >= 1 else None,
        "c": len(dyck_components(returned)) if d >= 1 else None,
        "D": returned,
    }


def factor_configurations(d: int, total: int):
    """Generate all Raney configurations with prescribed total Dyck semilength."""
    require(type(d) is int and d >= 0 and type(total) is int and total >= 0, (d, total))
    factors = [""] * (2 * d + 1)

    def visit(position: int, remaining: int):
        if position == len(factors):
            if remaining == 0:
                yield tuple(factors)
            return
        for size in range(remaining + 1):
            for block in dyck_words(size):
                factors[position] = block
                yield from visit(position + 1, remaining - size)
        factors[position] = ""

    yield from visit(0, total)


def explicit_rows(m: int) -> list[dict]:
    """Co-depth-three configurations; finite evidence, not a closed-layer claim."""
    require(type(m) is int and m >= 3, m)
    d = m - 3
    rows = []
    for factors in factor_configurations(d, 3):
        rows.append({
            "factors": factors,
            "factor_indices": [i for i, factor in enumerate(factors) if factor],
            "word": raney_rebuild(factors),
            "expected_U": configuration_U(d, factors),
            "markers": configuration_markers(d, factors),
        })
    expected = m * (2 * m - 5) * (2 * m - 1) // 3
    require(len(rows) == expected, (m, len(rows), expected))
    require(len({row["word"] for row in rows}) == expected, m)
    return rows


def explicit_certificate(m: int) -> dict:
    d = m - 3
    rows = explicit_rows(m)
    layer = collections.Counter()
    alpha_marked = collections.Counter()
    return_marked = collections.Counter()
    checked_rows = []
    for row in rows:
        word = row["word"]
        stats = statistics(word)
        factors = raney_decomposition(word)
        alpha = len(minimum_cuts(word))
        expected = row["markers"]
        require(len(word) == 2 * m and depth(word) == d, (m, word))
        require(factors == row["factors"], (word, factors, row["factors"]))
        require(stats["U"] == row["expected_U"] == configuration_U(d, factors),
                (word, stats, row))
        require(alpha == expected["alpha"], (word, alpha, expected))
        add(layer, stats["U"])
        for mark in range(alpha):
            add(alpha_marked, stats["U"] + mark)
        checked = {
            "word": word, "U": stats["U"], "alpha": alpha,
            "factor_indices": row["factor_indices"],
        }
        if d >= 1:
            returned = return_decomposition_certificate(word)
            require(returned["M"] == expected["M"], (word, returned, expected))
            require(returned["components"] == expected["c"], (word, returned, expected))
            require(returned["D"] == expected["D"], (word, returned, expected))
            for mark in range(returned["components"] + 1):
                add(return_marked, stats["U"] + returned["M"] - 1 + mark)
            checked.update({
                "M": returned["M"], "c": returned["components"],
                "return_D": returned["D"],
            })
        checked_rows.append(checked)
    next_layer = closed_next_layer(m)
    target = layer + next_layer
    alpha_match = alpha_marked == target
    return_match = return_marked == target if d >= 1 else None
    require(alpha_match, (m, "finite alpha mismatch"))
    if d >= 1:
        require(return_match, (m, "finite return mismatch"))
    return {
        "m": m, "d": d, "word_count": len(rows), "words": checked_rows,
        "Q_d": sparse(layer), "Q_next": sparse(next_layer),
        "alpha_marked": sparse(alpha_marked),
        "return_marked": sparse(return_marked) if d >= 1 else None,
        "target_Q_d_plus_Q_next": sparse(target),
        "alpha_candidate_finite_match": alpha_match,
        "return_candidate_finite_match": return_match,
        "codepth_three_theorem_claimed": False,
    }


def exhaustive_census(m: int) -> dict:
    expected = explicit_certificate(m)
    expected_words = {row["word"] for row in expected["words"]}
    actual_words = set()
    next_words = set()
    actual_layer = collections.Counter()
    actual_next = collections.Counter()
    for word in words(m):
        current_depth = depth(word)
        if current_depth == m - 3:
            actual_words.add(word)
            add(actual_layer, statistics(word)["U"])
        elif current_depth == m - 2:
            next_words.add(word)
            add(actual_next, statistics(word)["U"])
    require(actual_words == expected_words,
            (m, actual_words.symmetric_difference(expected_words)))
    require(actual_layer == collections.Counter(dict(expected["Q_d"])), m)
    require(actual_next == closed_next_layer(m), m)
    digest = hashlib.sha256()
    for word in sorted(actual_words):
        digest.update(word.encode() + b"\n")
    return {
        "m": m, "balanced_words": 0,
        "codepth_three_words": len(actual_words),
        "codepth_two_words": len(next_words),
        "word_set_matches": True, "Q_matches": True, "next_Q_matches": True,
        "sorted_word_sha256": digest.hexdigest(),
    }


def operator_census(d: int) -> dict:
    """Direct-statistics checks of the general formulas on small configurations."""
    size = 2 * d + 1
    single_count = pair_count = return_count = 0
    for i in range(size):
        for order in range(4):
            for block in dyck_words(order):
                factors = [""] * size
                factors[i] = block
                word = raney_rebuild(factors)
                require(statistics(word)["U"] == configuration_U(d, factors),
                        (d, i, block))
                single_count += 1
                if d >= 1:
                    returned = return_decomposition_certificate(word)
                    markers = configuration_markers(d, factors)
                    require(returned["D"] == markers["D"] and
                            returned["components"] == markers["c"] and
                            returned["M"] == markers["M"], (d, i, block))
                    return_count += 1
    for i in range(size):
        for j in range(i + 1, size):
            for left_order in range(4):
                for left in dyck_words(left_order):
                    for right_order in range(4 - left_order):
                        for right in dyck_words(right_order):
                            factors = [""] * size
                            factors[i], factors[j] = left, right
                            word = raney_rebuild(factors)
                            require(statistics(word)["U"] == configuration_U(d, factors),
                                    (d, i, left, j, right))
                            pair_count += 1
                            if d >= 1:
                                returned = return_decomposition_certificate(word)
                                markers = configuration_markers(d, factors)
                                require(returned["D"] == markers["D"] and
                                        returned["components"] == markers["c"] and
                                        returned["M"] == markers["M"],
                                        (d, i, left, j, right))
                                return_count += 1
    return {
        "d": d, "single_configurations": single_count,
        "pair_configurations": pair_count, "return_checks": return_count,
        "U_operator_matches": True, "marker_localization_matches": True,
    }


def build_analysis() -> dict:
    operator = [operator_census(d) for d in OPERATOR_DEPTHS]
    explicit = [explicit_certificate(m) for m in EXPLICIT_ORDERS]
    exhaustive = []
    for m in EXHAUSTIVE_ORDERS:
        row = exhaustive_census(m)
        row["balanced_words"] = sum(1 for _ in words(m))
        exhaustive.append(row)
    correct = inserted_coordinates(1, 2, "10")[0]
    wrong = 2
    factors = ("10", "", "10")
    word = raney_rebuild(factors)
    require((word, correct, configuration_U(1, factors)) == ("100110", 1, 3),
            (word, correct, configuration_U(1, factors)))
    return {
        "metadata": {
            "witness_kind": "oblomkov-raney-block-operator-round232-v1",
            "round": ROUND, "section": SECTION, "date": "2026-12-12",
            "title": "General Raney-block U operator and localized q-Raney markers",
            "construction_reads_target_coefficients": False,
            "target_file_read": False, "saved_target_compared": False,
            "solver_used": False, "old_formal_witnesses_modified": False,
            "github_uploaded": False, "update_package_created": False,
            "full_repository_tests_run": False, "next_round_started": False,
            "natural_area_partner_constructed": False, "original_problem_solved": False,
            "general_marginal_theorem_proved": False, "U_depth_recurrence_proved": False,
            "general_raney_block_U_operator_proved": True,
            "return_factor_localization_proved": True,
            "q_Raney_configuration_reformulation_proved": True,
            "codepth_three_layer_proved": False,
            "codepth_three_q_Raney_identities_proved": False,
            "general_q_Raney_identities_proved": False,
        },
        "arbitrary_order_results": {
            "coordinates": "For a block D at Raney position i, new b-coordinates are v_i+b_r(D), where v_i=-i for i<=d and v_i=i-2d for i>d; old coordinates remain 1-d,...,0.",
            "U_operator": "U=d^2+sum_i E_(d,i)(D_i)+sum_(i<j)C_(d,i,j)(D_i,D_j), with E giving internal U, negative penalties and old/new crosses, and C counting new/new differences 0 or 1.",
            "marker_localization": "For d>=1, return_D=D_(d-1), c_z=c(D_(d-1)), and M=1+#(b_r(D_d)=1); alpha=c(D_d)+1.",
            "configuration_reformulation": "Candidate 234.A uses [c(D_d)+1]_x and candidate 234.B uses x^(#b_r(D_d)=1)[c(D_(d-1))+1]_x on the same U-weighted Raney configuration sum.",
            "proof_location": "文档/定理/Oblomkov一般Raney块算子.md, Theorems 238.1--238.3",
        },
        "operator_censuses": operator,
        "explicit_codepth_three_certificates": explicit,
        "exhaustive_censuses": exhaustive,
        "rejected_suffix_coordinate_shift": {
            "word": word, "position": 2, "block": "10", "d": 1,
            "wrong_coordinate": wrong, "correct_coordinate": correct,
            "correct_U": configuration_U(1, factors),
            "reason": "The suffix shift is i-2d, not beta_i+s_i; coordinates must come from global one indices minus preceding zeros.",
        },
        "evidence_summary": {
            "operator_depths": list(OPERATOR_DEPTHS),
            "operator_single_configurations": sum(row["single_configurations"] for row in operator),
            "operator_pair_configurations": sum(row["pair_configurations"] for row in operator),
            "operator_return_checks": sum(row["return_checks"] for row in operator),
            "explicit_orders": list(EXPLICIT_ORDERS),
            "explicit_codepth_three_words": sum(row["word_count"] for row in explicit),
            "exhaustive_orders": list(EXHAUSTIVE_ORDERS),
            "exhaustive_balanced_words": sum(row["balanced_words"] for row in exhaustive),
            "exhaustive_codepth_three_words": sum(row["codepth_three_words"] for row in exhaustive),
            "exhaustive_codepth_two_words": sum(row["codepth_two_words"] for row in exhaustive),
            "arbitrary_order_theorem_depends_on_finite_census": False,
            "codepth_three_matches_are_finite_only": True,
            "general_q_Raney_identities_remain_unproved": True,
            "target_two_step_recurrence_remains_unproved": True,
        },
        "scope_boundary": "The general U operator and marker localization are proved. Co-depth-three candidate matches through m=12 are finite evidence only. Neither general co-depth, general q-Raney identities, the four-branch recursion, nor the original problem is solved. No package, upload, full-repository test run, or next round is authorized.",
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
