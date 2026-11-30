#!/usr/bin/env python3
"""A general low-coefficient obstruction to Gaussian component shifts.

Let B_{a,b}(q) be the q-inversion polynomial of ballot words with a N's
and b E's.  Write m_b=binomial(b+1,2) for its minimum inversion.  A component
shift is determined by x_e=c_e+m_e, the minimum exponent of q^{c_e}B_{2n-e,e}.

This module proves and checks the following general result:

    For every n>=4 there are no integers c_0,...,c_n such that
        [2n choose n]_q = sum_e q^{c_e} B_{2n-e,e}(q).

The proof uses only coefficients up to q^9.  It is not a solver-status
statement.  The independent backtracking below is a finite regression of the
same low-coefficient necessary conditions; the general n proof is in the round
13 document and in 成果.md.  No target chain decomposition is read.

The key encoding is exact and useful independently of the obstruction.  A
ballot word is encoded by x_j, the number of N steps before its j-th E step.
Then

    1 <= x_1 <= ... <= x_b <= a,    x_j >= j,    I=sum_j x_j.

Thus minimum and near-minimum inversion coefficients can be counted directly.
"""

from __future__ import annotations

import argparse
import json
from pathlib import Path
from typing import Iterator, Sequence

from typeb.core import research
from typeb.core import valley_components


def minimum_inversion(b: int) -> int:
    assert b >= 0
    return b * (b + 1) // 2


def e_position_encoding(word: str) -> tuple[int, ...]:
    """Return the numbers of N steps preceding successive E steps."""
    north = 0
    result = []
    for step in word:
        assert step in "NE"
        if step == "N":
            north += 1
        else:
            result.append(north)
    return tuple(result)


def valid_position_sequence(a: int, b: int, positions: Sequence[int]) -> bool:
    if a < b or len(positions) != b:
        return False
    previous = 0
    for j, value in enumerate(positions, start=1):
        if not (j <= value <= a) or value < previous:
            return False
        previous = value
    return True


def word_from_positions(a: int, b: int, positions: Sequence[int]) -> str:
    assert valid_position_sequence(a, b, positions)
    if b == 0:
        return "N" * a
    pieces = []
    previous = 0
    for value in positions:
        pieces.append("N" * (value - previous))
        pieces.append("E")
        previous = value
    pieces.append("N" * (a - positions[-1]))
    return "".join(pieces)


def position_sequences(a: int, b: int) -> Iterator[tuple[int, ...]]:
    """Enumerate the finite E-position encoding for small regression tests."""
    assert a >= b >= 0

    def visit(j: int, previous: int, prefix: tuple[int, ...]):
        if j > b:
            yield prefix
            return
        for value in range(max(j, previous), a + 1):
            yield from visit(j + 1, value, prefix + (value,))

    yield from visit(1, 0, ())


def second_low_coefficient(a: int, b: int) -> int:
    """Coefficient of q^(m_b+1) in B_{a,b}; zero if there is no such term."""
    assert a >= b >= 0
    if b == 0 or a == b == 1:
        return 0
    return b if a > b else b - 1


def low_coefficient_formula(a: int, b: int, offset: int) -> int:
    """Stable low coefficients used in the general proof.

    Beyond the universal first two coefficients, formulas are supplied for
    b=1, for b=2 through offset a-2, and for b=3 through offset 3 when the
    upper bound x_3<=a does not truncate the count.  A ValueError marks an
    input outside the proved formula range rather than silently extrapolating.
    """
    assert a >= b >= 0 and offset >= 0
    maximum = a * b - minimum_inversion(b)
    if offset > maximum:
        return 0
    if offset == 0:
        return 1
    if offset == 1:
        return second_low_coefficient(a, b)
    if b == 0:
        return 0
    if b == 1:
        return 1
    if b == 2 and offset <= a - 2:
        return (offset + 3) // 2
    if b == 3 and offset <= 3 and a >= offset + 3:
        return (1, 3, 4, 6)[offset]
    raise ValueError(f"No stable low-coefficient formula for {(a, b, offset)}")


def verify_position_encoding(max_a: int = 8) -> dict[str, int]:
    words_checked = 0
    polynomials_checked = 0
    for a in range(max_a + 1):
        for b in range(a + 1):
            coefficients: dict[int, int] = {}
            for positions in position_sequences(a, b):
                word = word_from_positions(a, b, positions)
                assert e_position_encoding(word) == positions
                assert valley_components.inversion(word) == sum(positions)
                north = east = 0
                for step in word:
                    north += step == "N"
                    east += step == "E"
                    assert north >= east
                rank = sum(positions)
                coefficients[rank] = coefficients.get(rank, 0) + 1
                words_checked += 1
            expected = {
                index: value
                for index, value in enumerate(
                    valley_components.ballot_inv_coefficients(a, b)
                )
                if value
            }
            assert coefficients == expected
            polynomials_checked += 1
    return {
        "words_checked": words_checked,
        "polynomials_checked": polynomials_checked,
    }


def verify_low_coefficient_formulas(max_n: int = 16) -> int:
    checks = 0
    for n in range(1, max_n + 1):
        for e in range(n + 1):
            a, b = 2 * n - e, e
            polynomial = valley_components.ballot_inv_coefficients(a, b)
            minimum = minimum_inversion(b)
            for offset in range(0, min(8, len(polynomial) - minimum)):
                try:
                    actual = low_coefficient_formula(a, b, offset)
                except ValueError:
                    continue
                assert actual == polynomial[minimum + offset]
                checks += 1
    return checks


def truncated_shift_backtracking(n: int, degree: int) -> dict:
    """Exhaust all component minima through a fixed low degree.

    Domain value degree+1 is a sentinel meaning that the component starts
    above the truncated window.  Residual coefficients must stay nonnegative
    at every recursion step and vanish at a solution.  This uses no MILP and
    no target polynomial other than the central Gaussian marginal itself.
    """
    assert n >= 1 and degree >= 0
    gaussian = list(research.central_gaussian_coefficients(n))
    assert degree < len(gaussian)
    residual = gaussian[: degree + 1]
    polynomials = []
    for e in range(n + 1):
        full = valley_components.ballot_inv_coefficients(2 * n - e, e)
        polynomials.append(full[minimum_inversion(e) :])

    nodes = 0
    solutions: list[list[int]] = []

    def visit(e: int, current: list[int], chosen: list[int]) -> None:
        nonlocal nodes
        nodes += 1
        if e == n + 1:
            if not any(current):
                solutions.append(chosen)
            return
        polynomial = polynomials[e]
        for minimum_exponent in range(degree + 2):
            following = current
            if minimum_exponent <= degree:
                following = current.copy()
                possible = True
                stop = min(len(polynomial), degree + 1 - minimum_exponent)
                for offset in range(stop):
                    value = polynomial[offset]
                    if value:
                        index = minimum_exponent + offset
                        following[index] -= value
                        if following[index] < 0:
                            possible = False
                            break
                if not possible:
                    continue
            visit(e + 1, following, chosen + [minimum_exponent])

    visit(0, residual, [])
    return {
        "n": n,
        "degree": degree,
        "nodes": nodes,
        "solution_count": len(solutions),
        "solutions": solutions,
    }


def _target(n: int, degree: int) -> int:
    return research.central_gaussian_coefficients(n)[degree]


def branch_certificates(n: int) -> list[dict]:
    """Check every strict inequality at the end of the human proof branches."""
    assert n >= 4
    k = {
        e: second_low_coefficient(2 * n - e, e)
        for e in range(n + 1)
    }
    rows = []

    def add(branch: str, degree: int, lower_bound: int, note: str, **extra):
        target = _target(n, degree)
        row = {
            "branch": branch,
            "degree": degree,
            "lower_bound": lower_bound,
            "target": target,
            "strictly_exceeds": lower_bound > target,
            "note": note,
        }
        row.update(extra)
        assert lower_bound > target, row
        rows.append(row)

    # z=0: the e=0 singleton starts at zero.  If the component starting at
    # one is e=1, forced minima are x0,x1,x2=(0,1,2), with two further minima
    # at four.  Both have second coefficient at least three.
    add(
        "z=0,u=1",
        5,
        4 + 2 * min(k[e] for e in range(3, n + 1)),
        "Two non-singleton components forced to start at q^4 both contribute at q^5.",
    )

    # z=0 and u=2.  The n=5 branch survives through q^7; its exact residual
    # then forces x4=x5=8 at q^8 and yields two contributions 4 at q^9.
    if n == 4:
        add(
            "z=0,u=2",
            5,
            4 + min(k[e] for e in range(3, n + 1)),
            "The component forced to start at q^4 already contributes at least three at q^5.",
        )
    elif n == 5:
        forced = {0: 0, 1: 3, 2: 1, 3: 4}
        residual = list(research.central_gaussian_coefficients(n))
        for e, minimum_exponent in forced.items():
            polynomial = valley_components.ballot_inv_coefficients(2 * n - e, e)
            shift = minimum_exponent - minimum_inversion(e)
            for index, value in enumerate(polynomial):
                target_index = index + shift
                if 0 <= target_index < len(residual):
                    residual[target_index] -= value
        assert residual[8] == 2 and residual[9] == 4
        add(
            "z=0,u=2",
            9,
            _target(n, 9) - residual[9] + 2 * k[4],
            "Residuals at q^8,q^9 are 2,4; q^8 forces x4=x5=8, hence at least 8 at q^9.",
            residual_at_8=residual[8],
            residual_at_9=residual[9],
            required_at_9=2 * k[4],
        )
    else:
        add(
            "z=0,u=2",
            7,
            11 + 2 * min(k[e] for e in range(4, n + 1)),
            "Exactly two components start at q^6; each contributes at least four at q^7.",
        )

    # z=1 and the component beginning at q^2 is the e=0 singleton.  Two other
    # components begin at q^3; their two smallest possible second coefficients
    # are 2 and 3 because they are distinct.
    smallest_two = sorted(k[e] for e in range(2, n + 1))[:2]
    add(
        "z=1,u=0",
        4,
        1 + sum(smallest_two),
        "Two distinct components forced to start at q^3 contribute at least 2+3 at q^4.",
    )

    # Remaining z=1 branch: x1=0 and x2=2.  For n>=5 it forces x0=x3=4.
    if n == 4:
        add(
            "z=1,u=2",
            5,
            4 + min(k[e] for e in range(3, n + 1)),
            "At least one of the two q^4 minima is non-singleton and contributes at q^5.",
        )
    elif n == 5:
        add(
            "z=1,u=2",
            7,
            11 + min(k[e] for e in range(4, n + 1)),
            "Exactly one component starts at q^6 and contributes at least four at q^7.",
        )
    else:
        add(
            "z=1,u=2",
            7,
            11 + 3 * min(k[e] for e in range(4, n + 1)),
            "Exactly three components start at q^6; each contributes at least four at q^7.",
        )
    return rows


def build_analysis(max_branch_n: int = 20, max_backtrack_n: int = 10) -> dict:
    encoding = verify_position_encoding()
    coefficient_checks = verify_low_coefficient_formulas()
    branches = []
    for n in range(4, max_branch_n + 1):
        branches.extend({"n": n, **row} for row in branch_certificates(n))
    backtracking = []
    for n in range(4, max_backtrack_n + 1):
        degree = 5 if n == 4 else 9 if n == 5 else 7
        row = truncated_shift_backtracking(n, degree)
        assert row["solution_count"] == 0
        del row["solutions"]
        backtracking.append(row)
    return {
        "metadata": {
            "result": "No Gaussian fixed-E component shifts exist for any n>=4.",
            "proof": "Self-contained low-coefficient branch proof; see round 13 documentation.",
            "evidence_boundary": (
                "This rules out F=I+c_e as a Gaussian marginal. It does not rule out "
                "statistics varying nontrivially inside valley components or selective chain edges."
            ),
            "target_chain_decompositions_read": False,
            "integer_programming_used": False,
        },
        "position_encoding_regression": encoding,
        "low_coefficient_formula_checks": coefficient_checks,
        "branch_certificates": branches,
        "independent_truncated_backtracking": backtracking,
    }


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    subparsers = parser.add_subparsers(dest="command", required=True)
    verify_parser = subparsers.add_parser("verify")
    verify_parser.add_argument("--max-a", type=int, default=8)
    verify_parser.add_argument("--max-n", type=int, default=16)
    analyze_parser = subparsers.add_parser("analyze")
    analyze_parser.add_argument("--max-branch-n", type=int, default=20)
    analyze_parser.add_argument("--max-backtrack-n", type=int, default=10)
    analyze_parser.add_argument("--save", type=Path)
    args = parser.parse_args()

    if args.command == "verify":
        result = verify_position_encoding(args.max_a)
        result["low_coefficient_formula_checks"] = verify_low_coefficient_formulas(
            args.max_n
        )
        for n in range(4, 21):
            branch_certificates(n)
        result["branch_certificate_n_range"] = [4, 20]
        print(json.dumps(result, indent=2, ensure_ascii=False))
        return

    result = build_analysis(args.max_branch_n, args.max_backtrack_n)
    text = json.dumps(result, indent=2, ensure_ascii=False) + "\n"
    if args.save:
        args.save.write_text(text, encoding="utf-8")
    print(
        json.dumps(
            {
                "branch_certificates": len(result["branch_certificates"]),
                "backtracking": result["independent_truncated_backtracking"],
            },
            indent=2,
            ensure_ascii=False,
        )
    )


if __name__ == "__main__":
    main()
