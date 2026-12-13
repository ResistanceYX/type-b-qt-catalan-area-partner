"""Independent standard-library verifier for round 234; no project imports.

Exact one-particle window defect and two-particle obstruction.

The arbitrary-order results are proved by integer coordinate differences.  The
one-particle formula holds for every fixed exterior.  The fourteen-row symbolic
certificate for two particles uses direct bases at depths 2 and 3 and a uniform
coordinate proof for depths at least 4.  Finite checks are replay evidence, not
proof premises.  No saved target coefficients or solver are used.
"""
from __future__ import annotations

import argparse
import collections
from functools import lru_cache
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
    return [[key, counter[key]] for key in sorted(counter) if counter[key]]


def clean(counter: collections.Counter) -> collections.Counter:
    return collections.Counter({key: value for key, value in counter.items() if value})


def signed_difference(left: collections.Counter, right: collections.Counter) -> collections.Counter:
    answer = collections.Counter(left)
    answer.subtract(right)
    return clean(answer)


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
def zero_cuts(word: str) -> tuple[int, ...]:
    return tuple(index for index, value in enumerate(heights(word)) if value == 0)


@lru_cache(maxsize=None)
def dyck_components(word: str) -> tuple[str, ...]:
    require(depth(word) == 0, word)
    cuts = zero_cuts(word)
    return tuple(word[cuts[i]:cuts[i + 1]] for i in range(len(cuts) - 1))


@lru_cache(maxsize=None)
def dyck_words(n: int) -> tuple[str, ...]:
    return tuple(word for word in words(n) if depth(word) == 0)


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


def dyck_coordinates(word: str) -> tuple[int, ...]:
    require(depth(word) == 0 and word.count("0") == word.count("1"), word)
    return b_values(word)


def coordinate_shift(d: int, i: int) -> int:
    require(type(d) is int and d >= 0 and 0 <= i <= 2 * d, (d, i))
    return -i if i <= d else i - 2 * d


def inserted_coordinates(d: int, i: int, block: str) -> tuple[int, ...]:
    shift = coordinate_shift(d, i)
    return tuple(shift + value for value in dyck_coordinates(block))


def single_increment(d: int, i: int, block: str) -> int:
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


def configuration_U(d: int, factors) -> int:
    factors = tuple(factors)
    require(len(factors) == 2 * d + 1, (d, factors))
    for factor in factors:
        dyck_coordinates(factor)
    answer = d * d + sum(single_increment(d, i, factor)
                         for i, factor in enumerate(factors))
    answer += sum(pair_cross(d, i, factors[i], j, factors[j])
                  for i in range(len(factors)) for j in range(i + 1, len(factors)))
    return answer


def marked_polynomials(d: int, factors) -> tuple[collections.Counter, collections.Counter]:
    require(type(d) is int and d >= 1, d)
    factors = tuple(factors)
    require(len(factors) == 2 * d + 1, (d, factors))
    u = configuration_U(d, factors)
    a = len(dyck_components(factors[d]))
    b = len(dyck_components(factors[d - 1]))
    alpha = collections.Counter({u + mark: 1 for mark in range(a + 1)})
    returned = collections.Counter({u + a + mark: 1 for mark in range(b + 1)})
    return alpha, returned


def factor_configurations(slot_count: int, total: int):
    require(type(slot_count) is int and slot_count >= 0, slot_count)
    require(type(total) is int and total >= 0, total)
    factors = [""] * slot_count

    def visit(position: int, remaining: int):
        if position == slot_count:
            if remaining == 0:
                yield tuple(factors)
            return
        for size in range(remaining + 1):
            for block in dyck_words(size):
                factors[position] = block
                yield from visit(position + 1, remaining - size)
        factors[position] = ""

    yield from visit(0, total)


ROOT = Path(__file__).resolve().parents[1]
DEFAULT_WITNESS = ROOT / "见证" / "运输" / "oblomkov-raney-window-defect.json"
ROUND = 234
SECTION = 240
ONE_PARTICLE_DEPTHS = tuple(range(1, 6))
TWO_PARTICLE_REGRESSION_DEPTHS = tuple(range(4, 10))
PAIR_COUNTEREXAMPLE_DEPTHS = tuple(range(1, 9))
SMALL_BLOCKS = ("", "10", "1100", "1010")


def central_indices(d: int) -> dict[str, int | None]:
    require(type(d) is int and d >= 1, d)
    return {
        "P": d - 2 if d >= 2 else None,
        "R": d - 1,
        "C": d,
        "S": d + 1,
    }


def minimal_window(d: int) -> tuple[int, ...]:
    return tuple(index for index in central_indices(d).values() if index is not None)


def normalize_window(d: int, window) -> tuple[int, ...]:
    answer = tuple(sorted(set(window)))
    indices = central_indices(d)
    require(all(0 <= i <= 2 * d for i in answer), (d, answer))
    require(indices["R"] in answer and indices["C"] in answer, (d, answer))
    return answer


def complete_factors(d: int, window, inside, exterior=None) -> tuple[str, ...]:
    window = normalize_window(d, window)
    require(len(inside) == len(window), (window, inside))
    exterior = {} if exterior is None else dict(exterior)
    require(all(0 <= i <= 2 * d and i not in window for i in exterior), (d, window, exterior))
    factors = [""] * (2 * d + 1)
    for i, block in exterior.items():
        require(block in SMALL_BLOCKS or depth(block) == 0, (i, block))
        factors[i] = block
    for i, block in zip(window, inside):
        require(depth(block) == 0, (i, block))
        factors[i] = block
    return tuple(factors)


def exterior_configurations(d: int, window, max_total: int = 2):
    window = normalize_window(d, window)
    slots = tuple(i for i in range(2 * d + 1) if i not in window)
    for total in range(max_total + 1):
        for blocks in factor_configurations(len(slots), total):
            yield total, dict((i, block) for i, block in zip(slots, blocks) if block)


def window_sum(d: int, window, total: int, exterior=None):
    window = normalize_window(d, window)
    alpha = collections.Counter()
    returned = collections.Counter()
    rows = []
    for inside in factor_configurations(len(window), total):
        factors = complete_factors(d, window, inside, exterior)
        left, right = marked_polynomials(d, factors)
        alpha.update(left)
        returned.update(right)
        word = raney_rebuild(factors)
        require(depth(word) == d and raney_decomposition(word) == factors, (d, word, factors))
        require(statistics(word)["U"] == configuration_U(d, factors), (d, word))
        rows.append({"inside": inside, "factors": factors, "word": word,
                     "U": configuration_U(d, factors)})
    return alpha, returned, rows


def one_particle_certificate(d: int, window, exterior=None) -> dict:
    window = normalize_window(d, window)
    exterior = {} if exterior is None else dict(exterior)
    indices = central_indices(d)
    empty = complete_factors(d, window, ("",) * len(window), exterior)
    u0 = configuration_U(d, empty)
    chi = sum(len(dyck_components(empty[indices[name]]))
              for name in ("P", "S") if indices[name] is not None)
    alpha, returned, rows = window_sum(d, window, 1, exterior)
    difference = signed_difference(alpha, returned)
    expected = collections.Counter()
    expected[u0 + 2 * d] += 1
    expected[u0 + 2 * d + chi] -= 1
    expected = clean(expected)
    require(difference == expected, (d, window, exterior, difference, expected))
    central = precentral = cancelled = 0
    for row in rows:
        inside = dict(zip(window, row["inside"]))
        if inside[indices["C"]] == "10":
            central += 1
            require(row["U"] == u0 + 2 * d, (d, row, u0))
        elif inside[indices["R"]] == "10":
            precentral += 1
            require(row["U"] == u0 + 2 * d - 1 + chi, (d, row, u0, chi))
        else:
            cancelled += 1
            require(not inside[indices["C"]] and not inside[indices["R"]], (d, row))
    require((central, precentral, cancelled) == (1, 1, len(window) - 2),
            (d, central, precentral, cancelled))
    return {
        "d": d, "window": list(window),
        "exterior": [[i, exterior[i]] for i in sorted(exterior) if exterior[i]],
        "empty_window_U": u0, "chi": chi, "configuration_count": len(rows),
        "central_U": u0 + 2 * d, "precentral_U": u0 + 2 * d - 1 + chi,
        "cancelled_configurations": cancelled,
        "alpha_marked": sparse(alpha), "return_marked": sparse(returned),
        "actual_defect": sparse(difference), "formula_defect": sparse(expected),
        "exact_match": True,
        "zero_for_this_exterior": not difference,
        "contains_both_sensitive_neighbors": all(
            indices[name] is None or indices[name] in window for name in ("P", "S")),
    }


def one_particle_census() -> dict:
    certificates = []
    necessity = []
    for d in ONE_PARTICLE_DEPTHS:
        indices = central_indices(d)
        minimum = minimal_window(d)
        variants = [minimum, (indices["R"], indices["C"])]
        for name in ("P", "S"):
            if indices[name] is not None:
                variants.append(tuple(i for i in minimum if i != indices[name]))
        unique_variants = []
        for window in variants:
            normalized = normalize_window(d, window)
            if normalized not in unique_variants:
                unique_variants.append(normalized)
        for window in unique_variants:
            for exterior_total, exterior in exterior_configurations(d, window, 2):
                row = one_particle_certificate(d, window, exterior)
                row["exterior_total_Dyck_semicount"] = exterior_total
                certificates.append(row)
        for name in ("P", "S"):
            omitted = indices[name]
            if omitted is None:
                continue
            window = tuple(i for i in minimum if i != omitted)
            exterior = {omitted: "10"}
            row = one_particle_certificate(d, window, exterior)
            require(row["chi"] >= 1 and row["actual_defect"], (d, name, row))
            necessity.append({
                "d": d, "omitted_neighbor": name, "omitted_position": omitted,
                "window": list(window), "exterior": [[omitted, "10"]],
                "chi": row["chi"], "defect": row["actual_defect"],
                "nonzero": True,
            })
    minimal = [row for row in certificates
               if tuple(row["window"]) == minimal_window(row["d"])]
    require(minimal and all(not row["actual_defect"] for row in minimal),
            "minimal-window finite regression")
    return {
        "depths": list(ONE_PARTICLE_DEPTHS),
        "exterior_Dyck_semicounts": [0, 1, 2],
        "certificates": certificates,
        "necessity_counterexamples": necessity,
        "certificate_count": len(certificates),
        "minimal_window_certificate_count": len(minimal),
        "all_minimal_window_defects_vanish": True,
        "finite_checks_are_not_the_arbitrary_order_proof": True,
    }


def pair_window_counterexample(d: int) -> dict:
    """Two configurations, with exterior S=10, already obstruct the R,C window."""
    require(type(d) is int and d >= 1, d)
    indices = central_indices(d)
    window = (indices["R"], indices["C"])
    exterior = {indices["S"]: "10"}
    alpha, returned, rows = window_sum(d, window, 1, exterior)
    require(len(rows) == 2, (d, rows))
    u = d * d + 4 * d - 2
    require([row["U"] for row in rows] == [u, u], (d, rows, u))
    expected_alpha = collections.Counter({u: 2, u + 1: 1})
    expected_return = collections.Counter({u: 1, u + 1: 2})
    require(alpha == expected_alpha and returned == expected_return, (d, alpha, returned))
    difference = signed_difference(alpha, returned)
    require(difference == collections.Counter({u: 1, u + 1: -1}), (d, difference))
    return {
        "d": d, "window": list(window), "exterior_S": "10",
        "configurations": [
            {"R_C_S": [row["factors"][indices["R"]], row["factors"][indices["C"]],
                       row["factors"][indices["S"]]],
             "word": row["word"], "U": row["U"]}
            for row in rows
        ],
        "common_U": u, "alpha_marked": sparse(alpha),
        "return_marked": sparse(returned), "defect": sparse(difference),
        "arbitrary_d_formula": "u=d^2+4d-2; A=2x^u+x^(u+1); B=x^u+2x^(u+1); A-B=x^u-x^(u+1)",
    }


class Quadratic:
    """Integer c+l*d+q*d^2 arithmetic; this is not fitting or solving."""
    __slots__ = ("c", "l", "q")

    def __init__(self, c: int = 0, l: int = 0, q: int = 0):
        self.c, self.l, self.q = c, l, q

    def __add__(self, other):
        return Quadratic(self.c + other.c, self.l + other.l, self.q + other.q)

    def __radd__(self, other):
        return self if other == 0 else self + other

    def __neg__(self):
        return Quadratic(-self.c, -self.l, -self.q)

    def __sub__(self, other):
        return self + -other

    def evaluate(self, d: int) -> int:
        return self.c + self.l * d + self.q * d * d

    def triple(self) -> list[int]:
        return [self.c, self.l, self.q]


SMALL_COORDINATES = {
    "": (),
    "10": (1,),
    "1100": (1, 2),
    "1010": (1, 1),
}
SMALL_INTERNAL_U = {"": 0, "10": 0, "1100": 0, "1010": 1}


def count_range(values, low: int, high: int) -> int:
    return sum(low <= value <= high for value in values)


def small_symbolic_U(configuration) -> Quadratic:
    """Uniform coordinate certificate for d>=4; offsets are relative to C=d."""
    answer = Quadratic(q=1)
    coordinates = []
    for offset, block in configuration:
        require(block in SMALL_COORDINATES, (offset, block))
        constants = [abs(offset) + value for value in SMALL_COORDINATES[block]]
        require(all(value <= 4 for value in constants), (offset, block, constants))
        coordinates.append((offset, constants))
        answer += Quadratic(c=SMALL_INTERNAL_U[block])
        s = max(0, offset)
        for constant in constants:
            # x=-d+constant.  For d>=4, x<=0; all coordinate comparisons
            # below are obtained by cancelling the common -d, not by fitting.
            answer += Quadratic(c=1 - 2 * constant, l=2)
            if offset <= 0:
                answer += Quadratic(c=count_range(
                    (constant, constant - 1), 1, 4))
            else:
                answer += Quadratic(c=count_range(
                    (constant, constant + 1), 1, s))
                answer += Quadratic(c=count_range(
                    (constant, constant - 1), s + 1, 4))
    for p, (offset, left) in enumerate(coordinates):
        for other_offset, right in coordinates[p + 1:]:
            require(offset < other_offset, (configuration, offset, other_offset))
            answer += Quadratic(c=sum(x - y in (0, 1)
                                      for x in left for y in right))
    return answer


def two_particle_quadruples() -> tuple[tuple[str, str, str, str], ...]:
    return factor_configurations(4, 2)


def symbolic_two_particle_rows() -> list[dict]:
    rows = []
    for quad in two_particle_quadruples():
        configuration = list(zip((-2, -1, 0, 1), quad)) + [(2, "10")]
        weight = small_symbolic_U(configuration)
        require(weight.l == 6 and weight.q == 1, (quad, weight.triple()))
        k = weight.c
        a = len(dyck_components(quad[2]))
        b = len(dyck_components(quad[1]))
        rows.append({
            "P_R_C_S": list(quad), "fixed_T": "10",
            "U_minus_d2_minus_6d": k,
            "U_quadratic_c_l_q": weight.triple(),
            "a_c_C": a, "b_c_R": b,
            "alpha_exponent_offsets": [k + mark for mark in range(a + 1)],
            "return_exponent_offsets": [k + a + mark for mark in range(b + 1)],
            "proof_branch": "uniform integer coordinates for d>=4",
        })
    require(len(rows) == 14, len(rows))
    return rows


def offsets_to_polynomial(d: int, offsets) -> collections.Counter:
    base = d * d + 6 * d
    answer = collections.Counter()
    for offset in offsets:
        answer[base + offset] += 1
    return answer


def symbolic_two_particle_certificate() -> dict:
    rows = symbolic_two_particle_rows()
    alpha = collections.Counter()
    returned = collections.Counter()
    for row in rows:
        for offset in row["alpha_exponent_offsets"]:
            alpha[offset] += 1
        for offset in row["return_exponent_offsets"]:
            returned[offset] += 1
    difference = signed_difference(alpha, returned)
    expected = collections.Counter({-6: 1, -5: -1})
    require(difference == expected, (difference, expected))
    return {
        "row_count": len(rows), "rows": rows,
        "alpha_offset_coefficients": sparse(alpha),
        "return_offset_coefficients": sparse(returned),
        "defect_offset_coefficients": sparse(difference),
        "expected_defect_offset_coefficients": sparse(expected),
        "base": "d^2+6d", "defect": "x^(d^2+6d-6)-x^(d^2+6d-5)",
        "symbolic_sum_is_exact_integer_arithmetic": True,
        "finite_interpolation_used": False,
    }


def direct_two_particle_certificate(d: int) -> dict:
    require(type(d) is int and d >= 2, d)
    indices = central_indices(d)
    window = minimal_window(d)
    require(len(window) == 4, (d, window))
    exterior = {d + 2: "10"}
    alpha = collections.Counter()
    returned = collections.Counter()
    rows = []
    for quad in two_particle_quadruples():
        factors = complete_factors(d, window, quad, exterior)
        left, right = marked_polynomials(d, factors)
        alpha.update(left)
        returned.update(right)
        word = raney_rebuild(factors)
        require(depth(word) == d and raney_decomposition(word) == factors, (d, word))
        require(statistics(word)["U"] == configuration_U(d, factors), (d, word))
        rows.append({"P_R_C_S": list(quad), "word": word,
                     "U": configuration_U(d, factors)})
    difference = signed_difference(alpha, returned)
    base = d * d + 6 * d
    expected = collections.Counter({base - 6: 1, base - 5: -1})
    require(difference == expected, (d, difference, expected))
    return {
        "d": d, "window": list(window), "fixed_exterior": [[d + 2, "10"]],
        "rows": rows, "alpha_marked": sparse(alpha),
        "return_marked": sparse(returned), "defect": sparse(difference),
        "expected_defect": sparse(expected), "exact_match": True,
    }


def symbolic_regression(d: int) -> dict:
    require(d >= 4, d)
    direct = direct_two_particle_certificate(d)
    symbolic = symbolic_two_particle_certificate()
    alpha = collections.Counter()
    returned = collections.Counter()
    for row, direct_row in zip(symbolic["rows"], direct["rows"]):
        require(row["P_R_C_S"] == direct_row["P_R_C_S"], (d, row, direct_row))
        c, l, q = row["U_quadratic_c_l_q"]
        require(c + l * d + q * d * d == direct_row["U"], (d, row, direct_row))
        alpha.update(offsets_to_polynomial(d, row["alpha_exponent_offsets"]))
        returned.update(offsets_to_polynomial(d, row["return_exponent_offsets"]))
    require(sparse(alpha) == direct["alpha_marked"], (d, "alpha regression"))
    require(sparse(returned) == direct["return_marked"], (d, "return regression"))
    return {
        "d": d, "fourteen_symbolic_weights_match_direct_coordinates": True,
        "marked_polynomials_match": True, "defect": direct["defect"],
        "finite_regression_not_proof_premise": True,
    }


def low_depth_exception() -> dict:
    direct = direct_two_particle_certificate(2)
    row = next(row for row in direct["rows"]
               if row["P_R_C_S"] == ["1100", "", "", ""])
    symbolic_row = next(row for row in symbolic_two_particle_rows()
                        if row["P_R_C_S"] == ["1100", "", "", ""])
    formal = 2 * 2 + 6 * 2 + symbolic_row["U_minus_d2_minus_6d"]
    require(row["U"] == 7 and formal == 6, (row, formal))
    return {
        "d": 2, "P_R_C_S": ["1100", "", "", ""],
        "actual_U": row["U"], "uniform_d_ge_4_formula_would_give": formal,
        "reason": "At d=2 a coordinate comparison crosses zero; the uniform d>=4 sign branch is not applicable.",
        "handled_by": "direct exceptional bases d=2,3",
        "final_defect_still": direct["defect"],
    }


def build_analysis() -> dict:
    one = one_particle_census()
    pair_examples = [pair_window_counterexample(d) for d in PAIR_COUNTEREXAMPLE_DEPTHS]
    symbolic = symbolic_two_particle_certificate()
    bases = [direct_two_particle_certificate(d) for d in (2, 3)]
    regressions = [symbolic_regression(d) for d in TWO_PARTICLE_REGRESSION_DEPTHS]
    exception = low_depth_exception()
    return {
        "metadata": {
            "witness_kind": "oblomkov-raney-window-defect-round234-v1",
            "round": ROUND, "section": SECTION, "date": "2026-12-12",
            "title": "Exact Raney window defect and the two-particle recursion boundary",
            "construction_reads_target_coefficients": False,
            "target_file_read": False, "saved_target_compared": False,
            "solver_used": False, "external_symbolic_package_used_in_certificate": False,
            "old_formal_witnesses_modified": False,
            "github_uploaded": False, "update_package_created": False,
            "full_repository_tests_run": False, "next_round_started": False,
            "natural_area_partner_constructed": False, "original_problem_solved": False,
            "general_marginal_theorem_proved": False, "U_depth_recurrence_proved": False,
            "general_q_Raney_identities_proved": False,
            "one_particle_window_defect_proved": True,
            "minimal_universal_one_particle_window_characterized": True,
            "two_particle_four_window_obstruction_proved": True,
            "general_two_particle_recursion_disproved": False,
            "fixed_four_window_two_particle_recursion_disproved": True,
        },
        "arbitrary_order_results": {
            "one_particle_defect": "For every window W containing R,C and every fixed exterior E, with total inside Dyck semilength one, A_W,E^(1)-B_W,E^(1)=x^(U0+2d)(1-x^chi), chi=c(P)+c(S) in the empty-window configuration.",
            "noncancelling_weights": "The central insertion has U_C=U0+2d; the precentral insertion has U_R=U0+2d-1+chi. Every other one-particle position contributes x^u to both candidates.",
            "minimal_window": "A universal one-particle window must contain every existing P=D_(d-2) and S=D_(d+1), in addition to R,C. Thus W0={d-2,d-1,d,d+1} intersected with existing positions is necessary and sufficient.",
            "necessity": "If an existing P or S is omitted, fixing that exterior block to 10 gives chi>=1 and a nonzero defect for arbitrary d.",
            "pair_window_counterexample": "With window R,C and exterior S=10, the two inside-one-particle configurations have common u=d^2+4d-2 and A-B=x^u-x^(u+1).",
            "two_particle_obstruction": "For every d>=2, in window P,R,C,S with fixed exterior T=D_(d+2)=10 and inside Dyck semilength two, the fourteen-configuration sum has A-B=x^(d^2+6d-6)-x^(d^2+6d-5).",
            "two_particle_proof_branches": "Depths 2,3 are direct exceptional bases. For d>=4 every new coordinate is -d+c with bounded integer c; cancelling -d gives the recorded exact quadratic for each of fourteen rows. No interpolation is used.",
            "proof_location": "文档/定理/OblomkovRaney窗口缺陷与递归边界.md, Theorems 240.1--240.3",
        },
        "one_particle_finite_replay": one,
        "pair_window_counterexamples": pair_examples,
        "two_particle_symbolic_certificate": symbolic,
        "two_particle_direct_bases": bases,
        "two_particle_symbolic_regressions": regressions,
        "depth_two_coordinate_exception": exception,
        "minimal_depth_one_example": pair_examples[0],
        "evidence_summary": {
            "one_particle_depths": list(ONE_PARTICLE_DEPTHS),
            "one_particle_certificates": one["certificate_count"],
            "one_particle_minimal_window_certificates": one["minimal_window_certificate_count"],
            "one_particle_necessity_counterexamples": len(one["necessity_counterexamples"]),
            "pair_counterexample_depths": list(PAIR_COUNTEREXAMPLE_DEPTHS),
            "two_particle_rows": symbolic["row_count"],
            "two_particle_direct_base_depths": [2, 3],
            "two_particle_symbolic_regression_depths": list(TWO_PARTICLE_REGRESSION_DEPTHS),
            "arbitrary_order_theorems_depend_on_finite_replay": False,
            "general_q_Raney_candidates_remain_unproved": True,
            "general_recursive_interface_remains_open": True,
            "fixed_four_window_is_not_a_two_particle_operator": True,
        },
        "scope_boundary": "The one-particle defect and minimal universal window are proved for arbitrary depth and arbitrary fixed exterior. The explicit two-particle obstruction proves only that this same four-window cannot be used unchanged as a two-particle recursion operator; it does not disprove either general q-Raney candidate or every larger-window recursion. No general identity, four-branch recurrence, original problem, package, upload, full-repository test run, or next round is claimed.",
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
