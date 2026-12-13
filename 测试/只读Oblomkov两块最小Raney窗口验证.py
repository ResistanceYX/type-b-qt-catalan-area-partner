"""Independent standard-library verifier for round 235; no project imports.

The inclusion-minimal universal two-particle Raney window.  Eight exact
coordinate pairings and an exterior-coordinate barrier prove the six-window
identity; six explicit omission defects prove inclusion minimality.  Finite
replays are regression evidence only.  No saved targets or solver are used.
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
DEFAULT_WITNESS = ROOT / "见证" / "运输" / "oblomkov-raney-two-particle-window.json"
ROUND = 235
SECTION = 241
PAIR_REPLAY_DEPTHS = tuple(range(3, 7))
NECESSITY_REGRESSION_DEPTHS = tuple(range(5, 10))
OFFSETS = (-3, -2, -1, 0, 1, 2)
SMALL_COORDINATES = {
    "": (),
    "10": (1,),
    "1100": (1, 2),
    "1010": (1, 1),
}
SMALL_INTERNAL_U = {"": 0, "10": 0, "1100": 0, "1010": 1}


def two_window_offsets(d: int) -> tuple[int, ...]:
    require(type(d) is int and d >= 1, d)
    return tuple(offset for offset in OFFSETS if 0 <= d + offset <= 2 * d)


def offset_factors(d: int, offsets, inside, exterior=None):
    offsets = tuple(offsets)
    require(len(offsets) == len(inside), (offsets, inside))
    exterior = {} if exterior is None else dict(exterior)
    factors = [""] * (2 * d + 1)
    for offset, block in exterior.items():
        require(0 <= d + offset <= 2 * d and offset not in offsets, (d, offset, offsets))
        require(depth(block) == 0, (offset, block))
        factors[d + offset] = block
    for offset, block in zip(offsets, inside):
        require(0 <= d + offset <= 2 * d and depth(block) == 0, (d, offset, block))
        factors[d + offset] = block
    return tuple(factors)


def offset_window_sum(d: int, offsets, total: int, exterior=None, direct_check: bool = True):
    offsets = tuple(offsets)
    alpha = collections.Counter()
    returned = collections.Counter()
    rows = []
    for inside in factor_configurations(len(offsets), total):
        factors = offset_factors(d, offsets, inside, exterior)
        left, right = marked_polynomials(d, factors)
        alpha.update(left)
        returned.update(right)
        u = configuration_U(d, factors)
        if direct_check:
            word = raney_rebuild(factors)
            require(depth(word) == d and raney_decomposition(word) == factors, (d, word))
            require(statistics(word)["U"] == u, (d, word))
        rows.append({"inside": inside, "U": u, "factors": factors})
    return alpha, returned, rows


def polynomial_at_base(d: int, linear: int, offsets) -> collections.Counter:
    base = d * d + linear * d
    answer = collections.Counter()
    for offset, coefficient in offsets:
        answer[base + offset] += coefficient
    return clean(answer)


CONFIG = {
    "LC": ("10", "", "", "10", "", ""),
    "LR": ("10", "", "10", "", "", ""),
    "CT": ("", "", "", "10", "", "10"),
    "RT": ("", "", "10", "", "", "10"),
    "PC": ("", "10", "", "10", "", ""),
    "R1100": ("", "", "1100", "", "", ""),
    "CS": ("", "", "", "10", "10", ""),
    "PR": ("", "10", "10", "", "", ""),
    "C1100": ("", "", "", "1100", "", ""),
    "RS": ("", "", "10", "", "10", ""),
    "CR": ("", "", "10", "10", "", ""),
    "R1010": ("", "", "1010", "", "", ""),
    "C1010": ("", "", "", "1010", "", ""),
}

# X contributes one positive term at U(X)+alpha and Y one negative term at
# U(Y)+beta.  Together these sixteen terms are exactly the signed defects of
# the thirteen configurations with nonempty R or C.
PAIR_SPECS = (
    ("left_boundary", "LC", "LR", 0, 1),
    ("right_boundary", "CT", "RT", 0, 1),
    ("primitive_R_to_PC", "PC", "R1100", 0, 1),
    ("P_and_S_exchange", "CS", "PR", 0, 1),
    ("primitive_C_to_RS", "C1100", "RS", 0, 1),
    ("split_R_first", "CR", "R1010", 0, 1),
    ("split_R_second", "C1010", "R1010", 0, 2),
    ("split_C_second", "C1010", "CR", 1, 2),
)


def direct_pairing_certificate(d: int, exterior=None) -> dict:
    require(d >= 3, d)
    exterior = {} if exterior is None else dict(exterior)
    offsets = OFFSETS
    alpha, returned, rows = offset_window_sum(d, offsets, 2, exterior)
    difference = signed_difference(alpha, returned)
    residual_terms = []
    active = inactive = 0
    for row in rows:
        config = tuple(row["inside"])
        if not config[2] and not config[3]:
            inactive += 1
            continue
        active += 1
        a = len(dyck_components(config[3]))
        b = len(dyck_components(config[2]))
        local_alpha = collections.Counter({row["U"] + mark: 1 for mark in range(a + 1)})
        local_returned = collections.Counter({row["U"] + a + mark: 1
                                              for mark in range(b + 1)})
        for exponent, coefficient in signed_difference(local_alpha, local_returned).items():
            require(abs(coefficient) == 1, (d, config, exponent, coefficient))
            residual_terms.append((config, exponent, coefficient))
    weights = {}
    for name, config in CONFIG.items():
        weights[name] = configuration_U(d, offset_factors(d, offsets, config, exterior))
    paired_terms = []
    pair_rows = []
    for name, left, right, mark_left, mark_right in PAIR_SPECS:
        u_left, u_right = weights[left], weights[right]
        paired_terms.append((CONFIG[left], u_left + mark_left, 1))
        paired_terms.append((CONFIG[right], u_right + mark_right, -1))
        pair_rows.append({
            "pair": name, "positive_configuration": left,
            "negative_configuration": right,
            "positive_U_plus_mark": u_left + mark_left,
            "negative_U_plus_mark": u_right + mark_right,
            "equal": u_left + mark_left == u_right + mark_right,
        })
    require(sorted(residual_terms) == sorted(paired_terms),
            (d, exterior, "sixteen-term pair accounting"))
    require((len(rows), inactive, active, len(residual_terms)) == (27, 14, 13, 16),
            (d, exterior, len(rows), inactive, active, len(residual_terms)))
    require(all(row["equal"] for row in pair_rows), (d, exterior, pair_rows))
    require(not difference, (d, exterior, difference))
    return {
        "d": d, "exterior": [[offset, exterior[offset]] for offset in sorted(exterior)],
        "configuration_count": len(rows),
        "individually_cancelling_configuration_count": inactive,
        "active_configuration_count": active,
        "matched_signed_term_count": len(residual_terms),
        "matched_pair_count": len(pair_rows), "pairs": pair_rows,
        "defect": sparse(difference), "identity_holds": True,
    }


class Quadratic:
    """Exact c+l*d+q*d^2 arithmetic, never polynomial fitting."""
    __slots__ = ("c", "l", "q")

    def __init__(self, c: int = 0, l: int = 0, q: int = 0):
        self.c, self.l, self.q = c, l, q

    def __add__(self, other):
        return Quadratic(self.c + other.c, self.l + other.l, self.q + other.q)

    def __radd__(self, other):
        return self if other == 0 else self + other

    def __sub__(self, other):
        return Quadratic(self.c - other.c, self.l - other.l, self.q - other.q)

    def evaluate(self, d: int) -> int:
        return self.c + self.l * d + self.q * d * d

    def triple(self) -> list[int]:
        return [self.c, self.l, self.q]


def count_range(values, low: int, high: int) -> int:
    return sum(low <= value <= high for value in values)


def small_symbolic_U(configuration) -> Quadratic:
    """Coordinate proof valid when d is at least the largest coordinate constant."""
    answer = Quadratic(q=1)
    coordinates = []
    all_constants = [abs(offset) + value for offset, block in configuration
                     for value in SMALL_COORDINATES[block]]
    bound = max(all_constants, default=0)
    for offset, block in configuration:
        require(block in SMALL_COORDINATES, (offset, block))
        constants = [abs(offset) + value for value in SMALL_COORDINATES[block]]
        coordinates.append((offset, constants))
        answer += Quadratic(c=SMALL_INTERNAL_U[block])
        s = max(0, offset)
        for constant in constants:
            answer += Quadratic(c=1 - 2 * constant, l=2)
            if offset <= 0:
                answer += Quadratic(c=count_range((constant, constant - 1), 1, bound))
            else:
                answer += Quadratic(c=count_range((constant, constant + 1), 1, s))
                answer += Quadratic(c=count_range((constant, constant - 1), s + 1, bound))
    for p, (offset, left) in enumerate(coordinates):
        for other_offset, right in coordinates[p + 1:]:
            require(offset < other_offset, (configuration, offset, other_offset))
            answer += Quadratic(c=sum(x - y in (0, 1) for x in left for y in right))
    return answer


def constant_targets(config, side: str) -> collections.Counter:
    """External coordinates which would cross, after cancelling the common -d."""
    answer = collections.Counter()
    for offset, block in zip(OFFSETS, config):
        for constant in SMALL_COORDINATES[block]:
            value = abs(offset) + constant
            if side == "left":
                answer[value] += 1
                answer[value + 1] += 1
            elif side == "right":
                answer[value] += 1
                answer[value - 1] += 1
            else:
                raise VerificationError(side)
    return answer


def coordinate_constant_bound(configuration) -> int:
    return max((abs(offset) + value for offset, block in configuration
                for value in SMALL_COORDINATES[block]), default=0)


def symbolic_pairing_certificate() -> dict:
    configurations = list(factor_configurations(len(OFFSETS), 2))
    require(len(configurations) == 27, len(configurations))
    active_configurations = [config for config in configurations if config[2] or config[3]]
    inactive = len(configurations) - len(active_configurations)
    active = len(active_configurations)
    weights = {config: small_symbolic_U(list(zip(OFFSETS, config)))
               for config in active_configurations}
    maximum_bound = max(coordinate_constant_bound(zip(OFFSETS, config))
                        for config in active_configurations)
    require(maximum_bound <= 4, maximum_bound)
    full_alpha = collections.Counter()
    full_returned = collections.Counter()
    residual_terms = []
    for config in active_configurations:
        weight = weights[config]
        a = len(dyck_components(config[3]))
        b = len(dyck_components(config[2]))
        local_alpha = collections.Counter({
            (weight.c + mark, weight.l, weight.q): 1 for mark in range(a + 1)})
        local_returned = collections.Counter({
            (weight.c + a + mark, weight.l, weight.q): 1 for mark in range(b + 1)})
        full_alpha.update(local_alpha)
        full_returned.update(local_returned)
        for exponent, coefficient in signed_difference(local_alpha, local_returned).items():
            require(abs(coefficient) == 1, (config, exponent, coefficient))
            residual_terms.append((config, exponent, coefficient))
    rows = []
    paired_terms = []
    for name, left, right, mark_left, mark_right in PAIR_SPECS:
        u_left = weights[CONFIG[left]]
        u_right = weights[CONFIG[right]]
        left_exponent = (u_left.c + mark_left, u_left.l, u_left.q)
        right_exponent = (u_right.c + mark_right, u_right.l, u_right.q)
        paired_terms.append((CONFIG[left], left_exponent, 1))
        paired_terms.append((CONFIG[right], right_exponent, -1))
        weight_difference = u_left - u_right
        require(weight_difference.l == 0 and weight_difference.q == 0,
                (name, weight_difference.triple()))
        require(weight_difference.c == mark_right - mark_left,
                (name, weight_difference.triple(), mark_left, mark_right))
        target_row = {}
        for side, bound in (("left", 4), ("right", 3)):
            first = constant_targets(CONFIG[left], side)
            second = constant_targets(CONFIG[right], side)
            differing = [value for value in set(first) | set(second)
                         if first[value] != second[value]]
            maximum = max(differing, default=-10**9)
            require(maximum <= bound, (name, side, maximum, bound))
            target_row[side + "_max_differing_constant"] = maximum
            target_row[side + "_external_minimum_constant"] = bound + 1
        rows.append({
            "pair": name, "positive_configuration": left,
            "negative_configuration": right,
            "left_U_c_l_q": u_left.triple(), "right_U_c_l_q": u_right.triple(),
            "alpha": mark_left, "beta": mark_right,
            "symbolic_weight_identity": True,
            **target_row,
        })
    require(sorted(residual_terms) == sorted(paired_terms),
            "symbolic sixteen-term pair accounting")
    require((inactive, active, len(residual_terms)) == (14, 13, 16),
            (inactive, active, len(residual_terms)))
    require(not signed_difference(full_alpha, full_returned),
            "symbolic six-window defect")
    return {
        "proof_branch": "d=3 direct base; d>=4 exact symbolic coordinates",
        "configuration_count": len(configurations),
        "individually_cancelling_configuration_count": inactive,
        "active_configuration_count": active,
        "matched_signed_term_count": len(residual_terms),
        "maximum_internal_coordinate_constant": maximum_bound,
        "active_signed_terms_match_pair_specs": True,
        "pair_count": len(rows), "rows": rows,
        "left_exterior_rule": "For every left exterior position d-r with r>=4, every Dyck coordinate is -d+c with c>=r+1>=5; all target discrepancies have c<=4.",
        "right_exterior_rule": "For every right exterior position d+s with s>=3, every Dyck coordinate is -d+c with c>=s+1>=4; all target discrepancies have c<=3.",
        "arbitrary_exterior_cross_difference_vanishes": True,
        "symbolic_defect_is_zero": True,
        "finite_interpolation_used": False,
    }


NECESSITY_EXPECTED = {
    -3: (6, [[-7, 1], [-6, -1]]),
    -2: (4, [[-3, -1], [-2, 1]]),
    -1: (4, [[-5, 1], [-4, 1], [-3, 1], [-2, 1], [-1, 1], [1, 1], [2, 1]]),
    0: (4, [[-5, -1], [-4, -1], [-3, -1], [-2, -1], [-1, -1], [0, -1], [1, -1]]),
    1: (4, [[-2, -1], [-1, 1]]),
    2: (6, [[-6, 1], [-5, -1]]),
}


def necessity_exterior(offset: int) -> dict:
    return {offset: "10"} if offset in (-3, 2) else {}


def direct_necessity_certificate(d: int, offset: int) -> dict:
    require(d >= 3 and offset in OFFSETS, (d, offset))
    window = tuple(value for value in OFFSETS if value != offset)
    exterior = necessity_exterior(offset)
    alpha, returned, rows = offset_window_sum(d, window, 2, exterior)
    difference = signed_difference(alpha, returned)
    linear, expected_offsets = NECESSITY_EXPECTED[offset]
    expected = polynomial_at_base(d, linear, expected_offsets)
    require(difference == expected, (d, offset, difference, expected))
    return {
        "d": d, "omitted_offset": offset, "window_offsets": list(window),
        "exterior": [[key, value] for key, value in sorted(exterior.items())],
        "configuration_count": len(rows), "base": f"d^2+{linear}d",
        "actual_defect": sparse(difference),
        "expected_relative_defect": expected_offsets,
        "nonzero": bool(difference), "exact_match": True,
    }


def symbolic_necessity_certificate(offset: int) -> dict:
    require(offset in OFFSETS, offset)
    window = tuple(value for value in OFFSETS if value != offset)
    exterior = necessity_exterior(offset)
    linear, expected_offsets = NECESSITY_EXPECTED[offset]
    alpha = collections.Counter()
    returned = collections.Counter()
    rows = []
    maximum_bound = 0
    for inside in factor_configurations(len(window), 2):
        configuration = list(zip(window, inside)) + list(exterior.items())
        configuration.sort()
        maximum_bound = max(maximum_bound, coordinate_constant_bound(configuration))
        weight = small_symbolic_U(configuration)
        require(weight.l == linear and weight.q == 1,
                (offset, inside, weight.triple(), linear))
        blocks = dict(zip(window, inside))
        a = len(dyck_components(blocks.get(0, "")))
        b = len(dyck_components(blocks.get(-1, "")))
        for mark in range(a + 1):
            alpha[weight.c + mark] += 1
        for mark in range(b + 1):
            returned[weight.c + a + mark] += 1
        rows.append({
            "inside": list(inside), "U_c_l_q": weight.triple(),
            "a_c_C": a, "b_c_R": b,
        })
    require(maximum_bound <= 5, (offset, maximum_bound))
    difference = signed_difference(alpha, returned)
    expected = clean(collections.Counter(dict(expected_offsets)))
    require(difference == expected, (offset, difference, expected))
    return {
        "omitted_offset": offset, "window_offsets": list(window),
        "maximum_coordinate_constant": maximum_bound,
        "exterior": [[key, value] for key, value in sorted(exterior.items())],
        "proof_branch": "d>=5 exact symbolic coordinates; d=3,4 direct bases",
        "row_count": len(rows), "rows": rows,
        "alpha_relative_coefficients": sparse(alpha),
        "return_relative_coefficients": sparse(returned),
        "actual_relative_defect": sparse(difference),
        "expected_relative_defect": expected_offsets,
        "base": f"d^2+{linear}d", "nonzero": True,
        "finite_interpolation_used": False,
    }


def necessity_regression(d: int) -> dict:
    require(d >= 5, d)
    rows = []
    for offset in OFFSETS:
        direct = direct_necessity_certificate(d, offset)
        symbolic = symbolic_necessity_certificate(offset)
        window = tuple(value for value in OFFSETS if value != offset)
        exterior = necessity_exterior(offset)
        direct_rows = offset_window_sum(d, window, 2, exterior)[2]
        require(len(direct_rows) == symbolic["row_count"] == 20,
                (d, offset, len(direct_rows)))
        for direct_row, symbolic_row in zip(direct_rows, symbolic["rows"]):
            require(list(direct_row["inside"]) == symbolic_row["inside"],
                    (d, offset, direct_row, symbolic_row))
            c, l, q = symbolic_row["U_c_l_q"]
            require(c + l * d + q * d * d == direct_row["U"],
                    (d, offset, direct_row, symbolic_row))
        rows.append({"omitted_offset": offset, "twenty_weights_match": True,
                     "defect": direct["actual_defect"]})
    return {"d": d, "six_cases": rows,
            "all_120_symbolic_weights_match_direct_coordinates": True,
            "finite_regression_not_proof_premise": True}


def low_depth_full_window_certificate(d: int) -> dict:
    require(d in (1, 2), d)
    offsets = tuple(range(-d, d + 1))
    alpha, returned, rows = offset_window_sum(d, offsets, 2)
    require(alpha == returned, (d, alpha, returned))
    necessity = []
    for omitted in offsets:
        window = tuple(value for value in offsets if value != omitted)
        left, right, _ = offset_window_sum(d, window, 2, {omitted: "10"})
        difference = signed_difference(left, right)
        require(difference, (d, omitted, "missing minimal-window obstruction"))
        necessity.append({"omitted_offset": omitted, "exterior": [[omitted, "10"]],
                          "defect": sparse(difference), "nonzero": True})
    return {
        "d": d, "full_window_offsets": list(offsets),
        "configuration_count": len(rows), "alpha_marked": sparse(alpha),
        "return_marked": sparse(returned), "identity_holds": True,
        "omission_certificates": necessity,
        "proof_branch": "direct exceptional full-window base",
    }


def exterior_offset_configurations(d: int, max_total: int = 3):
    outside = tuple(offset for offset in range(-d, d + 1) if offset not in OFFSETS)
    for total in range(max_total + 1):
        for blocks in factor_configurations(len(outside), total):
            yield total, {offset: block for offset, block in zip(outside, blocks) if block}


def arbitrary_exterior_replay() -> dict:
    certificates = []
    for d in PAIR_REPLAY_DEPTHS:
        for total, exterior in exterior_offset_configurations(d, 3):
            row = direct_pairing_certificate(d, exterior)
            certificates.append({
                "d": d, "exterior_total": total,
                "exterior": row["exterior"],
                "configuration_count": row["configuration_count"],
                "matched_pair_count": row["matched_pair_count"],
                "defect": row["defect"], "identity_holds": True,
            })
    return {
        "depths": list(PAIR_REPLAY_DEPTHS), "maximum_exterior_semicount": 3,
        "certificate_count": len(certificates), "certificates": certificates,
        "all_identities_hold": True,
        "finite_replay_not_arbitrary_exterior_proof": True,
    }


def build_analysis() -> dict:
    symbolic_pairs = symbolic_pairing_certificate()
    direct_three = direct_pairing_certificate(3)
    low = [low_depth_full_window_certificate(d) for d in (1, 2)]
    replay = arbitrary_exterior_replay()
    symbolic_necessity = [symbolic_necessity_certificate(offset) for offset in OFFSETS]
    direct_necessity = [direct_necessity_certificate(d, offset)
                        for d in (3, 4) for offset in OFFSETS]
    regressions = [necessity_regression(d) for d in NECESSITY_REGRESSION_DEPTHS]
    pair_regressions = []
    for d in range(4, 10):
        row = direct_pairing_certificate(d)
        pair_regressions.append({"d": d, "eight_pair_identities_hold": True,
                                 "empty_exterior_defect": row["defect"]})
    return {
        "metadata": {
            "witness_kind": "oblomkov-raney-two-particle-window-round235-v1",
            "round": ROUND, "section": SECTION, "date": "2026-12-12",
            "title": "The inclusion-minimal universal two-particle Raney window",
            "construction_reads_target_coefficients": False,
            "target_file_read": False, "saved_target_compared": False,
            "solver_used": False, "external_symbolic_package_used_in_certificate": False,
            "old_formal_witnesses_modified": False,
            "github_uploaded": False, "update_package_created": False,
            "full_repository_tests_run": False, "next_round_started": False,
            "natural_area_partner_constructed": False, "original_problem_solved": False,
            "general_marginal_theorem_proved": False, "U_depth_recurrence_proved": False,
            "general_q_Raney_identities_proved": False,
            "two_particle_six_window_identity_proved": True,
            "inclusion_minimal_universal_two_particle_window_characterized": True,
            "every_universal_window_contains_the_six_window_proved": False,
            "minimum_cardinality_over_arbitrary_window_shapes_proved": False,
            "arbitrary_particle_window_law_proved": False,
            "general_recursive_interface_proved": False,
        },
        "arbitrary_order_results": {
            "six_window_identity": "For every d>=3 and every fixed exterior, with inside Dyck semilength two in offsets -3,-2,-1,0,1,2, the two marked sums are identical. Depths 1,2 are direct full-window bases.",
            "eight_pair_identity": "Thirteen configurations with nonempty R or C produce sixteen signed terms. Eight explicit pairs cancel; the other fourteen configurations cancel individually.",
            "external_coordinate_barrier": "For every left exterior position d-r, r>=4, target discrepancies have constant at most 4 while every external coordinate has constant at least r+1>=5. For right exterior d+s, s>=3, the bounds are 3 and s+1>=4. Thus arbitrary exterior blocks cannot alter any of the eight weight identities.",
            "internal_weight_branches": "The eight internal weight identities are direct at d=3 and exact integer quadratic identities for d>=4. No fitting is used.",
            "minimal_window": "Inclusion minimality: for d>=3, deleting any one of the six positions gives an explicit nonzero defect. Interior omissions use empty exterior; boundary omissions fix the omitted exterior block to 10. Depths 1,2 have direct full-window omission bases. This does not characterize arbitrary windows of other shapes.",
            "proof_location": "文档/定理/Oblomkov两块最小Raney窗口.md, Theorems 241.1--241.3",
        },
        "symbolic_eight_pair_certificate": symbolic_pairs,
        "depth_three_direct_pairing_base": direct_three,
        "low_depth_full_window_bases": low,
        "arbitrary_exterior_finite_replay": replay,
        "symbolic_pair_regressions": pair_regressions,
        "two_particle_necessity": {
            "symbolic_certificates_d_ge_5": symbolic_necessity,
            "direct_bases_d_3_4": direct_necessity,
            "symbolic_regressions": regressions,
            "all_six_omissions_nonzero": True,
        },
        "evidence_summary": {
            "six_window_inside_configurations": 27,
            "individually_cancelling_configurations": 14,
            "active_configurations": 13,
            "matched_terms": 16,
            "matched_pairs": 8,
            "arbitrary_exterior_replay_certificates": replay["certificate_count"],
            "arbitrary_exterior_replay_depths": list(PAIR_REPLAY_DEPTHS),
            "necessity_cases_per_depth": 6,
            "necessity_symbolic_rows": sum(row["row_count"] for row in symbolic_necessity),
            "necessity_direct_base_depths": [3, 4],
            "necessity_regression_depths": list(NECESSITY_REGRESSION_DEPTHS),
            "arbitrary_order_theorems_depend_on_finite_replay": False,
            "higher_particle_window_law_remains_conjectural": True,
            "arbitrary_shape_minimum_cardinality_remains_open": True,
            "general_q_Raney_candidates_remain_unproved": True,
        },
        "scope_boundary": "The natural six-window is universal and inclusion-minimal for arbitrary depth and arbitrary fixed exterior. The omission certificates do not prove that every universal window contains this six-window, nor minimum cardinality among arbitrary window shapes. This does not yet prove a three-particle or arbitrary-particle window law, a recursion, either general q-Raney candidate, the four-branch recurrence, or the original problem. No package, upload, full-repository test run, or next round is claimed.",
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
