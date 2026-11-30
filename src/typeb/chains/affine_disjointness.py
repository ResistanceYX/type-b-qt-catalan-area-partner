#!/usr/bin/env python3
"""Exact arbitrary-order N-block disjointness certificates for round 27.

Every listed current NN tail is partitioned into segments whose coordinates are
affine functions of n and at most one segment parameter; the 102 tails also have
q as a parameter.  Two words can agree only if their E counts and all N-block
coordinates agree.  For each same-E pair we add the parameter ranges and n>=10,
then apply exact rational Fourier--Motzkin elimination over the reals.  A
contradiction is a proof for every integer n>=10, not a finite regression.

The segment formulas are transcribed from the N-block theorems in 成果.md.  The
new four formulas are obtained directly from the three-row root coordinates.
No target polynomial, finite solver, or numerical floating-point arithmetic is
used by this certificate.
"""

from __future__ import annotations

from dataclasses import dataclass
from fractions import Fraction
import itertools
import math


def require(condition: bool, message: str) -> None:
    if not condition:
        raise ValueError(message)


class Expr:
    """A small exact affine expression; None is the constant coordinate."""

    def __init__(self, constant=0, terms=None):
        data = {None: Fraction(constant)}
        if terms:
            for key, value in terms.items():
                data[key] = data.get(key, Fraction(0)) + Fraction(value)
        self.data = {key: value for key, value in data.items() if value}

    def __add__(self, other):
        other = as_expr(other)
        data = self.data.copy()
        for key, value in other.data.items():
            data[key] = data.get(key, Fraction(0)) + value
        return Expr(0, data)

    __radd__ = __add__

    def __neg__(self):
        return Expr(0, {key: -value for key, value in self.data.items()})

    def __sub__(self, other):
        return self + (-as_expr(other))

    def __rsub__(self, other):
        return as_expr(other) - self

    def evaluate(self, environment):
        return int(sum(
            value * (1 if key is None else environment[key])
            for key, value in self.data.items()
        ))


def as_expr(value):
    return value if isinstance(value, Expr) else Expr(value)


def E(constant=0, **terms):
    return Expr(constant, terms)


def N(constant=0):
    return E(constant, n=1)


def K(constant=0):
    return E(constant, k=1)


@dataclass(frozen=True)
class Segment:
    family: str
    label: str
    e_count: int
    coordinates: tuple
    # Entries are (variable, affine lower bound, affine upper bound), inclusive.
    bounds: tuple = ()


def _rename(expression, prefix):
    return Expr(0, {
        key if key in (None, "n") else prefix + key: value
        for key, value in expression.data.items()
    })


def _pair_constraints(left, right, minimum_n):
    """Return exact inequalities expr>=0 for a hypothetical shared word."""
    constraints = [E(-minimum_n, n=1).data]
    for prefix, segment in (("L_", left), ("R_", right)):
        for variable, lower, upper in segment.bounds:
            var = E(0, **{prefix + variable: 1})
            constraints.append((var - _rename(lower, prefix)).data)
            constraints.append((_rename(upper, prefix) - var).data)
    require(left.e_count == right.e_count, "E counts must be compared separately")
    for a, b in zip(left.coordinates, right.coordinates):
        difference = _rename(a, "L_") - _rename(b, "R_")
        constraints.extend((difference.data, (-difference).data))
    return constraints


def _canonical_constraint(constraint):
    """Positive rescaling only; sign reversal would change an inequality."""
    constraint = {
        key: Fraction(value) for key, value in constraint.items() if value
    }
    if not constraint:
        return ((None, Fraction(0)),)
    denominator = 1
    for value in constraint.values():
        denominator = math.lcm(denominator, value.denominator)
    gcd = 0
    for value in constraint.values():
        gcd = math.gcd(gcd, abs((value * denominator).numerator))
    scale = Fraction(denominator, gcd or 1)
    return tuple(sorted(
        ((key, value * scale) for key, value in constraint.items()),
        key=lambda item: "" if item[0] is None else item[0],
    ))


def _fm_infeasible(constraints, variables):
    """Exact Fourier--Motzkin projection; True implies no real solution."""
    current = []
    for constraint in constraints:
        item = dict(_canonical_constraint(constraint))
        if not any(key is not None for key in item):
            if item.get(None, 0) < 0:
                return True
        else:
            current.append(item)
    for variable in variables:
        zero, positive, negative = [], [], []
        for constraint in current:
            coefficient = constraint.get(variable, 0)
            rest = {key: value for key, value in constraint.items()
                    if key != variable}
            if coefficient > 0:
                positive.append((coefficient, rest))
            elif coefficient < 0:
                negative.append((coefficient, rest))
            else:
                zero.append(rest)
        if positive and negative:
            for a, lower in positive:
                for b, upper in negative:
                    # Positive multiples (-b)(lower+a*x)+a(upper+b*x)>=0
                    # eliminate x while preserving the real projection exactly.
                    combined = {}
                    for source, scale in ((lower, -b), (upper, a)):
                        for key, value in source.items():
                            combined[key] = combined.get(key, Fraction(0)) + scale * value
                    zero.append({key: value for key, value in combined.items() if value})
        # With only lower or only upper bounds, those constraints project away.
        unique = {}
        for constraint in zero:
            item = dict(_canonical_constraint(constraint))
            if not any(key is not None for key in item):
                if item.get(None, 0) < 0:
                    return True
            else:
                unique[_canonical_constraint(item)] = item
        current = list(unique.values())
    return False


def prove_segment_pair(left, right, minimum_n=10):
    """Return a scoped certificate record for one same-E segment pair."""
    require(left.e_count == right.e_count, "different E counts need no elimination")
    constraints = _pair_constraints(left, right, minimum_n)
    variables = sorted({
        key for constraint in constraints for key in constraint
        if key not in (None, "n")
    }) + ["n"]
    infeasible = _fm_infeasible(constraints, variables)
    return {
        "left": f"{left.family}:{left.label}",
        "right": f"{right.family}:{right.label}",
        "E": left.e_count,
        "real_infeasible": infeasible,
        "method": "exact rational Fourier-Motzkin projection",
        "minimum_n": minimum_n,
    }


def expand_segment(segment, n):
    """Finite regression helper; not used as the arbitrary-order proof."""
    from typeb.chains import five_chains

    environment = {"n": n}
    words = []

    def visit(index):
        if index == len(segment.bounds):
            coordinates = [entry.evaluate(environment)
                           for entry in segment.coordinates]
            word_function = five_chains._word2 if segment.e_count == 2 else five_chains._word3
            words.append(word_function(*coordinates))
            return
        variable, lower, upper = segment.bounds[index]
        for value in range(lower.evaluate(environment), upper.evaluate(environment) + 1):
            environment[variable] = value
            visit(index + 1)
        environment.pop(variable, None)

    visit(0)
    return words


def new_segments():
    """The four changed/new tails; their NE lower endpoints are excluded."""
    answer = []

    def add(family, label, e_count, coordinates, bounds=()):
        answer.append(Segment(family, label, e_count, tuple(coordinates), tuple(bounds)))

    # M3_q1: 0^(n-1) 2^(n-2).
    add("M3_q1", "X", 3, (K(1), N(-1) - K(), E(0), N(-3)),
        (("k", E(1), N(-1)),))
    add("M3_q1", "Z", 3, (N(), E(0), K(), N(-3) - K()),
        (("k", E(1), N(-3)),))
    add("M3_q1", "T", 2, (N(), E(0), N(-2)))

    # M3_q2: 0 2^2 0^(n-5) 1^2 2^(n-6) 0^3.
    add("M3_q2", "A", 3, (E(2), N(-2), K(2), N(-5) - K()),
        (("k", E(0), E(2)),))
    add("M3_q2", "X", 3, (K(1), N(-1) - K(), E(4), N(-7)),
        (("k", E(2), N(-4)),))
    add("M3_q2", "Y", 3, (N(-3), E(3) + K(), E(4) - K(), N(-7)),
        (("k", E(1), E(2)),))
    add("M3_q2", "Z", 3, (N(-3), E(5), K(), N(-5) - K()),
        (("k", E(3), N(-5)),))
    add("M3_q2", "V", 2, (N(-3), E(5), N(-4)))
    add("M3_q2", "W", 2, (K(1), N(1) - K(), N(-4)),
        (("k", N(-3), N(-1)),))

    # Second modified S: 0^(n-2) 2^3 1 0 2^(n-6).
    add("modified_stable_missing", "X", 3,
        (K(1), N(-1) - K(), E(1), N(-4)),
        (("k", E(1), N(-2)),))
    add("modified_stable_missing", "C", 3,
        (N(-1), E(1), K(), N(-3) - K()),
        (("k", E(2), E(4)),))
    add("modified_stable_missing", "R1", 3, (N(-1), E(2), E(3), N(-7)))
    add("modified_stable_missing", "R2", 3, (N(), E(1), E(3), N(-7)))
    add("modified_stable_missing", "Z", 3, (N(), E(1), K(), N(-4) - K()),
        (("k", E(4), N(-4)),))
    add("modified_stable_missing", "T", 2, (N(), E(1), N(-3)))

    # Modified M4 for n>=8; its order-seven exception is a finite witness.
    for label, coordinates in (
        ("R0", (E(2), N(-3), E(1), N(-3))),
        ("R1", (E(3), N(-4), E(1), N(-3))),
        ("R2", (E(3), N(-4), E(2), N(-4))),
        ("R3", (E(3), N(-4), E(3), N(-5))),
        ("R4", (E(4), N(-5), E(3), N(-5))),
    ):
        add("M4_q1", label, 3, coordinates)
    add("M4_q1", "C", 3, (E(4), N(-5), K(), N(-2) - K()),
        (("k", E(4), N(-2)),))
    add("M4_q1", "U", 2, (E(4), N(-5), N(-1)))
    add("M4_q1", "V", 2, (E(4), N(-4), N(-2)))
    add("M4_q1", "W", 2, (K(1), N(-1) - K(), N(-2)),
        (("k", E(4), N(-2)),))
    require(len(answer) == 24, "new segment count")
    return answer


def old_segments():
    """Unchanged current tails at n>=10, transcribed from 成果.md 20--29.

    The old S and old M4 are intentionally absent because round 27 replaces
    their tails.  The principal chain is handled by E count.  At a fixed order,
    102 has q<=n-4; q=n-3 is instead the newly introduced canonical base.
    """
    answer = []

    def add(family, label, e_count, coordinates, bounds=()):
        answer.append(Segment(family, label, e_count, tuple(coordinates), tuple(bounds)))

    # Hybrid boundary H.
    add("hybrid_boundary", "A", 3, (E(2), N(-3), E(2) + K(), N(-4) - K()),
        (("k", E(0), N(-4)),))
    add("hybrid_boundary", "B", 2, (E(2), N(-3) + K(), N(-1) - K()),
        (("k", E(0), E(2)),))
    add("hybrid_boundary", "C", 2, (E(2) + K(), N(-1) - K(), N(-3)),
        (("k", E(1), N(-3)),))

    # A and modified B.
    add("A", "X", 3, (E(1) + K(), N(-2) - K(), E(0), N(-2)),
        (("k", E(1), N(-3)),))
    add("A", "Y", 3, (N(-2), E(1), E(1), N(-3)))
    add("A", "W", 3, (N(-1), E(0), E(1) + K(), N(-3) - K()),
        (("k", E(0), N(-3)),))
    add("A", "T", 2, (N(-1), E(0), N(-1)))
    add("modified_B", "X", 3, (E(1) + K(), N(-3) - K(), E(1), N(-2)),
        (("k", E(1), N(-3)),))
    add("modified_B", "Y", 3, (N(-2), E(0), E(1) + K(), N(-2) - K()),
        (("k", E(1), E(2)),))
    add("modified_B", "Z", 3, (N(-2), E(1), E(2) + K(), N(-4) - K()),
        (("k", E(0), N(-4)),))
    add("modified_B", "T", 2, (N(-2), E(1), N(-1)))

    # C, D and E.
    add("C", "X", 3, (E(1) + K(), N(-5) - K(), E(0), N(1)),
        (("k", E(1), N(-6)),))
    add("C", "Y", 3, (N(-5), E(1), E(1), N()))
    add("C", "W", 3, (N(-4), E(0), E(1) + K(), N() - K()),
        (("k", E(0), N()),))
    add("C", "T", 2, (N(-4), E(0), N(2)))
    add("D", "X", 3, (E(1) + K(), N(-4) - K(), E(2), N(-2)),
        (("k", E(1), N(-4)),))
    add("D", "W", 3, (N(-3), E(0), E(2) + K(), N(-2) - K()),
        (("k", E(1), N(-2)),))
    add("D", "V", 2, (N(-3), K(), N(1) - K()),
        (("k", E(0), E(2)),))
    add("E", "W", 3, (E(2), N(-6), E(2) + K(), N(-1) - K()),
        (("k", E(0), N(-1)),))
    add("E", "V", 2, (E(2), N(-6) + K(), N(2) - K()),
        (("k", E(0), E(2)),))
    add("E", "F", 2, (E(2) + K(), N(-4) - K(), N()),
        (("k", E(1), N(-6)),))

    # Uniform stable b=0 sequence, q=1,2,3,4: J,G,H2,F.
    for q, family in ((1, "J"), (2, "G"), (3, "H2"), (4, "F")):
        add(family, "X", 3,
            (E(1) + K(), N(q - 1) - K(), E(0), N(-q - 3)),
            (("k", E(1), N(q - 1)),))
        add(family, "W", 3, (N(q), E(0), K(), N(-q - 3) - K()),
            (("k", E(1), N(-q - 3)),))
        add(family, "T", 2, (N(q), E(0), N(-q - 2)))

    # K2.
    add("K2", "X", 3, (E(1) + K(), N() - K(), E(1), N(-5)),
        (("k", E(1), N(-2)),))
    add("K2", "Y", 3, (N(-1), E(2), E(2), N(-6)))
    add("K2", "Z", 3, (N(-1), E(3), E(1), N(-6)))
    add("K2", "P1", 3, (N(), E(2), E(1), N(-6)))
    add("K2", "P2", 3, (N(1), E(1), E(1), N(-6)))
    add("K2", "Q", 3, (N(1), E(1), E(2) + K(), N(-7) - K()),
        (("k", E(0), N(-7)),))
    add("K2", "T", 2, (N(1), E(1), N(-4)))

    # Reallocated K3 for n>=9.
    for label, coordinates in (
        ("I1", (E(2), N(), E(1), N(-6))),
        ("I2", (E(2), N(), E(2), N(-7))),
        ("I3", (E(3), N(-1), E(2), N(-7))),
        ("I4", (E(3), N(), E(1), N(-7))),
    ):
        add("K3_reallocated", label, 3, coordinates)
    add("K3_reallocated", "Z", 3, (E(3), N(), K(), N(-6) - K()),
        (("k", E(2), N(-6)),))
    add("K3_reallocated", "X", 3, (K(1), N(2) - K(), N(-6), E(0)),
        (("k", E(3), N(-2)),))
    add("K3_reallocated", "V", 2, (N(-1), E(4), N(-5)))
    add("K3_reallocated", "W", 2, (K(1), N(2) - K(), N(-5)),
        (("k", N(-1), N(1)),))

    # K4 retains 210.
    add("K4_reallocated", "A", 3, (E(2), N(1), E(1) + K(), N(-7) - K()),
        (("k", E(0), N(-7)),))
    add("K4_reallocated", "B", 2, (E(2), N(1), N(-5)))
    add("K4_reallocated", "C", 2, (E(2), N(2), N(-6)))
    add("K4_reallocated", "D", 2, (E(2) + K(), N(2) - K(), N(-6)),
        (("k", E(1), N(1)),))

    # All existing 102 tails: 5<=q<=n-4.  The new q=n-3 base is separate.
    q = E(0, q=1)
    q_bounds = (("q", E(5), N(-4)),)
    add("102", "U", 3, (E(2), N(-3) + q, E(1), N(-3) - q), q_bounds)
    add("102", "V", 3,
        (E(2) + K(), N(-2) + q - K(), E(0), N(-3) - q),
        q_bounds + (("k", E(0), N(-3) + q),))
    add("102", "W", 3, (N(-1) + q, E(1), K(), N(-3) - q - K()),
        q_bounds + (("k", E(1), N(-3) - q),))
    add("102", "T", 2, (N(-1) + q, E(1), N(-2) - q), q_bounds)

    # U2 for n>=9.
    add("U2", "X", 3, (K(1), N(-3) - K(), E(5), N(-6)),
        (("k", E(1), E(2)),))
    add("U2", "Y", 3, (E(3), N(-5) + K(), E(5) - K(), N(-6)),
        (("k", E(1), E(4)),))
    add("U2", "A", 3, (K(1), N(1) - K(), E(1), N(-6)),
        (("k", E(3), N(-6)),))
    add("U2", "W", 3, (N(-5), E(7), E(1) + K(), N(-6) - K()),
        (("k", E(1), N(-6)),))
    add("U2", "V1", 2, (N(-5), E(7), N(-4)))
    add("U2", "V2", 2, (N(-5), E(8), N(-5)))
    add("U2", "T", 2, (K(1), N(2) - K(), N(-5)),
        (("k", N(-5), N(-3)),))
    require(len(answer) == 63, "unchanged segment count")
    return answer


def prove_all_disjoint(minimum_n=10):
    """Prove every new--new and new--unchanged same-E pair for all n>=10."""
    require(minimum_n == 10, "this certificate is scoped to n>=10")
    new, old = new_segments(), old_segments()
    records = []
    pairs = itertools.chain(itertools.combinations(new, 2),
                            itertools.product(new, old))
    for left, right in pairs:
        if left.e_count != right.e_count:
            continue
        record = prove_segment_pair(left, right, minimum_n)
        require(record["real_infeasible"], (left, right, "possible intersection"))
        records.append(record)
    require(len(records) == 1008, "same-E segment-pair count")
    require(sum(item["E"] == 3 for item in records) == 833,
            "three-E certificate count")
    require(sum(item["E"] == 2 for item in records) == 175,
            "two-E certificate count")
    return {
        "minimum_n": minimum_n,
        "new_segments": len(new),
        "unchanged_segments": len(old),
        "same_E_segment_pairs": len(records),
        "new_new_same_E_pairs": 157,
        "new_unchanged_same_E_pairs": 851,
        "all_real_infeasible": True,
        "integer_and_real_feasibility_note": (
            "No real solution implies no integer solution. Fourier--Motzkin "
            "projection uses only exact rational positive combinations."
        ),
        "scope": (
            "All current NN tails of the four changed/new chains versus one another "
            "and versus every unchanged non-principal current tail at every n>=10."
        ),
        "principal_separated_by_E_count": True,
        "finite_regression_not_used_as_proof": True,
        "pair_certificates": records,
    }
