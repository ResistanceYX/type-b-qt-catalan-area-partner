"""Round 267: arbitrary-order delta-four base transport by band sums.

At b=1 the source and actual offsets have finite C,Y,A,S,B,R band formulas.
Geometric simplex sums turn those formulas into bivariate Laurent rational
functions with y=x^a.  Their common-denominator numerators coincide exactly,
which proves the base polynomial transport for every a>=2.  No adjacent-b
transport, record permutation, or short common Laurent closed form is claimed.
The construction uses only the proved catalog and coordinate definitions; it
neither reads a saved target nor calls a solver to manufacture a candidate.
"""
from __future__ import annotations

import argparse
import collections
import hashlib
import json
from pathlib import Path
import sys

from . import oblomkov_depth_three_delta_four_external_residual_catalog as base

ROOT = base.ROOT
DEFAULT_WITNESS = ROOT / "见证" / "运输" / "oblomkov-depth-three-delta-four-base-band-transport.json"
ROUND = 267
SECTION = 273
REPLAY_ORDERS = tuple(range(6, 19))
VerificationError = base.VerificationError
require = base.require
canonical_bytes = base.canonical_bytes
counter = base.counter
difference = base.difference
sparse = base.sparse


def band_location(position: int, a: int, t: int) -> tuple:
    """Locate a component in C,Y,A,S,B,R; a tied location stores p-a."""
    if position == 0:
        return ("C", 0)
    if position <= a - 2:
        return ("Y", None)
    if position == a - 1:
        return ("A", -1)
    if position < a + t:
        return ("S", position - a)
    if position == a + t:
        return ("B", t)
    return ("R", position - a)


def key_positions(key: tuple) -> tuple[int, ...]:
    family = key[0]
    if family == "S":
        return ()
    if family == "W":
        return (key[-2],)
    if family == "P":
        return (key[-1],)
    if family == "A":
        return (key[-2],)
    if family == "WW":
        return (key[-3], key[-2])
    if family == "M":
        return (key[-2], key[-1])
    if family == "WWW":
        return key[-3:]
    raise VerificationError(key)


def band_signature(key: tuple, a: int) -> tuple:
    """Return (family,kind,t,locations,order), and the numerical Y positions."""
    family = key[0]
    t = base.key_t(key)
    if family == "S":
        return (family, None, t, (), None), ()
    positions = key_positions(key)
    located = [band_location(position, a, t) for position in positions]
    independent = tuple(position for position, location in zip(positions, located)
                        if location[0] == "Y")
    locations = tuple(location[0] if location[0] == "Y" else location
                      for location in located)
    order = None
    if family == "M" and locations == ("Y", "Y"):
        order = "<" if positions[0] < positions[1] else ">"
    kind = key[1] if family in ("A", "P", "M") else None
    return (family, kind, t, locations, order), independent


# Actual b=1 offsets.  A coefficient tuple is c0,ca,c1,...,ck and means
# c0+ca*a+sum(ci*pi), where pi are the independent Y positions in key order.
# Each entry is proved by substituting its band into Section 272.3; it is not
# obtained by reading the witness or by solving for target coefficients.
ACTUAL_BAND_RULES = {
    ('A', 0, 0, ('Y',), None): (0, -1, -2),
    ('A', 0, 0, (('A', -1),), None): (2, -3),
    ('A', 0, 0, (('B', 0),), None): (-2, -3),
    ('A', 0, 0, (('C', 0),), None): (0, -1),
    ('A', 0, 0, (('R', 1),), None): (-4, -3),
    ('A', 0, 1, ('Y',), None): (0, 0, -2),
    ('A', 0, 1, (('A', -1),), None): (2, -2),
    ('A', 0, 1, (('B', 1),), None): (-4, -2),
    ('A', 0, 1, (('C', 0),), None): (2, 0),
    ('A', 0, 1, (('S', 0),), None): (-2, -2),
    ('A', 1, 0, ('Y',), None): (-1, -2, -1),
    ('A', 1, 0, (('A', -1),), None): (0, -3),
    ('A', 1, 0, (('B', 0),), None): (-4, -3),
    ('A', 1, 0, (('C', 0),), None): (1, -2),
    ('A', 1, 0, (('R', 1),), None): (-5, -3),
    ('A', 1, 1, ('Y',), None): (-2, -1, -1),
    ('A', 1, 1, (('A', -1),), None): (-1, -2),
    ('A', 1, 1, (('B', 1),), None): (-5, -2),
    ('A', 1, 1, (('C', 0),), None): (2, -1),
    ('A', 1, 1, (('S', 0),), None): (-4, -2),
    ('M', 0, 0, ('Y', 'Y'), '<'): (0, 0, -2, -1),
    ('M', 0, 0, ('Y', 'Y'), '>'): (0, 0, -2, -1),
    ('M', 0, 0, ('Y', ('A', -1)), None): (1, -1, -2),
    ('M', 0, 0, ('Y', ('B', 0)), None): (-3, -1, -2),
    ('M', 0, 0, ('Y', ('C', 0)), None): (1, 0, -2),
    ('M', 0, 0, (('A', -1), 'Y'), None): (2, -2, -1),
    ('M', 0, 0, (('A', -1), ('B', 0)), None): (-1, -3),
    ('M', 0, 0, (('A', -1), ('C', 0)), None): (1, -2),
    ('M', 0, 0, (('B', 0), 'Y'), None): (-4, -2, -1),
    ('M', 0, 0, (('B', 0), ('A', -1)), None): (-3, -3),
    ('M', 0, 0, (('B', 0), ('C', 0)), None): (-3, -2),
    ('M', 0, 0, (('C', 0), 'Y'), None): (2, 0, -1),
    ('M', 0, 0, (('C', 0), ('A', -1)), None): (1, -1),
    ('M', 0, 0, (('C', 0), ('B', 0)), None): (-1, -1),
    ('M', 1, 0, ('Y', 'Y'), '<'): (-1, -1, -1, -1),
    ('M', 1, 0, ('Y', 'Y'), '>'): (-2, -1, -1, -1),
    ('M', 1, 0, ('Y', ('A', -1)), None): (0, -2, -1),
    ('M', 1, 0, ('Y', ('B', 0)), None): (-3, -2, -1),
    ('M', 1, 0, ('Y', ('C', 0)), None): (-1, -1, -1),
    ('M', 1, 0, (('A', -1), 'Y'), None): (-1, -2, -1),
    ('M', 1, 0, (('A', -1), ('B', 0)), None): (-2, -3),
    ('M', 1, 0, (('A', -1), ('C', 0)), None): (-1, -2),
    ('M', 1, 0, (('B', 0), 'Y'), None): (-5, -2, -1),
    ('M', 1, 0, (('B', 0), ('A', -1)), None): (-4, -3),
    ('M', 1, 0, (('B', 0), ('C', 0)), None): (-4, -2),
    ('M', 1, 0, (('C', 0), 'Y'), None): (2, -1, -1),
    ('M', 1, 0, (('C', 0), ('A', -1)), None): (2, -2),
    ('M', 1, 0, (('C', 0), ('B', 0)), None): (-1, -2),
    ('P', 0, 0, ('Y',), None): (0, 0, -3),
    ('P', 0, 0, (('A', -1),), None): (3, -3),
    ('P', 0, 0, (('B', 0),), None): (-3, -3),
    ('P', 0, 0, (('C', 0),), None): (3, 0),
    ('P', 1, 0, ('Y',), None): (-2, -1, -2),
    ('P', 1, 0, (('A', -1),), None): (0, -3),
    ('P', 1, 0, (('B', 0),), None): (-5, -3),
    ('P', 1, 0, (('C', 0),), None): (2, -1),
    ('P', 2, 0, ('Y',), None): (-1, -1, -2),
    ('P', 2, 0, (('A', -1),), None): (1, -3),
    ('P', 2, 0, (('B', 0),), None): (-4, -3),
    ('P', 2, 0, (('C', 0),), None): (3, -1),
    ('P', 3, 0, ('Y',), None): (-2, -2, -1),
    ('P', 3, 0, (('A', -1),), None): (-1, -3),
    ('P', 3, 0, (('B', 0),), None): (-5, -3),
    ('P', 3, 0, (('C', 0),), None): (3, -2),
    ('P', 4, 0, ('Y',), None): (-4, -2, -1),
    ('P', 4, 0, (('A', -1),), None): (-3, -3),
    ('P', 4, 0, (('B', 0),), None): (-6, -3),
    ('P', 4, 0, (('C', 0),), None): (0, -2),
    ('W', None, 0, ('Y',), None): (0, -2, -1),
    ('W', None, 0, (('A', -1),), None): (1, -3),
    ('W', None, 0, (('B', 0),), None): (-1, -3),
    ('W', None, 0, (('C', 0),), None): (-1, -2),
    ('W', None, 0, (('R', 1),), None): (-2, -3),
    ('W', None, 0, (('R', 2),), None): (-3, -3),
    ('W', None, 1, ('Y',), None): (0, -1, -1),
    ('W', None, 1, (('A', -1),), None): (1, -2),
    ('W', None, 1, (('B', 1),), None): (-2, -2),
    ('W', None, 1, (('C', 0),), None): (0, -1),
    ('W', None, 1, (('R', 2),), None): (-3, -2),
    ('W', None, 1, (('S', 0),), None): (-1, -2),
    ('W', None, 2, ('Y',), None): (0, 0, -1),
    ('W', None, 2, (('A', -1),), None): (1, -1),
    ('W', None, 2, (('B', 2),), None): (-3, -1),
    ('W', None, 2, (('C', 0),), None): (1, 0),
    ('W', None, 2, (('S', 0),), None): (-1, -1),
    ('W', None, 2, (('S', 1),), None): (-2, -1),
    ('WW', None, 0, ('Y', 'Y'), None): (0, -1, -1, -1),
    ('WW', None, 0, ('Y', ('A', -1)), None): (1, -2, -1),
    ('WW', None, 0, ('Y', ('B', 0)), None): (-2, -2, -1),
    ('WW', None, 0, ('Y', ('R', 1)), None): (-3, -2, -1),
    ('WW', None, 0, (('A', -1), ('B', 0)), None): (-1, -3),
    ('WW', None, 0, (('A', -1), ('R', 1)), None): (-2, -3),
    ('WW', None, 0, (('B', 0), ('R', 1)), None): (-3, -3),
    ('WW', None, 0, (('C', 0), 'Y'), None): (0, -1, -1),
    ('WW', None, 0, (('C', 0), ('A', -1)), None): (0, -2),
    ('WW', None, 0, (('C', 0), ('B', 0)), None): (-2, -2),
    ('WW', None, 0, (('C', 0), ('R', 1)), None): (-3, -2),
    ('WW', None, 1, ('Y', 'Y'), None): (0, 0, -1, -1),
    ('WW', None, 1, ('Y', ('A', -1)), None): (1, -1, -1),
    ('WW', None, 1, ('Y', ('B', 1)), None): (-3, -1, -1),
    ('WW', None, 1, ('Y', ('S', 0)), None): (-1, -1, -1),
    ('WW', None, 1, (('A', -1), ('B', 1)), None): (-2, -2),
    ('WW', None, 1, (('A', -1), ('S', 0)), None): (0, -2),
    ('WW', None, 1, (('C', 0), 'Y'), None): (1, 0, -1),
    ('WW', None, 1, (('C', 0), ('A', -1)), None): (1, -1),
    ('WW', None, 1, (('C', 0), ('B', 1)), None): (-2, -1),
    ('WW', None, 1, (('C', 0), ('S', 0)), None): (-1, -1),
    ('WW', None, 1, (('S', 0), ('B', 1)), None): (-3, -2),
    ('WWW', None, 0, ('Y', 'Y', 'Y'), None): (0, 0, -1, -1, -1),
    ('WWW', None, 0, ('Y', 'Y', ('A', -1)), None): (1, -1, -1, -1),
    ('WWW', None, 0, ('Y', 'Y', ('B', 0)), None): (-3, -1, -1, -1),
    ('WWW', None, 0, ('Y', ('A', -1), ('B', 0)), None): (-2, -2, -1),
    ('WWW', None, 0, (('C', 0), 'Y', 'Y'), None): (1, 0, -1, -1),
    ('WWW', None, 0, (('C', 0), 'Y', ('A', -1)), None): (1, -1, -1),
    ('WWW', None, 0, (('C', 0), 'Y', ('B', 0)), None): (-2, -1, -1),
    ('WWW', None, 0, (('C', 0), ('A', -1), ('B', 0)), None): (-2, -2),
}
require(len(ACTUAL_BAND_RULES) == 116, "actual band rule count")


def location_rank(location) -> tuple:
    if location == "Y":
        return (1, 0)
    name, offset = location
    return ({"C": 0, "A": 2, "S": 3, "B": 4, "R": 5}[name], offset)


def source_band_coefficients(pattern: tuple) -> tuple[int, ...]:
    """Source offset coefficients from sigma=t-ell(D), not a second table."""
    family, kind, t, locations, order = pattern
    if family == "S":
        return (t, 0)
    if family == "W":
        constant, coefficient_a, weights = t - 1, 0, [-1]
    elif family == "A" and kind == 0:
        constant, coefficient_a, weights = t - 2, 0, [-2]
    elif family == "A":
        constant, coefficient_a, weights = t - 4, -1, [-1]
    elif family == "WW":
        constant, coefficient_a, weights = t - 2, 0, [-1, -1]
    elif family == "P":
        constant, coefficient_a, weights = (
            (-3, 0, [-3]), (-5, -1, [-2]), (-4, -1, [-2]),
            (-5, -2, [-1]), (-6, -2, [-1]),
        )[kind]
    elif family == "M" and kind == 0:
        constant, coefficient_a, weights = -3, 0, [-2, -1]
    elif family == "M":
        if order is not None:
            after = order == ">"
        else:
            after = location_rank(locations[0]) > location_rank(locations[1])
        constant, coefficient_a, weights = -4 - int(after), -1, [-1, -1]
    elif family == "WWW":
        constant, coefficient_a, weights = -3, 0, [-1, -1, -1]
    else:
        raise VerificationError(pattern)
    independent = []
    for location, weight in zip(locations, weights):
        if location == "Y":
            independent.append(weight)
        elif location == ("C", 0):
            # C is the zeroth primitive component, not p=a.
            continue
        else:
            _, offset = location
            coefficient_a += weight
            constant += weight * offset
    return (constant, coefficient_a, *independent)


def band_coefficients(pattern: tuple, side: str) -> tuple[int, ...]:
    if side == "source":
        return source_band_coefficients(pattern)
    if side == "actual":
        if pattern[0] == "S":
            return (0, pattern[2] - 3)
        return ACTUAL_BAND_RULES[pattern]
    raise VerificationError(side)


def evaluate_band(coefficients: tuple[int, ...], a: int, independent: tuple[int, ...]) -> int:
    require(len(coefficients) == len(independent) + 2, (coefficients, independent))
    return (coefficients[0] + coefficients[1] * a
            + sum(weight * position for weight, position in
                  zip(coefficients[2:], independent)))


def all_band_rules() -> dict:
    answer = {pattern: (source_band_coefficients(pattern), actual)
              for pattern, actual in ACTUAL_BAND_RULES.items()}
    for t in range(4):
        pattern = ("S", None, t, (), None)
        answer[pattern] = ((t, 0), (0, t - 3))
    require(len(answer) == 120, "complete band rule count")
    return answer


def polynomial_multiply(left: dict, right: dict) -> dict:
    answer = collections.Counter()
    for exponent, coefficient in left.items():
        for other, value in right.items():
            answer[exponent + other] += coefficient * value
    return dict(answer)


def polynomial_shift(poly: dict, amount: int, factor: int = 1) -> dict:
    return {exponent + amount: factor * coefficient
            for exponent, coefficient in poly.items()}


def simplex_terms(weights: tuple[int, ...] | list[int]) -> list:
    """Return rational terms for sum_{1<=p1<...<pk<=N} x^(sum wi*pi).

    A term (num,den,w) represents num(x)/prod_(d in den)(1-x^d) times
    (x^w)^N.  If z=m+q is the next prefix weight, the exact recursion is
      F_k = c*m^(k-1)*q^k/(1-z) - c*q/(1-z)*z^N.
    All weights here are nonzero and all prefix products are nonconstant.
    """
    terms = [({0: 1}, collections.Counter(), 0)]
    for k, weight in enumerate(weights, 1):
        require(weight != 0, "zero simplex weight")
        new_terms = []
        for numerator, denominator, prefix in terms:
            z = prefix + weight
            require(z != 0, "unit simplex denominator")
            new_denominator = denominator + collections.Counter({z: 1})
            new_terms.append((polynomial_shift(
                numerator, (k - 1) * prefix + k * weight), new_denominator, 0))
            new_terms.append((polynomial_shift(numerator, weight, -1),
                              new_denominator, z))
        terms = new_terms
    return terms


def rational_terms(side: str) -> list:
    """Expand all bands into terms in x and y=x^a, with N=a-2."""
    answer = []
    for pattern, coefficients in all_band_rules().items():
        family, _, _, _, order = pattern
        coefficient = coefficients[0 if side == "source" else 1]
        if family == "S":
            constant, coefficient_a = coefficient
            answer.append(({constant: 1}, collections.Counter(), 0, coefficient_a))
            continue
        constant, coefficient_a, *weights = coefficient
        if order == ">":
            weights = list(reversed(weights))
        for numerator, denominator, weight in simplex_terms(weights):
            # (x^w)^N=(x^w)^(a-2)=y^w*x^(-2w).
            answer.append((numerator, denominator,
                           constant - 2 * weight, coefficient_a + weight))
    return answer


def common_denominator(*term_sets: list) -> collections.Counter:
    answer = collections.Counter()
    for terms in term_sets:
        for _, denominator, _, _ in terms:
            for degree, multiplicity in denominator.items():
                answer[degree] = max(answer[degree], multiplicity)
    return answer


def cleared_numerator(terms: list, denominator: collections.Counter) -> dict:
    answer = collections.Counter()
    for numerator, local_denominator, exponent_x, exponent_y in terms:
        poly = numerator
        for degree, multiplicity in denominator.items():
            for _ in range(multiplicity - local_denominator[degree]):
                poly = polynomial_multiply(poly, {0: 1, degree: -1})
        for exponent, coefficient in poly.items():
            answer[(exponent + exponent_x, exponent_y)] += coefficient
    return counter(answer.items())


def sparse_bivariate(values: dict) -> list:
    return [[exponent_x, exponent_y, coefficient]
            for (exponent_x, exponent_y), coefficient in sorted(values.items()) if coefficient]


def symbolic_transport_certificate() -> dict:
    """Prove the arbitrary-a base identity by an exact zero numerator."""
    source_terms = rational_terms("source")
    actual_terms = rational_terms("actual")
    denominator = common_denominator(source_terms, actual_terms)
    source = cleared_numerator(source_terms, denominator)
    actual = cleared_numerator(actual_terms, denominator)
    defect = collections.Counter(source)
    defect.subtract(actual)
    defect = counter(defect.items())
    require(denominator == collections.Counter({-1: 3, -2: 1, -3: 1}),
            denominator)
    require(len(source) == len(actual) == 18, (len(source), len(actual)))
    require(source == actual and not defect, "bivariate base transport identity")
    common = sparse_bivariate(source)
    return {
        "variables": {"x": "Laurent offset variable", "y": "x^a"},
        "simplex_domain": "1<=p1<...<pk<=N with N=a-2; tied bands are monomials in x,y",
        "simplex_recursion": "F_k=c*m^(k-1)*q^k/(1-m*q)-c*q/(1-m*q)*(m*q)^N",
        "common_denominator_factors": [[degree, multiplicity]
                                        for degree, multiplicity in sorted(denominator.items())],
        "source_rational_terms": len(source_terms),
        "actual_rational_terms": len(actual_terms),
        "source_numerator_terms": len(source),
        "actual_numerator_terms": len(actual),
        "common_numerator_xy_coefficients": common,
        "source_minus_actual_xy_coefficients": sparse_bivariate(defect),
        "common_numerator_sha256": hashlib.sha256(canonical_bytes(common)).hexdigest(),
        "arbitrary_a_identity_proved": True,
        "finite_polynomial_fitting_used": False,
        "solver_used": False,
    }


def pattern_id(pattern: tuple) -> str:
    return json.dumps(pattern, ensure_ascii=False, separators=(",", ":"))


def band_rule_catalog() -> dict:
    rows = []
    for pattern, (source, actual) in sorted(all_band_rules().items(),
                                            key=lambda item: pattern_id(item[0])):
        rows.append({"band": pattern_id(pattern), "family": pattern[0],
                     "kind": pattern[1], "t": pattern[2],
                     "independent_dimensions": len(source) - 2,
                     "source_coefficients": list(source),
                     "actual_b_one_coefficients": list(actual)})
    digest = hashlib.sha256(canonical_bytes(rows)).hexdigest()
    return {"rules": len(rows), "nonstar_actual_rules": len(ACTUAL_BAND_RULES),
            "rows": rows, "rows_sha256": digest,
            "coefficient_meaning": "c0+ca*a+sum(ci*pi), pi are Y positions in key order"}


def record_band_certificate(m: int, key: tuple) -> dict:
    a, gamma = base.parameters(m, 1)
    direct = base.record_certificate(m, key, 1)
    pattern, independent = band_signature(key, a)
    source_coefficients = band_coefficients(pattern, "source")
    actual_coefficients = band_coefficients(pattern, "actual")
    source = evaluate_band(source_coefficients, a, independent)
    actual = evaluate_band(actual_coefficients, a, independent)
    require(source == direct["source_offset"], (m, key, "source band", source, direct))
    require(actual == direct["actual_offset"], (m, key, "actual band", actual, direct))
    require(source - actual == direct["depth_two_residual"] + direct["third_cycle_residual"],
            (m, key, "residual decomposition"))
    return {
        "key": base.record_key(key), "D": direct["D"], "j": direct["j"],
        "a": a, "b": 1, "t": direct["t"], "band": pattern_id(pattern),
        "independent_Y_positions": list(independent),
        "source_offset": source, "actual_b_one_offset": actual,
        "source_x": gamma + source, "actual_x": gamma + actual,
        "depth_two_residual": direct["depth_two_residual"],
        "third_cycle_residual": direct["third_cycle_residual"],
        "direct_z3": direct["z3"],
    }


def actual_base_band_polynomial(m: int) -> collections.Counter:
    _, gamma = base.parameters(m, 1)
    return counter((gamma + record["actual_b_one_offset"], 1)
                   for record in (record_band_certificate(m, key) for key in base.catalog(m)))


def cell_replay(m: int, include_records: bool = True) -> dict:
    a, gamma = base.parameters(m, 1)
    source = collections.Counter()
    actual = collections.Counter()
    rows = []
    digest = hashlib.sha256()
    for key in base.catalog(m):
        certificate = record_band_certificate(m, key)
        source[certificate["source_x"]] += 1
        actual[certificate["actual_x"]] += 1
        row = certificate if include_records else {
            "key": certificate["key"], "source_x": certificate["source_x"],
            "actual_x": certificate["actual_x"],
        }
        base.update_digest(digest, row)
        if include_records:
            rows.append(row)
    source = counter(source.items())
    actual = counter(actual.items())
    expected_source = base.source_polynomial(m, 1)
    expected_actual = base.actual_coordinate_polynomial(m, 1)
    require(source == expected_source, (m, "catalog source"))
    require(actual == expected_actual, (m, "external actual"))
    defect = difference(source, actual)
    require(not defect, (m, "base cell defect", defect))
    return {
        "m": m, "a": a, "b": 1, "gamma": gamma, "records": base.catalog_size(m),
        "source_x": sparse(source), "actual_b_one_x": sparse(actual),
        "source_minus_actual_x": sparse(defect),
        "source_offsets": sparse(counter((exponent - gamma, coefficient)
                                         for exponent, coefficient in source.items())),
        "actual_b_one_offsets": sparse(counter((exponent - gamma, coefficient)
                                               for exponent, coefficient in actual.items())),
        "direct_coordinate_records_checked": base.catalog_size(m),
        "base_transport_proved_for_all_a_by_symbolic_certificate": True,
        "record_permutation_constructed": False,
        "records_sha256": digest.hexdigest(), "record_rows": rows,
    }


def build_analysis() -> dict:
    symbolic = symbolic_transport_certificate()
    band_catalog = band_rule_catalog()
    cells = [cell_replay(m, include_records=True) for m in REPLAY_ORDERS]
    records = sum(row["records"] for row in cells)
    require(len(cells) == 13 and records == 6994, (len(cells), records))
    require(all(not row["source_minus_actual_x"] for row in cells), "base replay defect")
    order_rows = [{"m": row["m"], "a": row["a"], "records": row["records"],
                   "source_actual_defect_empty": not row["source_minus_actual_x"]}
                  for row in cells]
    return {
        "round": ROUND, "documentation_section": SECTION,
        "construction": "delta-four b=1 band formulas and exact bivariate simplex-sum transport",
        "proof_scope": {
            "band_formulas": "120 source/actual bands, including 116 nonstar actual rules, cover the complete Section 272 catalog",
            "symbolic_transport": "with y=x^a and N=a-2, source and actual simplex sums have the same 18-term numerator after clearing the common denominator and combining like terms",
            "proved": "T3_(m,m-4,1)=V3_(m,m-4,1) for every m>=6, by arbitrary-a band formulas and an exact rational-function identity",
            "not_proved": "delta=4 transport for arbitrary b, adjacent-b cycles, a record-level base permutation, a short common Laurent closed form, arbitrary fixed inner pairs, T_(m,3)=Q_(m,3), and candidate d=2 targets remain unproved",
        },
        "band_rule_catalog": band_catalog,
        "symbolic_transport_certificate": symbolic,
        "coordinate_replay": {"orders": list(REPLAY_ORDERS), "order_rows": order_rows,
                              "cells": cells, "coordinate_cells": len(cells),
                              "coordinate_records": records},
        "summary": {
            "band_rules": band_catalog["rules"],
            "nonstar_actual_band_rules": band_catalog["nonstar_actual_rules"],
            "coordinate_cells": len(cells), "coordinate_records": records,
            "symbolic_common_numerator_terms": symbolic["source_numerator_terms"],
            "symbolic_difference_terms": len(symbolic["source_minus_actual_xy_coefficients"]),
            "delta_four_base_band_formulas_all_orders_proved": True,
            "delta_four_b_one_transport_all_orders_proved": True,
            "delta_four_base_record_permutation_constructed": False,
            "delta_four_short_common_Laurent_closed_form_proved": False,
            "delta_four_arbitrary_b_transport_all_orders_proved": False,
            "delta_four_adjacent_b_cycle_basis_constructed": False,
            "extreme_delta_four_or_higher_transport_all_orders_proved": False,
            "arbitrary_delta_transport_all_orders_proved": False,
            "fixed_inner_pair_transport_all_orders_proved": False,
            "depth_three_source_transport_all_orders_proved": False,
            "candidate234A_depth_two_proved": False,
            "candidate234B_depth_two_proved": False,
            "candidate234_general_depth_proved": False,
            "arbitrary_k_kernel_formula_proved": False,
            "target_four_branch_recursion_proved": False,
            "general_marginal_proved": False,
            "natural_area_partner_found": False,
            "original_problem_solved": False,
            "finite_checks_are_not_arbitrary_order_proof": True,
            "arbitrary_order_proof_is_symbolic_identity": True,
            "reads_saved_target_to_construct": False,
            "solver_used_to_construct": False,
            "third_party_pdf_or_full_text_saved": False,
            "package_created": False, "branch01_touched": False,
            "previous_witness_overwritten": False, "force_used": False,
            "main_merged": False, "uploaded": False, "next_round_started": False,
        },
    }


def verify_witness(path: Path = DEFAULT_WITNESS) -> dict:
    raw = path.read_bytes()
    saved = json.loads(raw)
    require(raw == canonical_bytes(saved), (str(path), "noncanonical JSON"))
    require(saved == build_analysis(), (str(path), "fresh construction mismatch"))
    return {"verified": True, "round": ROUND, "documentation_section": SECTION,
            "bytes": len(raw), "sha256": hashlib.sha256(raw).hexdigest()}


def write_new(analysis: dict, path: Path = DEFAULT_WITNESS) -> dict:
    require(not path.exists(), (str(path), "refuse to overwrite an existing witness"))
    raw = canonical_bytes(analysis)
    require(json.loads(raw) == analysis, "JSON round trip")
    path.write_bytes(raw)
    require(path.read_bytes() == raw, (str(path), "write mismatch"))
    return {"written": True, "path": str(path), "bytes": len(raw),
            "sha256": hashlib.sha256(raw).hexdigest()}


def main() -> None:
    parser = argparse.ArgumentParser()
    parser.add_argument("--verify", action="store_true")
    parser.add_argument("--write-new", action="store_true")
    args = parser.parse_args()
    require(not (args.verify and args.write_new), "choose at most one action")
    if args.verify:
        result = verify_witness()
        print(json.dumps(result, ensure_ascii=False, sort_keys=True))
        return
    analysis = build_analysis()
    if args.write_new:
        result = write_new(analysis)
        print(json.dumps(result, ensure_ascii=False, sort_keys=True))
        return
    sys.stdout.buffer.write(canonical_bytes(analysis))


if __name__ == "__main__":
    main()
