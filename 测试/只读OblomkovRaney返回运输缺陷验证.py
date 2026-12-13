"""Independent round-244 verifier: return transport and joint candidate-B interface.

The arbitrary-order construction is the return-slot cycle
X P(1A0)S 0 C Y -> X S 0 P 0 A 1 C Y.  Its internal dinv difference does
not generally vanish.  We prove an exact decomposition into that internal
difference, left/right external crossings, and negative-coordinate penalties.
The depth-one slice has a further closed specialization.  Rewriting both the
base and lift defects of candidate 234.B gives one signed joint interface;
this is not an arbitrary-order proof that the interface vanishes.  No saved
target, solver, or external symbolic package is used.
"""
from __future__ import annotations

import argparse
import collections
from functools import lru_cache
import hashlib
import itertools
import json
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[1]
DEFAULT_WITNESS = ROOT / "见证" / "运输" / "oblomkov-raney-return-transport-defect.json"
ROUND = 244
SECTION = 250


class VerificationError(ValueError):
    pass


def require(condition: bool, message) -> None:
    if not condition:
        raise VerificationError(message)


def canonical_bytes(payload) -> bytes:
    return (json.dumps(payload, ensure_ascii=False, sort_keys=True, indent=2) + "\n").encode()


def sparse(counter: collections.Counter) -> list[list[int]]:
    return [[key, counter[key]] for key in sorted(counter) if counter[key]]


def signed_difference(left: collections.Counter, right: collections.Counter) -> collections.Counter:
    answer = collections.Counter(left)
    answer.subtract(right)
    return collections.Counter({key: value for key, value in answer.items() if value})


def signed_sum(*counters: collections.Counter) -> collections.Counter:
    answer = collections.Counter()
    for counter in counters:
        answer.update(counter)
    return collections.Counter({key: value for key, value in answer.items() if value})


def update_digest(digest, payload) -> None:
    digest.update(canonical_bytes(payload))


@lru_cache(maxsize=None)
def words(n: int) -> tuple[str, ...]:
    require(type(n) is int and n >= 0, n)
    if n == 0:
        return ("",)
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
    require(depth(word) == 0 and word.count("0") == word.count("1"), word)
    cuts = zero_cuts(word)
    return tuple(word[cuts[i]:cuts[i + 1]] for i in range(len(cuts) - 1))


@lru_cache(maxsize=None)
def dyck_words(n: int) -> tuple[str, ...]:
    return tuple(word for word in words(n) if depth(word) == 0)


@lru_cache(maxsize=None)
def raney_decomposition(word: str) -> tuple[str, ...]:
    require(word in words(len(word) // 2) and len(word) % 2 == 0, word)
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
    require(all(depth(factor) == 0 and factor.count("0") == factor.count("1")
                for factor in factors), factors)
    if d == 0:
        return factors[0]
    answer = ""
    for i in range(d):
        answer += factors[i] + "0"
    answer += factors[d]
    for i in range(d):
        answer += "1" + factors[d + i + 1]
    return answer


def factor_configurations(d: int, total: int):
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


def return_cycle_data(factors, mark: int) -> dict:
    """Return X R0C Y -> X S0P0A1C Y with R=P(1A0)S."""
    factors = tuple(factors)
    require(len(factors) % 2 == 1 and len(factors) >= 3, factors)
    d = (len(factors) - 1) // 2
    require(d >= 1, factors)
    e = d - 1
    R, C = factors[e], factors[d]
    components = dyck_components(R)
    require(type(mark) is int and 0 <= mark < len(components), (factors, mark))
    P = "".join(components[:mark])
    A = components[mark][1:-1]
    S = "".join(components[mark + 1:])
    X = "".join(factors[i] + "0" for i in range(e))
    Y = "".join("1" + factors[d + i + 1] for i in range(d))
    source = raney_rebuild(factors)
    require(source == X + P + "1" + A + "0" + S + "0" + C + Y,
            (factors, mark, source))
    target_factors = factors[:e] + (S, P, A) + factors[d:]
    target = raney_rebuild(target_factors)
    require(target == X + S + "0" + P + "0" + A + "1" + C + Y,
            (factors, mark, target))
    require(raney_decomposition(target) == target_factors, (factors, mark))
    require(depth(target) == d + 1, (factors, mark))
    return {
        "d": d, "e": e, "factors": factors, "mark": mark,
        "P": P, "A": A, "S": S, "R": R, "C": C, "X": X, "Y": Y,
        "source": source, "target": target, "target_factors": target_factors,
        "central_components": len(dyck_components(C)),
    }


def return_cycle_factors(factors, mark: int) -> tuple:
    return return_cycle_data(factors, mark)["target_factors"]


def inverse_return_cycle_factors(expanded) -> tuple[tuple, int]:
    expanded = tuple(expanded)
    require(len(expanded) % 2 == 1 and len(expanded) >= 5, expanded)
    next_depth = (len(expanded) - 1) // 2
    require(next_depth >= 2, expanded)
    d = next_depth - 1
    S, P, A = expanded[d - 1:d + 2]
    factors = expanded[:d - 1] + (P + "1" + A + "0" + S,) + expanded[d + 2:]
    mark = len(dyck_components(P))
    require(return_cycle_factors(factors, mark) == expanded,
            (expanded, factors, mark))
    return factors, mark


def crossing(left, right) -> int:
    return sum(x - y in (0, 1) for x in left for y in right)


def shifted(values, amount: int) -> tuple[int, ...]:
    return tuple(value + amount for value in values)


def dinv_of_sequence(values) -> int:
    values = tuple(values)
    return sum(values[i] - values[j] in (0, 1)
               for i in range(len(values)) for j in range(i + 1, len(values)))


def penalty_step(value: int) -> int:
    """g(value-1)-g(value), g(t)=1-2t for t<=0 and g(t)=0 otherwise."""
    require(type(value) is int, value)
    return 2 * int(value <= 0) + int(value == 1)


def left_down_crossing(counts: collections.Counter, value: int, amount: int) -> int:
    require(amount >= 1, (value, amount))
    return (counts[value - amount] + counts[value - amount + 1]
            - counts[value] - counts[value + 1])


def right_down_crossing(counts: collections.Counter, value: int, amount: int) -> int:
    require(amount >= 1, (value, amount))
    return (counts[value - amount] + counts[value - amount - 1]
            - counts[value] - counts[value - 1])


def external_coordinates(data: dict) -> tuple[tuple[int, ...], tuple[int, ...]]:
    b = b_values(data["source"])
    target_b = b_values(data["target"])
    left_size = data["X"].count("1")
    return_size = data["R"].count("1")
    left = b[:left_size]
    right = b[left_size + return_size:]
    require(left == target_b[:left_size], data)
    require(right == target_b[left_size + return_size:], data)
    require(len(left) + return_size + len(right) == len(b), data)
    return left, right


def residual_components(factors, mark: int) -> dict:
    """Exact candidate-B lift residual, including nonzero internal dinv."""
    data = return_cycle_data(factors, mark)
    d, e = data["d"], data["e"]
    left, right = external_coordinates(data)
    L, R = collections.Counter(left), collections.Counter(right)
    p = b_values(data["P"])
    a = b_values(data["A"])
    s = b_values(data["S"])
    source_local = shifted(p + (1,) + shifted(a, 1) + s, -e)
    target_local = shifted(s + shifted(p, -1) + shifted(a, -2) + (-1,), -e)
    b = b_values(data["source"])
    target_b = b_values(data["target"])
    left_size = data["X"].count("1")
    return_size = data["R"].count("1")
    require(b[left_size:left_size + return_size] == source_local,
            (factors, mark, source_local, b))
    require(target_b[left_size:left_size + return_size] == target_local,
            (factors, mark, target_local, target_b))

    Pn, An = collections.Counter(p), collections.Counter(a)
    internal = (crossing(shifted(a, -1), s) + crossing(a, p)
                - crossing(s, a) - crossing(shifted(p, -1), a)
                + An[1] + An[2] - Pn[2] - len(dyck_components(data["S"])))
    direct_internal = dinv_of_sequence(target_local) - dinv_of_sequence(source_local)
    require(internal == direct_internal,
            (factors, mark, internal, direct_internal, source_local, target_local))

    DL = (sum(left_down_crossing(L, t - e, 1) for t in p)
          + sum(left_down_crossing(L, t + 1 - e, 3) for t in a)
          + left_down_crossing(L, 1 - e, 2))
    DR = (sum(right_down_crossing(R, t - e, 1) for t in p)
          + sum(right_down_crossing(R, t + 1 - e, 3) for t in a)
          + right_down_crossing(R, 1 - e, 2))
    H = (sum(penalty_step(t - e) for t in p)
         + sum(penalty_step(t + 1 - e) + penalty_step(t - e)
               + penalty_step(t - 1 - e) for t in a)
         + penalty_step(1 - e) + penalty_step(-e))

    depth_one_penalty = None
    depth_one_right = None
    if d == 1:
        depth_one_penalty = mark + 3 + 3 * An[1] + An[2]
        depth_one_right = (
            sum(R[t - 2] - R[t] for t in p)
            + sum(R[t - 2] + R[t - 3] - R[t] - R[t + 1] for t in a)
            + R[-1] + R[-2] - R[0] - R[1]
        )
        require(not left and DL == 0, (factors, mark, left, DL))
        require(H == depth_one_penalty, (factors, mark, H, depth_one_penalty))
        require(DR == depth_one_right, (factors, mark, DR, depth_one_right))

    source_U = statistics(data["source"])["U"]
    target_U = statistics(data["target"])["U"]
    transport_exponent = source_U + data["central_components"] + mark + 1
    residual = transport_exponent - target_U
    require(target_U - source_U == internal + DL + DR + H,
            (factors, mark, source_U, target_U, internal, DL, DR, H))
    require(residual == data["central_components"] + mark + 1 - internal - DL - DR - H,
            (factors, mark, residual))
    if d == 1:
        require(residual == (data["central_components"] - 2 - 3 * An[1] - An[2]
                             - internal - depth_one_right),
                (factors, mark, residual, depth_one_right))
    return {
        **data, "left_coordinates": left, "right_coordinates": right,
        "source_local_coordinates": source_local,
        "target_local_coordinates": target_local,
        "source_U": source_U, "target_U": target_U,
        "transport_exponent": transport_exponent,
        "internal_dinv": internal, "direct_internal_dinv": direct_internal,
        "left_crossing": DL, "right_crossing": DR, "penalty": H,
        "depth_one_penalty": depth_one_penalty,
        "depth_one_right_crossing": depth_one_right,
        "residual": residual,
    }


def inverse_residual(expanded) -> dict:
    factors, mark = inverse_return_cycle_factors(expanded)
    row = residual_components(factors, mark)
    require(row["target_factors"] == tuple(expanded), expanded)
    return row


def return_regression() -> dict:
    systems = []
    total_records = 0
    depth_one_records = 0
    nonzero_internal_records = 0
    for d in range(1, 5):
        for total in range(6):
            digest = hashlib.sha256()
            targets = []
            residual_histogram = collections.Counter()
            internal_histogram = collections.Counter()
            for factors in factor_configurations(d, total):
                for mark in range(len(dyck_components(factors[d - 1]))):
                    row = residual_components(factors, mark)
                    restored, recovered = inverse_return_cycle_factors(row["target_factors"])
                    require((restored, recovered) == (factors, mark),
                            (factors, mark, restored, recovered))
                    inverse = inverse_residual(row["target_factors"])
                    require(inverse["residual"] == row["residual"] and
                            inverse["transport_exponent"] == row["transport_exponent"],
                            (factors, mark, inverse))
                    targets.append(row["target_factors"])
                    residual_histogram[row["residual"]] += 1
                    internal_histogram[row["internal_dinv"]] += 1
                    depth_one_records += int(d == 1)
                    nonzero_internal_records += int(row["internal_dinv"] != 0)
                    update_digest(digest, [
                        list(factors), mark, list(row["target_factors"]),
                        list(row["source_local_coordinates"]),
                        list(row["target_local_coordinates"]),
                        row["source_U"], row["target_U"], row["internal_dinv"],
                        row["left_crossing"], row["right_crossing"], row["penalty"],
                        row["residual"], list(row["left_coordinates"]),
                        list(row["right_coordinates"]),
                    ])
            target_count = 0
            if total:
                expected = set(factor_configurations(d + 1, total - 1))
                target_count = len(expected)
                require(len(targets) == len(set(targets)), (d, total, "return not injective"))
                require(set(targets) == expected, (d, total, "return not surjective"))
            else:
                require(not targets, (d, total))
            total_records += len(targets)
            systems.append({
                "depth": d, "source_dyck_semilength": total,
                "marked_records": len(targets), "target_configurations": target_count,
                "inverse_coordinates_and_exact_formula_checks": len(targets),
                "residual_histogram": sparse(residual_histogram),
                "internal_dinv_histogram": sparse(internal_histogram),
                "record_digest": digest.hexdigest(),
            })
    return {
        "depth_range": [1, 4], "source_dyck_semilength_range": [0, 5],
        "systems": systems, "total_marked_records": total_records,
        "depth_one_records": depth_one_records,
        "nonzero_internal_dinv_records": nonzero_internal_records,
        "finite_checks_are_not_the_arbitrary_order_proof": True,
    }


def layer_distribution(m: int, d: int) -> collections.Counter:
    return collections.Counter(statistics(word)["U"] for word in words(m)
                               if depth(word) == d)


def finite_joint_interface_census(maximum_m: int = 7) -> list[dict]:
    rows = []
    for m in range(2, maximum_m + 1):
        layers = [layer_distribution(m, d) for d in range(m + 1)]
        for d in range(1, m + 1):
            Q = layers[d]
            Q_next = layers[d + 1] if d < m else collections.Counter()
            B0 = collections.Counter()
            B1_source = collections.Counter()
            B1_target = collections.Counter()
            residuals = collections.Counter()
            internal_histogram = collections.Counter()
            digest = hashlib.sha256()
            targets = set()
            nonzero_residual = 0
            nonzero_internal = 0
            nonzero_external = 0
            for source in words(m):
                if depth(source) != d:
                    continue
                factors = raney_decomposition(source)
                U = statistics(source)["U"]
                central_components = len(dyck_components(factors[d]))
                B0[U + central_components] += 1
                for mark in range(len(dyck_components(factors[d - 1]))):
                    row = residual_components(factors, mark)
                    target = row["target"]
                    targets.add(target)
                    B1_source[row["transport_exponent"]] += 1
                    residuals[row["residual"]] += 1
                    internal_histogram[row["internal_dinv"]] += 1
                    nonzero_residual += int(row["residual"] != 0)
                    nonzero_internal += int(row["internal_dinv"] != 0)
                    nonzero_external += int(row["left_crossing"] != 0 or
                                            row["right_crossing"] != 0)
                    inverse = inverse_residual(row["target_factors"])
                    require(inverse["transport_exponent"] == row["transport_exponent"] and
                            inverse["residual"] == row["residual"], (source, mark, row, inverse))
                    B1_target[inverse["target_U"] + inverse["residual"]] += 1
                    update_digest(digest, [
                        source, mark, target, row["source_U"], row["target_U"],
                        row["internal_dinv"], row["left_crossing"],
                        row["right_crossing"], row["penalty"], row["residual"],
                    ])
            expected_targets = {word for word in words(m) if depth(word) == d + 1}
            require(targets == expected_targets, (m, d, "return target coverage"))
            require(B1_source == B1_target, (m, d, "source/target lift interface"))
            base_defect = signed_difference(B0, Q)
            lift_defect = signed_difference(B1_source, Q_next)
            target_lift_defect = signed_difference(B1_target, Q_next)
            require(lift_defect == target_lift_defect, (m, d, "two lift defects"))
            two_defect_sum = signed_sum(base_defect, lift_defect)
            target_joint_defect = signed_sum(base_defect, target_lift_defect)
            direct_residual = signed_difference(signed_sum(B0, B1_source),
                                                signed_sum(Q, Q_next))
            require(two_defect_sum == target_joint_defect == direct_residual,
                    (m, d, "joint interface identities"))
            # Exhaustive finite regressions only; the theorem is the exact interface.
            require(not two_defect_sum, (m, d, "finite candidate-B regression", two_defect_sum))
            rows.append({
                "m": m, "d": d,
                "source_words": sum(Q.values()), "marked_records": sum(B1_source.values()),
                "target_words": len(targets),
                "Q_d": sparse(Q), "Q_next": sparse(Q_next),
                "B_base_polynomial": sparse(B0), "B_lift_polynomial": sparse(B1_source),
                "B_base_defect": sparse(base_defect),
                "B_lift_defect": sparse(lift_defect),
                "B_target_side_lift_defect": sparse(target_lift_defect),
                "B_two_defect_sum": sparse(two_defect_sum),
                "B_target_side_joint_defect": sparse(target_joint_defect),
                "residual_histogram": sparse(residuals),
                "internal_dinv_histogram": sparse(internal_histogram),
                "pointwise_nonzero_residuals": nonzero_residual,
                "nonzero_internal_dinv_records": nonzero_internal,
                "records_with_external_crossing": nonzero_external,
                "transport_digest": digest.hexdigest(),
            })
    return rows


def explicit_examples(census: list[dict]) -> dict:
    primitive = residual_components(("10", "", ""), 0)
    positive = residual_components(("1100", "", ""), 0)
    negative = residual_components(("1010", "", ""), 0)
    left = residual_components(("10", "10", "", "", ""), 0)
    require((primitive["source"], primitive["target"], primitive["source_U"],
             primitive["target_U"], primitive["internal_dinv"],
             primitive["left_crossing"], primitive["right_crossing"],
             primitive["penalty"], primitive["residual"]) ==
            ("1001", "0011", 2, 4, 0, 0, -1, 3, -1), primitive)
    require((positive["source"], positive["target"], positive["internal_dinv"]) ==
            ("110001", "001011", 1), positive)
    require((negative["source"], negative["target"], negative["internal_dinv"]) ==
            ("101001", "100011", -1), negative)
    require((left["source"], left["target"], left["left_crossing"]) ==
            ("10010011", "10000111", -1), left)
    for row in (primitive, positive, negative, left):
        restored = inverse_residual(row["target_factors"])
        require(restored["factors"] == row["factors"] and
                restored["mark"] == row["mark"] and
                restored["residual"] == row["residual"], row)

    smallest = next(row for row in census if (row["m"], row["d"]) == (2, 1))
    require(smallest["B_base_defect"] == [[3, -1], [4, 1]], smallest)
    require(smallest["B_lift_defect"] == [[3, 1], [4, -1]], smallest)
    require(smallest["B_target_side_joint_defect"] == [], smallest)
    require(smallest["residual_histogram"] == [[-1, 1]], smallest)

    def brief(row: dict) -> dict:
        return {
            key: row[key] for key in
            ("source", "target", "factors", "target_factors", "mark", "P", "A", "S",
             "R", "C", "source_local_coordinates", "target_local_coordinates",
             "left_coordinates", "right_coordinates", "source_U", "target_U",
             "central_components", "transport_exponent", "internal_dinv",
             "left_crossing", "right_crossing", "penalty", "depth_one_penalty",
             "depth_one_right_crossing", "residual")
        }

    return {
        "primitive_depth_one": brief(primitive),
        "positive_internal_dinv": brief(positive),
        "negative_internal_dinv": brief(negative),
        "depth_two_left_external_crossing": brief(left),
        "smallest_B_joint_account": smallest,
        "warning": ("The correct target is S0P0A1C, not S0P1A0C. "
                    "Internal dinv and external crossings cannot be omitted."),
    }


def build_analysis() -> dict:
    regression = return_regression()
    census = finite_joint_interface_census()
    examples = explicit_examples(census)
    raw = {
        "round": ROUND,
        "section": SECTION,
        "construction": {
            "local_operation": "X P(1A0)S 0 C Y -> X S 0 P 0 A 1 C Y",
            "factor_operation": ("F[:d-1]+(P(1A0)S,)+F[d:] -> "
                                 "F[:d-1]+(S,P,A)+F[d:]"),
            "inverse": ("read (S,P,A)=G[d-1:d+2], restore P(1A0)S, "
                        "and recover mark c(P)"),
            "local_coordinates": ("source=(p,1,a+1,s)-e; "
                                  "target=(s,p-1,a-2,-1)-e; e=d-1"),
            "target_residual": "r_B=U(source)+c(C)+c(P)+1-U(target)",
            "joint_defect_interface": ("sum_z x^U(z)(x^c(C)-1)+"
                                       "sum_y x^U(y)(x^r_B(y)-1)"),
            "reads_saved_target_coefficients": False,
            "uses_solver": False,
            "uses_external_symbolic_software": False,
        },
        "exact_formula": {
            "crossing": "K(x,y)=#{(s,q):x_s-y_q in {0,1}}",
            "internal_dinv": ("K(a-1,s)+K(a,p)-K(s,a)-K(p-1,a)+"
                              "N1(a)+N2(a)-N2(p)-c(S)"),
            "coordinate_descents": "P by 1, A by 3, special coordinate by 2; S and C fixed",
            "delta_U": "U(target)-U(source)=I+DL+DR+H",
            "residual": "r_B=c(C)+c(P)+1-I-DL-DR-H",
            "depth_one_slice": ("DL=0; H=c(P)+3+3N1(a)+N2(a); "
                                "DR has the explicit three-block formula in section 250"),
            "arbitrary_order_theorem": True,
        },
        "return_regression": regression,
        "finite_joint_interface_census": census,
        "explicit_examples": examples,
        "verification_summary": {
            "return_systems": len(regression["systems"]),
            "return_records": regression["total_marked_records"],
            "depth_one_records": regression["depth_one_records"],
            "nonzero_internal_dinv_regression_records":
                regression["nonzero_internal_dinv_records"],
            "finite_interface_layers": len(census),
            "finite_interface_records": sum(row["marked_records"] for row in census),
            "layers_with_nonzero_internal_dinv":
                sum(row["nonzero_internal_dinv_records"] > 0 for row in census),
            "all_finite_joint_polynomial_defects_vanish":
                all(not row["B_target_side_joint_defect"] for row in census),
            "finite_computation_is_not_arbitrary_order_weighted_proof": True,
        },
        "scope_boundary": (
            "Arbitrary-order results are the return-slot cycle bijection, its exact internal-dinv, "
            "left/right external-crossing and penalty formula, the closed depth-one specialization, "
            "and the equivalent signed joint base-plus-lift interface for candidate 234.B. The "
            "joint interface is not proved to vanish: finite cancellation is only regression "
            "evidence, and neither defect may be set to zero separately. This does not prove "
            "candidate 234.A, equality of the two marked polynomials, the arbitrary-k kernel "
            "formula, four-branch recursion, general marginal, natural area partner, or the "
            "original problem. Round 243 remains a separate A-side interface. No round 245 is started."
        ),
    }
    return json.loads(canonical_bytes(raw))


def write_new(result: dict, path=DEFAULT_WITNESS) -> None:
    path = Path(path)
    require(not path.exists(), (str(path), "refuse to overwrite"))
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_bytes(canonical_bytes(result))


def verify_witness(path=DEFAULT_WITNESS) -> None:
    path = Path(path)
    raw = path.read_bytes()
    saved = json.loads(raw)
    require(raw == canonical_bytes(saved), (str(path), "noncanonical witness"))
    require(saved == build_analysis(), (str(path), "witness differs from fresh construction"))


def main(argv=None) -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--write", action="store_true")
    parser.add_argument("--verify", action="store_true")
    args = parser.parse_args(argv)
    require(not (args.write and args.verify), "choose only one of --write/--verify")
    result = build_analysis()
    if args.write:
        write_new(result)
    elif args.verify:
        verify_witness()
    sys.stdout.buffer.write(canonical_bytes(result))


if __name__ == "__main__":
    main()
