"""Independent round-243 verifier: exact external-crossing residual for the generalized Raney cycle.

The arbitrary-order result is a target-side defect interface for candidate
234.A.  The cycle P(1A0)S -> S0P1A is bijective but generally not weight
preserving.  Its residual is decomposed exactly into left/right external
coordinate crossings and a central negative-coordinate penalty.  Finite
asymmetry certificates reject residual-reversing bijections only on the named
layers; they do not refute aggregate cancellation or either q-Raney candidate.
No saved target, solver, or external symbolic package is used.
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
DEFAULT_WITNESS = ROOT / "见证" / "运输" / "oblomkov-raney-cycle-transport-defect.json"
ROUND = 243
SECTION = 249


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


def cycle_data(factors, mark: int) -> dict:
    """Return X P(1A0)S Y -> X S0P1A Y and all local coordinates."""
    factors = tuple(factors)
    require(len(factors) % 2 == 1, factors)
    d = (len(factors) - 1) // 2
    components = dyck_components(factors[d])
    require(type(mark) is int and 0 <= mark < len(components), (factors, mark))
    P = "".join(components[:mark])
    A = components[mark][1:-1]
    S = "".join(components[mark + 1:])
    X = "".join(factors[i] + "0" for i in range(d))
    Y = "".join("1" + factors[d + i + 1] for i in range(d))
    source = raney_rebuild(factors)
    require(source == X + P + "1" + A + "0" + S + Y, (factors, mark))
    target_factors = factors[:d] + (S, P, A) + factors[d + 1:]
    target = raney_rebuild(target_factors)
    require(target == X + S + "0" + P + "1" + A + Y, (factors, mark))
    require(raney_decomposition(target) == target_factors, (factors, mark))
    require(depth(target) == d + 1, (factors, mark))
    return {
        "d": d, "factors": factors, "mark": mark, "P": P, "A": A, "S": S,
        "X": X, "Y": Y, "source": source, "target": target,
        "target_factors": target_factors,
    }


def cycle_factors(factors, mark: int) -> tuple:
    return cycle_data(factors, mark)["target_factors"]


def inverse_cycle_factors(expanded) -> tuple[tuple, int]:
    expanded = tuple(expanded)
    require(len(expanded) % 2 == 1 and len(expanded) >= 3, expanded)
    next_depth = (len(expanded) - 1) // 2
    require(next_depth >= 1, expanded)
    d = next_depth - 1
    S, P, A = expanded[d:d + 3]
    factors = expanded[:d] + (P + "1" + A + "0" + S,) + expanded[d + 3:]
    mark = len(dyck_components(P))
    require(cycle_factors(factors, mark) == expanded, (expanded, factors, mark))
    return factors, mark


def penalty_step(value: int) -> int:
    """g(value-1)-g(value), g(t)=1-2t for t<=0 and g(t)=0 otherwise."""
    require(type(value) is int, value)
    return 2 * int(value <= 0) + int(value == 1)


def external_coordinates(data: dict) -> tuple[tuple[int, ...], tuple[int, ...]]:
    central = data["P"] + "1" + data["A"] + "0" + data["S"]
    b = b_values(data["source"])
    left_size = data["X"].count("1")
    central_size = central.count("1")
    left = b[:left_size]
    right = b[left_size + central_size:]
    require(len(left) + central_size + len(right) == len(b), data)
    return left, right


def residual_components(factors, mark: int) -> dict:
    """Exact r=U(source)+mark+1-U(target), split into DL, DR and H."""
    data = cycle_data(factors, mark)
    d = data["d"]
    left, right = external_coordinates(data)
    L = collections.Counter(left)
    R = collections.Counter(right)
    p = b_values(data["P"])
    a = b_values(data["A"])
    DL = (sum(L[t - d - 1] - L[t - d + 1] for t in p)
          + sum(L[t - d] - L[t - d + 2] for t in a)
          + L[-d] - L[2 - d])
    DR = (sum(R[t - d - 2] - R[t - d] for t in p)
          + sum(R[t - d - 1] - R[t - d + 1] for t in a)
          + R[-d - 1] - R[1 - d])
    H = (sum(penalty_step(t - d) for t in p)
         + sum(penalty_step(t + 1 - d) for t in a)
         + penalty_step(1 - d))
    source_U = statistics(data["source"])["U"]
    target_U = statistics(data["target"])["U"]
    residual = source_U + mark + 1 - target_U
    require(mark == len(dyck_components(data["P"])), data)
    require(residual == mark + 1 - DL - DR - H,
            (factors, mark, residual, DL, DR, H, left, right))
    require(target_U - source_U == DL + DR + H,
            (factors, mark, source_U, target_U, DL, DR, H))
    if d == 0:
        require(not left and not right and DL == 0 and DR == 0, data)
        require(H == mark + 1 and residual == 0, (data, H, residual))
    return {
        **data, "left_coordinates": left, "right_coordinates": right,
        "source_U": source_U, "target_U": target_U,
        "transport_exponent": source_U + mark + 1,
        "left_crossing": DL, "right_crossing": DR,
        "central_penalty": H, "residual": residual,
    }


def inverse_residual(expanded) -> dict:
    factors, mark = inverse_cycle_factors(expanded)
    row = residual_components(factors, mark)
    require(row["target_factors"] == tuple(expanded), expanded)
    return row


def cycle_regression() -> dict:
    systems = []
    total_records = 0
    depth_zero_records = 0
    for d in range(5):
        for total in range(6):
            digest = hashlib.sha256()
            targets = []
            residual_histogram = collections.Counter()
            for factors in factor_configurations(d, total):
                for mark in range(len(dyck_components(factors[d]))):
                    row = residual_components(factors, mark)
                    restored, recovered = inverse_cycle_factors(row["target_factors"])
                    require((restored, recovered) == (factors, mark),
                            (factors, mark, restored, recovered))
                    inverse = inverse_residual(row["target_factors"])
                    require(inverse["residual"] == row["residual"] and
                            inverse["transport_exponent"] == row["transport_exponent"],
                            (factors, mark, inverse))
                    targets.append(row["target_factors"])
                    residual_histogram[row["residual"]] += 1
                    depth_zero_records += int(d == 0)
                    update_digest(digest, [
                        list(factors), mark, list(row["target_factors"]),
                        row["source_U"], row["target_U"], row["residual"],
                        row["left_crossing"], row["right_crossing"],
                        row["central_penalty"], list(row["left_coordinates"]),
                        list(row["right_coordinates"]),
                    ])
            target_count = 0
            if total:
                expected = set(factor_configurations(d + 1, total - 1))
                target_count = len(expected)
                require(len(targets) == len(set(targets)), (d, total, "cycle not injective"))
                require(set(targets) == expected, (d, total, "cycle not surjective"))
            else:
                require(not targets, (d, total))
            total_records += len(targets)
            systems.append({
                "depth": d, "source_dyck_semilength": total,
                "marked_records": len(targets), "target_configurations": target_count,
                "inverse_and_exact_formula_checks": len(targets),
                "residual_histogram": sparse(residual_histogram),
                "record_digest": digest.hexdigest(),
            })
    return {
        "depth_range": [0, 4], "source_dyck_semilength_range": [0, 5],
        "systems": systems, "total_marked_records": total_records,
        "depth_zero_records": depth_zero_records,
        "finite_checks_are_not_the_arbitrary_order_proof": True,
    }


def layer_distribution(m: int, d: int) -> collections.Counter:
    return collections.Counter(statistics(word)["U"] for word in words(m)
                               if depth(word) == d)


def finite_interface_census(maximum_m: int = 6) -> list[dict]:
    rows = []
    for m in range(1, maximum_m + 1):
        layers = [layer_distribution(m, d) for d in range(m + 1)]
        for d in range(m):
            Q_next = layers[d + 1]
            transported = collections.Counter()
            target_side = collections.Counter()
            residuals = collections.Counter()
            digest = hashlib.sha256()
            targets = set()
            source_words = 0
            pointwise_nonzero = 0
            external_nonzero = 0
            penalty_differs_from_base = 0
            for source in words(m):
                if depth(source) != d:
                    continue
                source_words += 1
                factors = raney_decomposition(source)
                for mark in range(len(dyck_components(factors[d]))):
                    row = residual_components(factors, mark)
                    target = row["target"]
                    targets.add(target)
                    transported[row["transport_exponent"]] += 1
                    residuals[row["residual"]] += 1
                    pointwise_nonzero += int(row["residual"] != 0)
                    external_nonzero += int(row["left_crossing"] != 0 or
                                            row["right_crossing"] != 0)
                    penalty_differs_from_base += int(row["central_penalty"] != mark + 1)
                    inverse = inverse_residual(row["target_factors"])
                    require(inverse["transport_exponent"] == row["transport_exponent"] and
                            inverse["residual"] == row["residual"], (source, mark, row, inverse))
                    target_side[inverse["target_U"] + inverse["residual"]] += 1
                    update_digest(digest, [source, mark, target, row["source_U"],
                                           row["target_U"], row["left_crossing"],
                                           row["right_crossing"], row["central_penalty"],
                                           row["residual"]])
            expected_targets = {word for word in words(m) if depth(word) == d + 1}
            require(targets == expected_targets, (m, d, "target layer coverage"))
            require(transported == target_side, (m, d, "source/target interface"))
            defect = signed_difference(transported, Q_next)
            target_defect = signed_difference(target_side, Q_next)
            require(defect == target_defect, (m, d, "two defect computations"))
            # A finite regression only: the arbitrary-order theorem is the exact interface.
            require(not defect, (m, d, "finite candidate-A regression", defect))
            symmetric = all(residuals[value] == residuals[-value]
                            for value in list(residuals))
            rows.append({
                "m": m, "d": d, "source_words": source_words,
                "marked_records": sum(transported.values()),
                "target_words": len(targets), "Q_next": sparse(Q_next),
                "transported_polynomial": sparse(transported),
                "target_side_defect": sparse(target_defect),
                "residual_histogram": sparse(residuals),
                "residual_histogram_symmetric": symmetric,
                "pointwise_nonzero_residuals": pointwise_nonzero,
                "records_with_external_crossing": external_nonzero,
                "records_with_penalty_different_from_depth_zero": penalty_differs_from_base,
                "transport_digest": digest.hexdigest(),
            })
    return rows


def explicit_examples(census: list[dict]) -> dict:
    positive = residual_components(("10", "10", ""), 0)
    negative = residual_components(("", "1100", ""), 0)
    require((positive["source"], positive["target"], positive["residual"]) ==
            ("100101", "100011", 1), positive)
    require((negative["source"], negative["target"], negative["residual"]) ==
            ("011001", "001101", -1), negative)
    for row in (positive, negative):
        restored = inverse_residual(row["target_factors"])
        require(restored["factors"] == row["factors"] and
                restored["mark"] == row["mark"] and
                restored["residual"] == row["residual"], row)

    first = next(row for row in census if row["m"] == 5 and row["d"] == 1)
    second = next(row for row in census if row["m"] == 5 and row["d"] == 2)
    require(first["residual_histogram"] ==
            [[-3, 4], [-2, 9], [-1, 9], [0, 28], [1, 15], [2, 7], [3, 2], [4, 1]],
            first)
    require(second["residual_histogram"] ==
            [[-3, 1], [-2, 1], [-1, 4], [0, 22], [1, 5], [2, 2]], second)
    require(not first["residual_histogram_symmetric"] and
            not second["residual_histogram_symmetric"] and
            not first["target_side_defect"] and not second["target_side_defect"],
            (first, second))

    # Recompute the smallest B account directly; do not import a saved target.
    Q1 = layer_distribution(2, 1)
    Q2 = layer_distribution(2, 2)
    B0 = collections.Counter()
    B1 = collections.Counter()
    for source in words(2):
        if depth(source) != 1:
            continue
        factors = raney_decomposition(source)
        U = statistics(source)["U"]
        central_components = len(dyck_components(factors[1]))
        B0[U + central_components] += 1
        for mark in range(len(dyck_components(factors[0]))):
            B1[U + central_components + mark + 1] += 1
    B_base = signed_difference(B0, Q1)
    B_lift = signed_difference(B1, Q2)
    B_sum = collections.Counter(B_base)
    B_sum.update(B_lift)
    B_sum = collections.Counter({key: value for key, value in B_sum.items() if value})
    require(B_base == collections.Counter({3: -1, 4: 1}), B_base)
    require(B_lift == collections.Counter({3: 1, 4: -1}), B_lift)
    require(not B_sum, B_sum)

    def brief(row: dict) -> dict:
        return {
            key: row[key] for key in
            ("source", "target", "factors", "target_factors", "mark", "P", "A", "S",
             "left_coordinates", "right_coordinates", "source_U", "target_U",
             "transport_exponent", "left_crossing", "right_crossing",
             "central_penalty", "residual")
        }

    return {
        "positive_external_residual": brief(positive),
        "negative_central_residual": brief(negative),
        "asymmetric_layers_with_zero_polynomial_defect": [first, second],
        "smallest_B_two_defect_account": {
            "m": 2, "d": 1, "B_base_defect": sparse(B_base),
            "B_lift_defect": sparse(B_lift), "B_two_defect_sum": sparse(B_sum),
            "warning": "B requires joint cancellation; the A cycle interface is not a B proof.",
        },
    }


def build_analysis() -> dict:
    regression = cycle_regression()
    census = finite_interface_census()
    examples = explicit_examples(census)
    asymmetric = [
        {"m": row["m"], "d": row["d"],
         "residual_histogram": row["residual_histogram"],
         "target_side_defect": row["target_side_defect"]}
        for row in census if not row["residual_histogram_symmetric"]
    ]
    raw = {
        "round": ROUND,
        "section": SECTION,
        "construction": {
            "local_operation": "X P(1A0)S Y -> X S0P1A Y",
            "factor_operation": "F[:d]+(P(1A0)S,)+F[d+1:] -> F[:d]+(S,P,A)+F[d+1:]",
            "inverse": "read (S,P,A) in the three central target slots and recover mark c(P)",
            "target_residual": "r=U(source)+c(P)+1-U(target)",
            "defect_interface": "sum_y x^U(y)(x^r(y)-1)",
            "reads_saved_target_coefficients": False,
            "uses_solver": False,
            "uses_external_symbolic_software": False,
        },
        "exact_formula": {
            "coordinates": "p=b(P), a=b(A); L,R are unchanged external left/right b-coordinates",
            "penalty_step": "h(t)=2 for t<=0, h(1)=1, and h(t)=0 for t>1",
            "internal_dinv_cancellation": "the depth-zero ordered-pair identities persist after a common -d shift",
            "delta_U": "U(target)-U(source)=DL+DR+H",
            "residual": "r=c(P)+1-DL-DR-H",
            "depth_zero_reduction": "L=R=empty, H=c(P)+1, DL=DR=r=0",
            "arbitrary_order_theorem": True,
        },
        "cycle_regression": regression,
        "finite_interface_census": census,
        "explicit_examples": examples,
        "residual_reversing_obstructions": {
            "asymmetric_layers": asymmetric,
            "scope": ("On each listed finite target layer, no bijection can send every residual r "
                      "to -r, because the residual histogram itself is asymmetric. This does not "
                      "exclude U-weighted polynomial cancellation, other involutions, or other layers."),
        },
        "verification_summary": {
            "cycle_systems": len(regression["systems"]),
            "cycle_records": regression["total_marked_records"],
            "depth_zero_records": regression["depth_zero_records"],
            "finite_interface_layers": len(census),
            "finite_interface_records": sum(row["marked_records"] for row in census),
            "asymmetric_layers": len(asymmetric),
            "all_finite_polynomial_defects_vanish": all(not row["target_side_defect"]
                                                        for row in census),
            "finite_computation_is_not_arbitrary_order_weighted_proof": True,
        },
        "scope_boundary": (
            "Arbitrary-order results are the generalized-cycle bijection, its exact left/right "
            "external-crossing and central-penalty residual formula, and the equivalent target-side "
            "defect interface for candidate 234.A. Depth zero reduces to the proved primitive-cycle "
            "law. General candidate 234.A is not proved: residual asymmetry does not refute its "
            "aggregate cancellation, and vanishing finite defects are not an arbitrary-order proof. "
            "Candidate 234.B still requires its base and lift defects jointly. Equality of the two "
            "marked polynomials, the arbitrary-k kernel formula, four-branch recursion, general "
            "marginal, natural area partner, and original problem remain unresolved. No round 244 "
            "is started."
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
