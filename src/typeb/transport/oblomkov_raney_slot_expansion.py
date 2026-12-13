"""Round 242: Raney slot expansions and exact q-Raney transport defects.

The arbitrary-order construction is an unweighted bijection between primitive-
component marks in one Raney slot and all configurations of depth one larger.
It gives exact defect decompositions for candidates 234.A and 234.B, not their
weighted Q-interface.  A finite, exhaustive five-slot permutation audit is a
restricted obstruction only.  No saved target, solver, or external symbolic
package is used; all arithmetic is exact integer arithmetic.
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

ROOT = Path(__file__).resolve().parents[3]
DEFAULT_WITNESS = ROOT / "见证" / "运输" / "oblomkov-raney-slot-expansion.json"
ROUND = 242
SECTION = 248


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


def expand_factors(factors, offset: int, mark: int) -> tuple:
    """Replace P(1A0)S in one slot by three slots P,A,S."""
    factors = tuple(factors)
    require(len(factors) % 2 == 1, factors)
    d = (len(factors) - 1) // 2
    require(type(offset) is int and -d <= offset <= d, (d, offset))
    p = d + offset
    components = dyck_components(factors[p])
    require(type(mark) is int and 0 <= mark < len(components), (factors[p], mark))
    P = "".join(components[:mark])
    A = components[mark][1:-1]
    S = "".join(components[mark + 1:])
    expanded = [""] * (2 * d + 3)
    for i in range(p):
        expanded[i] = factors[i]
    expanded[p:p + 3] = [P, A, S]
    for i in range(p + 1, 2 * d + 1):
        expanded[i + 2] = factors[i]
    require(raney_decomposition(raney_rebuild(expanded)) == tuple(expanded),
            (factors, offset, mark, expanded))
    return tuple(expanded)


def inverse_expanded_factors(expanded, offset: int) -> tuple:
    """Inverse of expand_factors at the same offset; return source and mark."""
    expanded = tuple(expanded)
    require(len(expanded) % 2 == 1 and len(expanded) >= 3, expanded)
    next_depth = (len(expanded) - 1) // 2
    require(type(offset) is int and -next_depth + 1 <= offset <= next_depth - 1,
            (next_depth, offset))
    p = next_depth + offset
    P, A, S = expanded[p - 1:p + 2]
    d = next_depth - 1
    source_p = d + offset
    factors = [""] * (2 * d + 1)
    for i in range(source_p):
        factors[i] = expanded[i]
    factors[source_p] = P + "1" + A + "0" + S
    for i in range(source_p + 1, 2 * d + 1):
        factors[i] = expanded[i + 2]
    mark = len(dyck_components(P))
    require(expand_factors(factors, offset, mark) == expanded,
            (expanded, offset, factors, mark))
    return tuple(factors), mark


def expand_word(word: str, offset: int, mark: int) -> str:
    return raney_rebuild(expand_factors(raney_decomposition(word), offset, mark))


def layer_distribution(n: int, d: int) -> collections.Counter:
    return collections.Counter(statistics(word)["U"] for word in words(n)
                               if depth(word) == d)


def expansion_regression() -> dict:
    systems = []
    total_marks = 0
    for d in range(4):
        for total in range(5):
            sources = tuple(factor_configurations(d, total))
            for offset in range(-d, d + 1):
                digest = hashlib.sha256()
                expanded_rows = []
                for factors in sources:
                    p = d + offset
                    for mark in range(len(dyck_components(factors[p]))):
                        expanded = expand_factors(factors, offset, mark)
                        source_word = raney_rebuild(factors)
                        target_word = raney_rebuild(expanded)
                        require(depth(target_word) == d + 1,
                                (factors, offset, mark, target_word))
                        require(len(source_word) == len(target_word),
                                (source_word, target_word))
                        inverse, inverse_mark = inverse_expanded_factors(expanded, offset)
                        require((inverse, inverse_mark) == (factors, mark),
                                (factors, offset, mark, inverse, inverse_mark))
                        row = [list(factors), mark, list(expanded),
                               statistics(source_word)["U"], statistics(target_word)["U"]]
                        expanded_rows.append(tuple(expanded))
                        update_digest(digest, row)
                target_count = 0
                if total >= 1:
                    targets = tuple(factor_configurations(d + 1, total - 1))
                    target_count = len(targets)
                    require(len(expanded_rows) == len(set(expanded_rows)),
                            (d, total, offset, "expansion not injective"))
                    require(set(expanded_rows) == set(targets),
                            (d, total, offset, "expansion not surjective"))
                else:
                    require(not expanded_rows, (d, total, offset))
                total_marks += len(expanded_rows)
                systems.append({
                    "depth": d, "source_dyck_semilength": total, "offset": offset,
                    "marked_source_records": len(expanded_rows),
                    "target_configurations": target_count,
                    "inverse_and_rebuild_checks": len(expanded_rows),
                    "record_digest": digest.hexdigest(),
                })
    return {
        "depth_range": [0, 3], "source_dyck_semilength_range": [0, 4],
        "systems": systems, "total_marked_records": total_marks,
        "finite_checks_are_not_the_arbitrary_order_proof": True,
    }


def depth_one_records() -> list[dict]:
    records = []
    for total in range(1, 4):
        for factors in factor_configurations(1, total):
            components = dyck_components(factors[1])
            for mark in range(len(components)):
                expanded = expand_factors(factors, 0, mark)
                source_word = raney_rebuild(factors)
                target_word = raney_rebuild(expanded)
                records.append({
                    "index": len(records), "source_dyck_semilength": total,
                    "source_factors": factors, "central_mark": mark,
                    "expanded_factors": expanded,
                    "source_word": source_word, "target_word": target_word,
                    "source_U": statistics(source_word)["U"],
                    "transport_exponent": statistics(source_word)["U"] + mark + 1,
                    "target_U": statistics(target_word)["U"],
                })
    require(len(records) == 26, len(records))
    return records


def depth_one_permutation_obstruction() -> dict:
    """Exhaust a precisely delimited finite class: all 120 slot permutations."""
    records = depth_one_records()
    failures = []
    comparisons = 0
    for permutation in itertools.permutations(range(5)):
        first_failure = None
        matches = 0
        for record in records:
            G = record["expanded_factors"]
            permuted_factors = tuple(G[index] for index in permutation)
            permuted_word = raney_rebuild(permuted_factors)
            permuted_U = statistics(permuted_word)["U"]
            comparisons += 1
            if permuted_U == record["transport_exponent"]:
                matches += 1
            elif first_failure is None:
                first_failure = {
                    "record_index": record["index"],
                    "source_word": record["source_word"],
                    "central_mark": record["central_mark"],
                    "expected_transport_exponent": record["transport_exponent"],
                    "permuted_factors": permuted_factors,
                    "permuted_word": permuted_word,
                    "permuted_U": permuted_U,
                }
        require(first_failure is not None, ("surviving permutation", permutation))
        failures.append({
            "permutation": permutation,
            "matching_records": matches,
            "first_failure": first_failure,
        })
    require(comparisons == 26 * 120, comparisons)
    return {
        "source_dyck_semilengths": [1, 2, 3],
        "marked_records": records,
        "marked_record_count": len(records),
        "permutations_tested": 120,
        "weight_comparisons": comparisons,
        "surviving_permutations": 0,
        "failures": failures,
        "scope": ("No fixed permutation of the five depth-two Raney slots transports "
                  "the depth-one central-mark exponent pointwise to U. This finite "
                  "classification does not exclude non-permutation or nonlocal bijections."),
    }


def counter_sum(*polynomials: collections.Counter) -> collections.Counter:
    answer = collections.Counter()
    for polynomial in polynomials:
        answer.update(polynomial)
    return collections.Counter({key: value for key, value in answer.items() if value})


def defect_census(maximum_m: int = 6) -> list[dict]:
    rows = []
    for m in range(1, maximum_m + 1):
        layers = [collections.Counter(statistics(word)["U"] for word in words(m)
                                      if depth(word) == d)
                  for d in range(m + 1)]
        for d in range(m + 1):
            Q = layers[d]
            Q_next = layers[d + 1] if d < m else collections.Counter()
            A1 = collections.Counter()
            B0 = collections.Counter()
            B1 = collections.Counter()
            A_pointwise_mismatches = 0
            B_pointwise_mismatches = 0
            for word in words(m):
                if depth(word) != d:
                    continue
                U = statistics(word)["U"]
                factors = raney_decomposition(word)
                central_components = len(dyck_components(factors[d]))
                for mark in range(central_components):
                    target = expand_word(word, 0, mark)
                    exponent = U + mark + 1
                    A1[exponent] += 1
                    A_pointwise_mismatches += int(exponent != statistics(target)["U"])
                if d >= 1:
                    B0[U + central_components] += 1
                    returned = factors[d - 1]
                    for mark in range(len(dyck_components(returned))):
                        target = expand_word(word, -1, mark)
                        exponent = U + central_components + mark + 1
                        B1[exponent] += 1
                        B_pointwise_mismatches += int(exponent != statistics(target)["U"])
            A_defect = signed_difference(A1, Q_next)
            A_candidate_residual = signed_difference(counter_sum(Q, A1),
                                                      counter_sum(Q, Q_next))
            require(A_candidate_residual == A_defect, (m, d, "A defect decomposition"))
            row = {
                "m": m, "d": d,
                "Q_d": sparse(Q), "Q_next": sparse(Q_next),
                "A_base_equals_Q_d": True,
                "A_lift_defect": sparse(A_defect),
                "A_candidate_residual": sparse(A_candidate_residual),
                "A_pointwise_mismatches": A_pointwise_mismatches,
                "A_marked_extra_records": sum(A1.values()),
            }
            if d >= 1:
                B_base_defect = signed_difference(B0, Q)
                B_lift_defect = signed_difference(B1, Q_next)
                B_candidate_residual = counter_sum(B_base_defect, B_lift_defect)
                B_full = counter_sum(B0, B1)
                A_full = counter_sum(Q, A1)
                direct_B_residual = signed_difference(B_full, counter_sum(Q, Q_next))
                require(B_candidate_residual == direct_B_residual,
                        (m, d, "B two-defect decomposition"))
                # These are finite regressions only, never arbitrary-order premises.
                require(not A_candidate_residual, (m, d, "finite A candidate regression"))
                require(not B_candidate_residual, (m, d, "finite B candidate regression"))
                require(not signed_difference(A_full, B_full), (m, d, "finite A=B regression"))
                row.update({
                    "B_base_defect": sparse(B_base_defect),
                    "B_lift_defect": sparse(B_lift_defect),
                    "B_two_defect_sum": sparse(B_candidate_residual),
                    "B_candidate_residual": sparse(direct_B_residual),
                    "B_pointwise_mismatches": B_pointwise_mismatches,
                    "B_marked_extra_records": sum(B1.values()),
                    "A_full_minus_B_full": sparse(signed_difference(A_full, B_full)),
                })
            else:
                require(not A_candidate_residual, (m, d, "finite depth-zero A regression"))
            rows.append(row)
    return rows


def explicit_defect_examples(census: list[dict]) -> dict:
    source_A = "100101"
    target_A = expand_word(source_A, 0, 0)
    require((source_A, target_A) == ("100101", "100011"), (source_A, target_A))
    UA = statistics(source_A)["U"]
    UtA = statistics(target_A)["U"]
    require((UA, UtA) == (5, 5), (UA, UtA))

    source_B = "1001"
    target_B = expand_word(source_B, -1, 0)
    require((source_B, target_B) == ("1001", "0011"), (source_B, target_B))
    factors_B = raney_decomposition(source_B)
    central_components_B = len(dyck_components(factors_B[1]))
    UB = statistics(source_B)["U"]
    UtB = statistics(target_B)["U"]
    require((UB, central_components_B, UtB) == (2, 0, 4),
            (UB, central_components_B, UtB))

    second = next(row for row in census if row["m"] == 2 and row["d"] == 1)
    require(second["B_base_defect"] == [[3, -1], [4, 1]], second)
    require(second["B_lift_defect"] == [[3, 1], [4, -1]], second)
    require(second["B_two_defect_sum"] == [], second)
    return {
        "central_expansion_pointwise_failure": {
            "source": source_A, "offset": 0, "mark": 0, "target": target_A,
            "source_U": UA, "required_transport_exponent": UA + 1,
            "target_U": UtA,
            "meaning": "The expansion is bijective but not pointwise weight preserving.",
        },
        "return_expansion_pointwise_failure": {
            "source": source_B, "offset": -1, "mark": 0, "target": target_B,
            "source_U": UB, "central_components": central_components_B,
            "return_transport_exponent": UB + central_components_B + 1,
            "target_U": UtB,
        },
        "smallest_B_two_defect_cancellation": second,
        "cancellation_warning": ("At m=2,d=1 the B base defect is x^4-x^3 and the "
                                 "B lift defect is x^3-x^4. Neither vanishes, but "
                                 "their sum does. Hence B cannot be reduced to the "
                                 "lift defect alone."),
    }


def build_analysis() -> dict:
    expansion = expansion_regression()
    permutation = depth_one_permutation_obstruction()
    census = defect_census()
    examples = explicit_defect_examples(census)
    raw = {
        "round": ROUND,
        "section": SECTION,
        "construction": {
            "input": "balanced words and Raney Dyck configurations generated from definitions",
            "operation": "replace P(1A0)S in slot o by P,A,S in slots o-1,o,o+1",
            "inverse": "join the outer blocks inward and wrap the middle Dyck block as 1A0",
            "mark_recovery": "the mark is the primitive-component count of P",
            "reads_saved_target_coefficients": False,
            "uses_solver": False,
            "uses_external_symbolic_software": False,
        },
        "expansion_regression": expansion,
        "depth_one_permutation_obstruction": permutation,
        "explicit_defect_examples": examples,
        "finite_defect_census": census,
        "verification_summary": {
            "expansion_systems": len(expansion["systems"]),
            "expansion_marked_records": expansion["total_marked_records"],
            "depth_one_marked_records": permutation["marked_record_count"],
            "depth_one_permutations": permutation["permutations_tested"],
            "depth_one_weight_comparisons": permutation["weight_comparisons"],
            "finite_defect_layers": len(census),
            "finite_computation_is_not_arbitrary_order_weighted_proof": True,
        },
        "scope_boundary": (
            "Arbitrary-order results are the unweighted slot-expansion bijections, "
            "the exact A one-defect and B two-defect decompositions, and the explicitly "
            "delimited finite permutation obstruction. Candidate 234.A is equivalent to "
            "vanishing of its lift defect; candidate 234.B requires the sum of its base "
            "and lift defects. Pointwise expansion failure is not an aggregate counterexample. "
            "The general weighted Q-interface, equality of the two marked polynomials, "
            "arbitrary-k kernel formula, four-branch recursion, general marginal, natural "
            "area partner, and original problem remain unresolved. No round 243 is started."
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
