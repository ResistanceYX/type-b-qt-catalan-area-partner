"""Independent round-248 marked-slice verifier; no project imports."""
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
DEFAULT_WITNESS = ROOT / "见证" / "运输" / "oblomkov-depth-two-marked-slices.json"
ROUND = 248
SECTION = 254
CENSUS_ORDERS = tuple(range(1, 10))
FORMULA_ORDERS = tuple(range(2, 13))
OBSTRUCTION_ORDERS = tuple(range(4, 13))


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
def dyck_words(n: int) -> tuple[str, ...]:
    """Independent generation: filter and sort all balanced words."""
    require(type(n) is int and n >= 0, n)
    return tuple(sorted(word for word in words(n) if depth(word) == 0))


@lru_cache(maxsize=None)
def zero_cuts(word: str) -> tuple[int, ...]:
    return tuple(index for index, value in enumerate(heights(word)) if value == 0)


@lru_cache(maxsize=None)
def dyck_components(word: str) -> tuple[str, ...]:
    require(depth(word) == 0 and word.count("0") == word.count("1"), word)
    cuts = zero_cuts(word)
    return tuple(word[cuts[i]:cuts[i + 1]] for i in range(len(cuts) - 1))


def components(word: str) -> int:
    return len(dyck_components(word))


@lru_cache(maxsize=None)
def layer_distributions(n: int) -> tuple[collections.Counter, ...]:
    layers = tuple(collections.Counter() for _ in range(n + 1))
    for word in words(n):
        layers[depth(word)][statistics(word)["U"]] += 1
    return layers


def raney_depth_one(word: str) -> tuple[str, str, str]:
    require(depth(word) == 1, word)
    h = heights(word)
    first = h.index(-1) - 1
    last = max(i for i, bit in enumerate(word)
               if bit == "1" and h[i] == -1 and h[i + 1] == 0)
    R, L, B = word[:first], word[first + 1:last], word[last + 1:]
    require(R + "0" + L + "1" + B == word, (word, R, L, B))
    require(depth(R) == depth(L) == depth(B) == 0, (word, R, L, B))
    return R, L, B


def primitive_cycle(word: str, j: int) -> str:
    factors = dyck_components(word)
    require(type(j) is int and 1 <= j <= len(factors), (word, j))
    inside = factors[j - 1][1:-1]
    return "".join(factors[j:]) + "0" + "".join(factors[:j - 1]) + "1" + inside


def primitive_cycle_inverse(word: str) -> tuple[str, int]:
    R, L, B = raney_depth_one(word)
    dyck = L + "1" + B + "0" + R
    j = components(L) + 1
    require(primitive_cycle(dyck, j) == word, (word, dyck, j))
    return dyck, j


def raney_rebuild_depth_two(factors) -> str:
    factors = tuple(factors)
    require(len(factors) == 5, factors)
    require(all(depth(factor) == 0 for factor in factors), factors)
    R, S, P, A, B = factors
    return R + "0" + S + "0" + P + "1" + A + "1" + B


def raney_depth_two(word: str) -> tuple[str, str, str, str, str]:
    """Canonical first-descent/last-ascent factors R,S,P,A,B."""
    require(depth(word) == 2, word)
    h = heights(word)
    cuts = [h.index(-k) - 1 for k in (1, 2)]
    for k in (2, 1):
        cuts.append(max(
            i for i, bit in enumerate(word)
            if bit == "1" and h[i] == -k and h[i + 1] == -k + 1
        ))
    cuts.sort()
    factors = []
    previous = 0
    for cut in cuts:
        factors.append(word[previous:cut])
        previous = cut + 1
    factors.append(word[previous:])
    require(len(factors) == 5, (word, cuts, factors))
    require(raney_rebuild_depth_two(factors) == word, (word, factors))
    return tuple(factors)


def central_parts(word: str, a: int) -> tuple[str, str, str]:
    """Write a Dyck word as P(1 A 0)S with c(P)=a-1."""
    factors = dyck_components(word)
    require(type(a) is int and 1 <= a <= len(factors), (word, a))
    return (
        "".join(factors[:a - 1]),
        factors[a - 1][1:-1],
        "".join(factors[a:]),
    )


def nested_cycle(word: str, j: int, a: int) -> str:
    """Psi^(2)(D,j,a)=R 0 Psi(L,a) 1 B, with Psi(D,j)=R0L1B."""
    c = components(word)
    require(type(j) is int and type(a) is int and 1 <= a < j <= c,
            (word, j, a, c))
    z = primitive_cycle(word, j)
    R, L, B = raney_depth_one(z)
    image = R + "0" + primitive_cycle(L, a) + "1" + B
    require(depth(image) == 2, (word, j, a, image))
    return image


def nested_cycle_inverse(word: str) -> tuple[str, int, int]:
    """Recover (D,j,a) directly from the five depth-two Raney factors."""
    R, S, P, A, B = raney_depth_two(word)
    L = P + "1" + A + "0" + S
    z = R + "0" + L + "1" + B
    dyck, j = primitive_cycle_inverse(z)
    a = components(P) + 1
    require(1 <= a < j <= components(dyck), (word, dyck, j, a))
    require(nested_cycle(dyck, j, a) == word, (word, dyck, j, a))
    return dyck, j, a


def coordinate_residual(word: str, j: int, a: int) -> dict:
    """Specialize the general Gamma residual to a depth-one source."""
    z = primitive_cycle(word, j)
    R, L, B = raney_depth_one(z)
    P, A, S = central_parts(L, a)
    r = b_values(R)
    p = b_values(P)
    interior = b_values(A)
    rho = (0,) + b_values(B)

    def N(sequence, value):
        return sequence.count(value)

    D_L = (
        sum(N(r, t - 2) - N(r, t) for t in p)
        + sum(N(r, t - 1) - N(r, t + 1) for t in interior)
        + N(r, -1) - N(r, 1)
    )
    D_R = (
        sum(N(rho, t - 3) - N(rho, t - 1) for t in p)
        + sum(N(rho, t - 2) - N(rho, t) for t in interior)
        + N(rho, -2) - N(rho, 0)
    )
    H = 2 * N(p, 1) + N(p, 2) + N(interior, 1) + 2
    residual = a - D_L - D_R - H
    return {
        "R": R, "S": S, "P": P, "A": A, "B": B,
        "D_L": D_L, "D_R": D_R, "H": H,
        "residual": residual,
    }


def nested_certificate(word: str, j: int, a: int) -> dict:
    source_U = statistics(word)["U"]
    z = primitive_cycle(word, j)
    image = nested_cycle(word, j, a)
    require(nested_cycle_inverse(image) == (word, j, a), (word, j, a, image))
    row = coordinate_residual(word, j, a)
    image_U = statistics(image)["U"]
    target = source_U + j + a
    require(target - image_U == row["residual"],
            (word, j, a, target, image_U, row))
    return {
        "D": word, "j": j, "a": a, "z": z, "y": image,
        "R": row["R"], "S": row["S"], "P": row["P"],
        "A": row["A"], "B": row["B"],
        "D_U": source_U, "target_exponent": target, "image_U": image_U,
        "D_L": row["D_L"], "D_R": row["D_R"], "H": row["H"],
        "residual": row["residual"],
    }


def add_term(counter: collections.Counter, exponent: int, value: int = 1) -> None:
    counter[exponent] += value


def clean_counter(counter: collections.Counter) -> collections.Counter:
    return collections.Counter({key: value for key, value in counter.items() if value})


def shifted(counter: collections.Counter, amount: int) -> collections.Counter:
    return collections.Counter({key + amount: value for key, value in counter.items()})


def source_slice(m: int, j: int, a: int) -> collections.Counter:
    """T_(m,j,a), constructed only from Dyck words and component counts."""
    require(type(m) is int and m >= 1, m)
    require(type(j) is int and type(a) is int and 1 <= a < j <= m, (m, j, a))
    answer = collections.Counter()
    for D in dyck_words(m):
        if components(D) >= j:
            # Every admissible Dyck word has exactly one (D,j,a) record.
            add_term(answer, statistics(D)["U"] + j + a)
    return clean_counter(answer)


def actual_slice(m: int, j: int, a: int) -> collections.Counter:
    """V_(m,j,a), summed over actual nested-cycle images."""
    require(type(m) is int and m >= 1, m)
    require(type(j) is int and type(a) is int and 1 <= a < j <= m, (m, j, a))
    answer = collections.Counter()
    for D in dyck_words(m):
        if components(D) >= j:
            row = nested_certificate(D, j, a)
            add_term(answer, row["image_U"])
    return clean_counter(answer)


def slice_comparison(m: int, j: int, a: int) -> dict:
    source = source_slice(m, j, a)
    actual = actual_slice(m, j, a)
    return {
        "m": m, "j": j, "a": a,
        "records": sum(source.values()),
        "source_polynomial": sparse(source),
        "actual_polynomial": sparse(actual),
        "signed_defect": sparse(clean_counter(signed_difference(source, actual))),
    }


def extreme_certificate(m: int, a: int) -> dict:
    """The unique j=m record and its closed one-monomial polynomial."""
    require(type(m) is int and m >= 2 and type(a) is int and 1 <= a < m, (m, a))
    D = "10" * m
    row = nested_certificate(D, m, a)
    expected_y = "0" + "10" * (m - a - 1) + "0" + "10" * (a - 1) + "11"
    closed = m * (m - 1) // 2 + m + a
    require(row["y"] == expected_y, (m, a, row))
    require(row["D_U"] == m * (m - 1) // 2, row)
    require(row["target_exponent"] == closed == row["image_U"], row)
    require((row["D_L"], row["D_R"], row["H"], row["residual"]) ==
            (0, -a, 2 * a, 0), row)
    require(b_values(row["y"]) ==
            (0,) * (m - a - 1) + (-1,) * a + (0,), (m, a, b_values(row["y"])))
    return {
        "m": m, "j": m, "a": a,
        "records": [{key: row[key] for key in
                     ("D", "j", "a", "y", "D_U", "target_exponent", "image_U",
                      "D_L", "D_R", "H", "residual")}],
        "closed_polynomial": [[closed, 1]],
        "source_polynomial": [[closed, 1]],
        "actual_polynomial": [[closed, 1]],
    }


def next_extreme_certificate(m: int, a: int) -> dict:
    """The m explicit j=m-1 records and their interval polynomial."""
    require(type(m) is int and m >= 3 and type(a) is int and 1 <= a <= m - 2,
            (m, a))
    j = m - 1
    K = m * (m - 1) // 2 + m - 1
    sources = [("10" * m, 0)]
    sources += [("10" * (t - 1) + "1100" + "10" * (m - 1 - t), t)
                for t in range(1, m)]
    classified = {D for D in dyck_words(m) if components(D) >= j}
    require(classified == {D for D, _ in sources}, (m, "source classification"))
    rows = []
    source = collections.Counter()
    actual = collections.Counter()
    for D, t in sources:
        row = nested_certificate(D, j, a)
        if t == 0:
            expected = (m * (m - 1) // 2, K + a, K,
                        -a, -a, 2 * a, a)
        else:
            expected = (
                m * (m - 1) // 2 - t,
                K + a - t,
                K + a - t + (1 if t <= a else 0),
                0,
                -a,
                2 * a + (1 if t <= a else 0),
                -1 if t <= a else 0,
            )
        got = (row["D_U"], row["target_exponent"], row["image_U"],
               row["D_L"], row["D_R"], row["H"], row["residual"])
        require(got == expected, (m, a, t, got, expected, row))
        add_term(source, row["target_exponent"])
        add_term(actual, row["image_U"])
        rows.append({"t": t, **{key: row[key] for key in
                               ("D", "j", "a", "y", "D_U", "target_exponent",
                                "image_U", "D_L", "D_R", "H", "residual")}})
    closed = collections.Counter({m * (m - 1) // 2 + a + i: 1 for i in range(m)})
    require(source == actual == closed, (m, a, sparse(source), sparse(actual), sparse(closed)))
    return {
        "m": m, "j": j, "a": a, "K": K,
        "records": rows,
        "closed_polynomial": sparse(closed),
        "source_polynomial": sparse(source),
        "actual_polynomial": sparse(actual),
        "signed_defect": [],
    }


def formula_replay() -> list[dict]:
    answer = []
    for m in FORMULA_ORDERS:
        for a in range(1, m):
            answer.append({"family": "j_equals_m", **extreme_certificate(m, a)})
        if m >= 3:
            for a in range(1, m - 1):
                answer.append({"family": "j_equals_m_minus_1",
                               **next_extreme_certificate(m, a)})
    return answer


def obstruction_certificate(m: int) -> dict:
    """Same D and j: actual U is not increased by one when a becomes a+1."""
    require(type(m) is int and m >= 4, m)
    D = "10" * m
    first = nested_certificate(D, 3, 1)
    second = nested_certificate(D, 3, 2)
    C = m * (m - 1) // 2
    expected_first = C - m + 7
    expected_second = C - 2 * m + 11
    require(first["y"] == "10" * (m - 3) + "010011", first)
    require(second["y"] == "10" * (m - 3) + "001011", second)
    require(first["image_U"] == expected_first, first)
    require(second["image_U"] == expected_second, second)
    require(second["image_U"] - first["image_U"] == 4 - m, (m, first, second))
    return {
        "m": m, "D": D, "j": 3,
        "a": 1, "next_a": 2,
        "first_image": first["y"], "second_image": second["y"],
        "first_U": first["image_U"], "second_U": second["image_U"],
        "delta_U": second["image_U"] - first["image_U"],
        "required_for_pointwise_shift": 1,
        "first_residual": first["residual"],
        "second_residual": second["residual"],
    }


def order_census(m: int) -> dict:
    groups = []
    source_shift_cells = actual_shift_cells = 0
    for j in range(2, m + 1):
        rows = [slice_comparison(m, j, a) for a in range(1, j)]
        groups.extend(rows)
        for a in range(1, j - 1):
            left = collections.Counter(dict(rows[a - 1]["source_polynomial"]))
            right = collections.Counter(dict(rows[a]["source_polynomial"]))
            require(shifted(left, 1) == right, (m, j, a, "source a-shift"))
            source_shift_cells += 1
            left_actual = collections.Counter(dict(rows[a - 1]["actual_polynomial"]))
            right_actual = collections.Counter(dict(rows[a]["actual_polynomial"]))
            require(shifted(left_actual, 1) == right_actual,
                    (m, j, a, "finite actual a-shift"))
            actual_shift_cells += 1
    return {
        "m": m,
        "fixed_numeric_mark_groups": len(groups),
        "nested_records": sum(row["records"] for row in groups),
        "source_a_shift_cells": source_shift_cells,
        "finite_actual_a_shift_cells": actual_shift_cells,
        "nonzero_defect_groups": sum(bool(row["signed_defect"]) for row in groups),
        "groups": groups,
    }


def build_analysis() -> dict:
    replay = formula_replay()
    census = [order_census(m) for m in CENSUS_ORDERS]
    obstructions = [obstruction_certificate(m) for m in OBSTRUCTION_ORDERS]
    extreme_groups = [row for row in replay if row["family"] == "j_equals_m"]
    next_groups = [row for row in replay if row["family"] == "j_equals_m_minus_1"]
    summary = {
        "formula_replay_orders": [min(FORMULA_ORDERS), max(FORMULA_ORDERS)],
        "extreme_groups": len(extreme_groups),
        "next_extreme_groups": len(next_groups),
        "extreme_records": sum(len(row["records"]) for row in extreme_groups),
        "next_extreme_records": sum(len(row["records"]) for row in next_groups),
        "all_closed_formula_replays_pass": True,
        "finite_orders": [min(CENSUS_ORDERS), max(CENSUS_ORDERS)],
        "finite_fixed_numeric_mark_groups": sum(row["fixed_numeric_mark_groups"] for row in census),
        "finite_nested_records": sum(row["nested_records"] for row in census),
        "finite_nonzero_defect_groups": sum(row["nonzero_defect_groups"] for row in census),
        "source_a_shift_cells": sum(row["source_a_shift_cells"] for row in census),
        "finite_actual_a_shift_cells": sum(row["finite_actual_a_shift_cells"] for row in census),
        "same_source_pointwise_obstructions": len(obstructions),
        "general_fixed_numeric_mark_vanishing_proved": False,
        "general_fixed_middle_word_vanishing_proved": False,
        "global_vanishing_proved": False,
        "common_target_value_proved": False,
    }
    return {
        "round": ROUND,
        "section": SECTION,
        "parameters": {
            "census_orders": list(CENSUS_ORDERS),
            "formula_replay_orders": list(FORMULA_ORDERS),
            "obstruction_orders": list(OBSTRUCTION_ORDERS),
        },
        "exact_formula": {
            "domain": "m>=1 and 1<=a<j<=m; source D is Dyck with c(D)>=j",
            "source_slice": "T_(m,j,a)=x^(j+a) sum_(D in D_m,c(D)>=j) x^U(D)",
            "source_a_shift": "T_(m,j,a+1)=x T_(m,j,a) for 1<=a<j-1",
            "actual_slice": "V_(m,j,a)=sum_(D in D_m,c(D)>=j) x^U(Psi^(2)(D,j,a))",
            "extreme": "for m>=2, T_(m,m,a)=V_(m,m,a)=x^(binomial(m,2)+m+a)",
            "extreme_image": "y_(m,a)=0(10)^(m-a-1)0(10)^(a-1)11",
            "next_extreme": "for m>=3, T_(m,m-1,a)=V_(m,m-1,a)=x^(binomial(m,2)+a)[m]_x",
            "next_extreme_sources": "D_*=(10)^m and D_t=(10)^(t-1)1100(10)^(m-1-t), 1<=t<m",
            "next_extreme_U": "U(D_*)=binomial(m,2); U(D_t)=binomial(m,2)-t",
            "next_extreme_residual": "r(D_*)=a; r(D_t)=-1 if t<=a and 0 if t>a",
            "pointwise_obstruction": "for D=(10)^m,j=3,m>=4, U(Psi2(D,3,2))-U(Psi2(D,3,1))=4-m",
            "general_fixed_numeric_mark_vanishing_proved": False,
            "common_target_value_proved": False,
        },
        "formula_replay": replay,
        "finite_census": census,
        "pointwise_obstructions": obstructions,
        "verification_summary": summary,
        "scope_boundary": (
            "Arbitrary-order closure is proved only for j=m and j=m-1, together with the "
            "general source-tail simplification and its source a-shift. Finite equality on "
            "orders 1..9 and the finite a-independence pattern at j=m-2 are not arbitrary-order "
            "proofs. The same-source adjacent-mark obstruction does not negate aggregate "
            "cancellation. This does not prove general fixed-(j,a) or fixed-(j,a,S) vanishing, "
            "global vanishing, P_m=Q_(m,1)+Q_(m,2), candidates 234.A-B, the arbitrary-k kernel, "
            "the four-branch recurrence, general marginals, a natural area partner, or the "
            "original problem. Round 247 and earlier witnesses are unchanged. No package, "
            "upload, full-repository test run, or round 249 is claimed."
        ),
    }


def write_new(result: dict, path=DEFAULT_WITNESS) -> None:
    path = Path(path)
    require(not path.exists(), f"refuse to overwrite existing witness: {path}")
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
