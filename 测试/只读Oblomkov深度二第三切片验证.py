"""Independent round-249 second-next-slice verifier; no project imports."""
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
DEFAULT_WITNESS = ROOT / "见证" / "运输" / "oblomkov-depth-two-second-next-slice.json"
ROUND = 249
SECTION = 255
FORMULA_ORDERS = tuple(range(4, 13))
ALGEBRA_ORDERS = tuple(range(2, 25))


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


def source_orbits(m: int) -> list[tuple[str, object, int, str]]:
    """The five orbits with c(D)>=m-2, tagged by their area defect."""
    require(type(m) is int and m >= 4, m)
    n = m - 2
    answer = [("star", 0, 0, "10" * m)]
    answer += [
        ("single_1100", t, t, "10" * (t - 1) + "1100" + "10" * (m - 1 - t))
        for t in range(1, m)
    ]
    answer += [
        ("primitive_110100", s, 2 * s, "10" * (s - 1) + "110100" + "10" * (n - s))
        for s in range(1, n + 1)
    ]
    answer += [
        ("primitive_111000", s, n + 1 + s,
         "10" * (s - 1) + "111000" + "10" * (n - s))
        for s in range(1, n + 1)
    ]
    for p in range(1, n + 1):
        for q in range(p + 1, n + 1):
            word = ("10" * (p - 1) + "1100" + "10" * (q - p - 1) +
                    "1100" + "10" * (n - q))
            answer.append(("double_1100", (p, q), p + q, word))
    require(len(answer) == (m - 1) * (m + 2) // 2, (m, len(answer)))
    return answer


def orbit_residual(family: str, position, n: int, a: int) -> int:
    """Exact round-247 residual on the five explicit source orbits."""
    require(type(n) is int and n >= 2 and type(a) is int and 1 <= a < n, (n, a))
    if family == "star":
        return 2 * a
    if family == "single_1100":
        return a - int(position <= a)
    if family in ("primitive_110100", "primitive_111000"):
        return -2 * int(position <= a)
    require(family == "double_1100", family)
    p, q = position
    if q == n:
        return 0
    return -int(p <= a) -int(q <= a)


def gaussian_two(N: int) -> collections.Counter:
    """Coefficients of {N choose 2}_q via partitions in a 2 by N-2 box."""
    require(type(N) is int and N >= 2, N)
    answer = collections.Counter()
    for top in range(N - 1):
        for bottom in range(top + 1):
            add_term(answer, top + bottom)
    return answer


def closed_defect_polynomial(n: int) -> collections.Counter:
    """G_n={n+2 choose 2}_q+q^(n+1)[n+1]_q as a coefficient map."""
    require(type(n) is int and n >= 2, n)
    answer = collections.Counter(gaussian_two(n + 2))
    for i in range(n + 1):
        add_term(answer, n + 1 + i)
    return clean_counter(answer)


def raw_source_defect_polynomial(n: int) -> collections.Counter:
    answer = collections.Counter()
    for _, _, ell, _ in source_orbits(n + 2):
        add_term(answer, ell)
    return answer


def actual_cut_polynomial(n: int, a: int) -> collections.Counter:
    """H_(n,a)=sum q^(ell+residual), before identifying it with G_n."""
    require(type(n) is int and n >= 2 and type(a) is int and 1 <= a < n, (n, a))
    answer = collections.Counter()
    for family, position, ell, _ in source_orbits(n + 2):
        add_term(answer, ell + orbit_residual(family, position, n, a))
    return answer


def closed_slice(m: int, a: int) -> collections.Counter:
    require(type(m) is int and m >= 4 and type(a) is int and 1 <= a <= m - 3, (m, a))
    n = m - 2
    base = m * (m - 1) // 2 + n
    answer = collections.Counter()
    for ell, coefficient in closed_defect_polynomial(n).items():
        add_term(answer, base + a - ell, coefficient)
    return clean_counter(answer)


def second_next_certificate(m: int, a: int) -> dict:
    """Replay every explicit record and all three polynomial constructions."""
    require(type(m) is int and m >= 4 and type(a) is int and 1 <= a <= m - 3, (m, a))
    n = m - 2
    C = m * (m - 1) // 2
    base = C + n
    orbits = source_orbits(m)
    classified = {D for D in dyck_words(m) if components(D) >= n}
    require(classified == {D for _, _, _, D in orbits}, (m, "source classification"))
    G = closed_defect_polynomial(n)
    require(raw_source_defect_polynomial(n) == G, (n, "raw source defect"))
    cut = collections.Counter()
    source = collections.Counter()
    actual = collections.Counter()
    records = []
    for family, position, ell, D in orbits:
        direct_target = statistics(D)["U"] + n + a
        row = nested_certificate(D, n, a)
        residual = orbit_residual(family, position, n, a)
        h = ell + residual
        expected = (C - ell, base + a - ell, base + a - h, residual)
        got = (row["D_U"], row["target_exponent"], row["image_U"], row["residual"])
        require(direct_target == expected[1], (m, a, D, direct_target, expected[1]))
        require(got == expected, (m, a, family, position, got, expected, row))
        add_term(source, direct_target)
        add_term(actual, row["image_U"])
        add_term(cut, h)
        records.append({
            "family": family,
            "position": list(position) if family == "double_1100" else position,
            **{key: row[key] for key in
               ("D", "j", "a", "y", "D_U", "target_exponent", "image_U",
                "D_L", "D_R", "H", "residual")},
            "source_defect": ell, "cut_defect": h,
        })
    closed = closed_slice(m, a)
    require(cut == G, (m, a, "actual cut polynomial"))
    require(source == actual == closed,
            (m, a, sparse(source), sparse(actual), sparse(closed)))
    return {
        "m": m, "j": n, "a": a, "base": base,
        "records": records,
        "defect_polynomial": sparse(G),
        "source_polynomial": sparse(source),
        "actual_polynomial": sparse(actual),
        "closed_polynomial": sparse(closed),
        "signed_defect": [],
    }


def formula_replay() -> list[dict]:
    return [second_next_certificate(m, a)
            for m in FORMULA_ORDERS for a in range(1, m - 2)]


def a_shift_replay(replay: list[dict]) -> list[dict]:
    groups = {(row["m"], row["a"]): row for row in replay}
    answer = []
    for m in FORMULA_ORDERS:
        for a in range(1, m - 3):
            left = groups[m, a]
            right = groups[m, a + 1]
            for kind in ("source", "actual", "closed"):
                first = collections.Counter(dict(left[kind + "_polynomial"]))
                second = collections.Counter(dict(right[kind + "_polynomial"]))
                require(shifted(first, 1) == second, (m, a, kind, "a-shift"))
            answer.append({"m": m, "a": a, "next_a": a + 1,
                           "source_shift": True, "actual_shift": True,
                           "closed_shift": True})
    return answer


def algebra_replay() -> list[dict]:
    """Replay the cut telescope independently of the nested-cycle certificates."""
    answer = []
    for n in ALGEBRA_ORDERS:
        G = closed_defect_polynomial(n)
        require(raw_source_defect_polynomial(n) == G, (n, "source defect algebra"))
        for a in range(1, n):
            require(actual_cut_polynomial(n, a) == G, (n, a, "cut algebra"))
        if n >= 3:
            previous = closed_defect_polynomial(n - 1)
            increment = collections.Counter({2 * n: 1})
            for i in range(n + 1):
                add_term(increment, n + 1 + i)
            require(G == clean_counter(previous + increment), (n, "base recurrence"))
        answer.append({
            "n": n, "cut_cells": n - 1,
            "defect_polynomial": sparse(G),
            "raw_source_defect_matches": True,
            "all_cut_polynomials_match": True,
            "base_recurrence_checked": n >= 3,
        })
    return answer


def build_analysis() -> dict:
    replay = formula_replay()
    shifts = a_shift_replay(replay)
    algebra = algebra_replay()
    summary = {
        "formula_replay_orders": [min(FORMULA_ORDERS), max(FORMULA_ORDERS)],
        "slice_groups": len(replay),
        "explicit_records": sum(len(row["records"]) for row in replay),
        "all_source_orbit_classifications_pass": True,
        "all_closed_formula_replays_pass": True,
        "source_a_shift_cells": len(shifts),
        "actual_a_shift_cells": len(shifts),
        "algebra_orders": [min(ALGEBRA_ORDERS), max(ALGEBRA_ORDERS)],
        "algebraic_cut_cells": sum(row["cut_cells"] for row in algebra),
        "algebraic_base_recurrence_steps": sum(row["base_recurrence_checked"] for row in algebra),
        "all_raw_defect_and_cut_polynomials_match": True,
        "general_fixed_numeric_mark_vanishing_proved": False,
        "general_fixed_middle_word_vanishing_proved": False,
        "general_component_defect_vanishing_proved": False,
        "global_vanishing_proved": False,
        "common_target_value_proved": False,
    }
    return {
        "round": ROUND,
        "section": SECTION,
        "parameters": {
            "formula_replay_orders": list(FORMULA_ORDERS),
            "algebra_replay_orders": list(ALGEBRA_ORDERS),
        },
        "exact_formula": {
            "domain": "m>=4, n=m-2, 1<=a<=m-3, q=x^(-1)",
            "source_orbits": "star; one 1100; one 110100; one 111000; two 1100 components",
            "source_defect": "ell=binomial(m,2)-U(D)",
            "closed_defect_polynomial": "G_n(q)={n+2 choose 2}_q+q^(n+1)[n+1]_q",
            "actual_cut_polynomial": "H_(n,a)(q)=sum q^(ell+residual)=G_n(q)",
            "closed_slice": "T_(m,m-2,a)=V_(m,m-2,a)=x^(binomial(m,2)+m-2+a) G_(m-2)(x^(-1))",
            "actual_a_shift": "V_(m,m-2,a+1)=x V_(m,m-2,a) for 1<=a<=m-4",
            "residual_boundary": "for a double 1100 orbit, q=n gives residual 0; otherwise subtract the two covered-position indicators",
            "mechanism": "aggregate cut telescope followed by the a=1 Gaussian-binomial base recurrence",
            "general_component_defect_vanishing_proved": False,
            "common_target_value_proved": False,
        },
        "formula_replay": replay,
        "a_shift_replay": shifts,
        "algebra_replay": algebra,
        "verification_summary": summary,
        "scope_boundary": (
            "Round 249 adds arbitrary-order closure only for j=m-2, together with its "
            "aggregate actual a-shift. It relies on the round-247 residual and does not "
            "assert pointwise residual vanishing. It does not prove general fixed-(j,a), "
            "fixed-(j,a,S), component defect delta>=3, global vanishing, "
            "P_m=Q_(m,1)+Q_(m,2), candidates 234.A-B, the arbitrary-k kernel, the "
            "four-branch recurrence, general marginals, a natural area partner, or the "
            "original problem. Round 248 and earlier witnesses are unchanged. No package, "
            "upload, full-repository test run, or round 250 is claimed."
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
