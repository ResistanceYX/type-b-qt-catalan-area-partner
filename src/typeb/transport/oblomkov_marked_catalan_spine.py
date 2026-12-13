"""Round 245: Catalan spine bijection and the cross-branch marked interface.

For positive depth, the two complete marked families have a common explicit
parameterization. If D=C1XY0Q is Dyck and the mark is the displayed cut X|Y,
then the A and B parents are Y0QC1X and YQ0C1X. Their exact exponents are
U(A)+c(Q) and U(B)+c(C)+r-1, where r counts zero vertices of XY from the cut
onward. A one-zero Dyck-insertion coordinate kernel rewrites the U-difference.
These formulas give a signed interface, not a proof that its sum vanishes.
A maximum-component signature family excludes per-source whole-polynomial
transport at depth one for every order at least two. No saved target, solver,
or external symbolic package is used.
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
DEFAULT_WITNESS = ROOT / "见证" / "运输" / "oblomkov-marked-catalan-spine.json"
ROUND = 245
SECTION = 251
CENSUS_ORDERS = tuple(range(1, 9))
SIGNATURE_ORDERS = tuple(range(2, 21))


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
def rotate(word: str, cut: int) -> str:
    require(0 <= cut <= len(word), (word, cut))
    return word[cut:] + word[:cut]


@lru_cache(maxsize=None)
def zero_cuts(word: str) -> tuple[int, ...]:
    return tuple(index for index, value in enumerate(heights(word)) if value == 0)


@lru_cache(maxsize=None)
def minimum_cuts(word: str) -> tuple[int, ...]:
    h = heights(word)
    lowest = min(h)
    return tuple(index for index, value in enumerate(h) if value == lowest)


@lru_cache(maxsize=None)
def dyck_components(word: str) -> tuple[str, ...]:
    require(depth(word) == 0 and word.count("0") == word.count("1"), word)
    cuts = zero_cuts(word)
    return tuple(word[cuts[i]:cuts[i + 1]] for i in range(len(cuts) - 1))


def components(word: str) -> int:
    return len(dyck_components(word))


@lru_cache(maxsize=None)
def raney_decomposition(word: str) -> tuple[str, ...]:
    require(len(word) % 2 == 0 and set(word) <= {"0", "1"} and
            word.count("0") == word.count("1"), word)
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


@lru_cache(maxsize=None)
def layer_distributions(n: int) -> tuple[collections.Counter, ...]:
    layers = tuple(collections.Counter() for _ in range(n + 1))
    for word in words(n):
        layers[depth(word)][statistics(word)["U"]] += 1
    return layers


@lru_cache(maxsize=None)
def return_decomposition(word: str) -> dict:
    d = depth(word)
    require(d >= 1, word)
    h = heights(word)
    tau = h.index(-d)
    s = h.index(1 - d)
    factor = word[s:tau - 1]
    require(depth(factor) == 0, (word, factor))
    cuts = tuple(s + position for position in zero_cuts(factor))
    require(cuts == tuple(i for i in range(tau) if h[i] == 1 - d), (word, cuts))
    b = b_values(word)
    M = sum(value == 1 - d for value in b)
    for j, cut in enumerate(cuts):
        before = word[:cut].count("1")
        K = sum(value == 2 - d for value in b[:before])
        require(K == j, (word, cut, K, j))
    return {"tau": tau, "s": s, "D": factor, "cuts": cuts,
            "components": len(cuts) - 1, "M": M}


@lru_cache(maxsize=None)
def first_valley_parent(word: str) -> str:
    d = depth(word)
    require(d >= 1, word)
    tau = heights(word).index(-d)
    require(word[tau - 1:tau + 1] == "01", (word, tau))
    return word[:tau - 1] + word[tau + 1:]


def spine_key(C: str, X: str, Y: str, Q: str) -> tuple[str, str, str, str]:
    P = X + Y
    k = len(X)
    require(depth(C) == depth(P) == depth(Q) == 0, (C, P, Q))
    require(all(word.count("0") == word.count("1") for word in (C, P, Q)), (C, P, Q))
    require(0 <= k <= len(P), (P, k))
    return C, X, Y, Q


def spine_formulas(C: str, X: str, Y: str, Q: str) -> dict:
    C, X, Y, Q = spine_key(C, X, Y, Q)
    P = X + Y
    k = len(X)
    d = heights(P)[k] + 1
    require(d >= 1, (C, X, Y, Q, d))
    A = Y + "0" + Q + C + "1" + X
    B = Y + Q + "0" + C + "1" + X
    r = sum(value == 0 for value in heights(P)[k:])
    ret = return_decomposition(B)
    require(A in words(len(A) // 2) and B in words(len(B) // 2), (A, B))
    require(depth(A) == depth(B) == d, (C, X, Y, Q, A, B, d))
    require(len(A) == len(C) + len(P) + len(Q) + 2, (A, C, P, Q))
    require(ret["cuts"][r - 1] == len(Y), (B, ret, r, len(Y)))
    factors = raney_decomposition(B)
    require(components(factors[d]) == components(C), (B, factors, C))
    return {
        "C": C, "X": X, "Y": Y, "Q": Q, "P": P, "cut": k, "depth": d,
        "A": A, "A_mark": components(Q), "B": B, "B_cut": len(Y),
        "B_mark": r - 1, "r": r,
        "A_exponent": statistics(A)["U"] + components(Q),
        "B_exponent": statistics(B)["U"] + components(C) + r - 1,
    }


def a_mark_to_spine(word: str, mark: int) -> dict:
    d = depth(word)
    require(d >= 1, word)
    cuts = minimum_cuts(word)
    require(0 <= mark < len(cuts), (word, mark))
    n = len(word) // 2
    D = rotate(word, cuts[mark])
    u = 2 * n - cuts[mark]
    require(depth(D) == 0 and heights(D)[u] == d, (word, mark, D, u))
    zeros = zero_cuts(D)
    start, end = next((a, b) for a, b in zip(zeros, zeros[1:]) if a < u < b)
    C, J, Q = D[:start], D[start:end], D[end:]
    require(J[0] == "1" and J[-1] == "0" and not zero_cuts(J)[1:-1], (D, u, J))
    P = J[1:-1]
    k = u - len(C) - 1
    X, Y = P[:k], P[k:]
    row = spine_formulas(C, X, Y, Q)
    require(row["A"] == word and row["A_mark"] == mark, (word, mark, row))
    require(row["A_exponent"] == statistics(word)["U"] + mark, (word, mark, row))
    require(row["cut"] == k and row["depth"] == d, (word, mark, row))
    row.update({"A_dyck": D, "A_marked_vertex": u,
                "B_dyck": C + "1" + P + Q + "0"})
    require(rotate(row["B_dyck"], u) == row["B"], row)
    return row


def b_mark_to_spine(word: str, cut: int) -> dict:
    require(depth(word) >= 1, word)
    ret = return_decomposition(word)
    require(cut in ret["cuts"], (word, cut))
    mark = ret["cuts"].index(cut)
    n = len(word) // 2
    tau = ret["tau"]
    D = rotate(word, tau)
    u = 2 * n - tau
    require(depth(D) == 0 and heights(D)[u] == depth(word), (word, cut, D, u))
    zeros = zero_cuts(D)
    start = zeros[-2]
    C = D[:start]
    E = D[start + 1:-1]
    v = u + cut
    ell = v - start - 1
    require(0 <= ell <= len(E), (word, cut, D, u, v, E))
    P, Q = E[:ell], E[ell:]
    k = u - start - 1
    require(0 <= k <= len(P), (word, cut, P, k))
    X, Y = P[:k], P[k:]
    row = spine_formulas(C, X, Y, Q)
    require(row["B"] == word and row["B_cut"] == cut and row["B_mark"] == mark,
            (word, cut, row))
    require(row["B_exponent"] == statistics(word)["U"] + ret["M"] - 1 + mark,
            (word, cut, ret, row))
    row.update({"A_dyck": C + "1" + P + "0" + Q, "A_marked_vertex": u,
                "B_dyck": D})
    require(rotate(row["A_dyck"], u) == row["A"], row)
    return row


def suffix_coordinate_ones(P: str, cut: int) -> int:
    require(0 <= cut <= len(P), (P, cut))
    ones = zeros = answer = 0
    for position, bit in enumerate(P):
        if bit == "0":
            zeros += 1
        else:
            value = ones + 1 - zeros
            answer += int(position >= cut and value == 1)
            ones += 1
    return answer


def coordinate_certificate(C: str, X: str, Y: str, Q: str) -> dict:
    row = spine_formulas(C, X, Y, Q)
    P, k = X + Y, len(X)
    W = Y + "0" + C + "1" + X
    h = heights(W)[len(Y)]
    old = b_values(W)
    before = b_values(Y)
    after = old[len(before):]
    q_coordinates = b_values(Q)

    def chi(shift: int, q: int) -> int:
        x = shift + q
        penalty = 1 - 2 * x if x <= 0 else 0
        left = sum(value - x in (0, 1) for value in before)
        right = sum(x - value in (0, 1) for value in after)
        return penalty + left + right

    def closed_kernel(q: int) -> int:
        x = h + q
        return (2 * int(x <= 0) + int(x == 1)
                + before.count(x - 1) - before.count(x + 1)
                + after.count(x - 2) - after.count(x))

    low = sum(chi(h - 1, q) for q in q_coordinates)
    high = sum(chi(h, q) for q in q_coordinates)
    kernel = [chi(h - 1, q) - chi(h, q) for q in q_coordinates]
    require(kernel == [closed_kernel(q) for q in q_coordinates],
            (C, X, Y, Q, kernel))
    common = statistics(W)["U"] + statistics(Q)["dinv1"]
    A_U = common + low
    B_U = common + high
    require(A_U == statistics(row["A"])["U"], (row, A_U, low, W, h))
    require(B_U == statistics(row["B"])["U"], (row, B_U, high, W, h))
    N1_Q = q_coordinates.count(1)
    N1_C = b_values(C).count(1)
    N1_suffix = suffix_coordinate_ones(P, k)
    require(N1_Q == components(Q), (Q, N1_Q))
    require(N1_C == components(C), (C, N1_C))
    require(N1_suffix == row["r"] - 1, (P, k, N1_suffix, row["r"]))
    A_exponent = common + low + N1_Q
    B_exponent = common + high + N1_C + N1_suffix
    require(A_exponent == row["A_exponent"], (row, A_exponent))
    require(B_exponent == row["B_exponent"], (row, B_exponent))
    return {
        "W": W, "insertion_height": h,
        "old_before": list(before), "old_after": list(after),
        "Q_coordinates": list(q_coordinates),
        "low_coordinate_sum": low, "high_coordinate_sum": high,
        "closed_kernel_sum": sum(kernel), "delta_U_A_minus_B": sum(kernel),
        "N1_Q": N1_Q, "N1_C": N1_C, "N1_suffix_P": N1_suffix,
        "A_exponent": A_exponent, "B_exponent": B_exponent,
        "residual_B_minus_A": B_exponent - A_exponent,
    }


def spine_census() -> list[dict]:
    rows = []
    for m in CENSUS_ORDERS:
        layers = layer_distributions(m)
        for d in range(1, m + 1):
            A_poly = collections.Counter()
            B_poly = collections.Counter()
            residuals = collections.Counter()
            nonzero = 0
            digest = hashlib.sha256()
            record_count = 0
            seen_B = set()
            for A in words(m):
                if depth(A) != d:
                    continue
                for mark in range(len(minimum_cuts(A))):
                    row = a_mark_to_spine(A, mark)
                    C, X, Y, Q = (row[key] for key in ("C", "X", "Y", "Q"))
                    coordinate = coordinate_certificate(C, X, Y, Q)
                    restored = b_mark_to_spine(row["B"], row["B_cut"])
                    require(all(restored[key] == row[key] for key in
                                ("C", "X", "Y", "Q", "A", "A_mark", "B", "B_cut")),
                            (row, restored))
                    forward = a_mark_to_spine(restored["A"], restored["A_mark"])
                    require(all(forward[key] == row[key] for key in
                                ("C", "X", "Y", "Q", "B", "B_cut", "B_mark")),
                            (row, forward))
                    require((row["B"], row["B_cut"]) not in seen_B, (row, "duplicate B mark"))
                    seen_B.add((row["B"], row["B_cut"]))
                    ea, eb = row["A_exponent"], row["B_exponent"]
                    A_poly[ea] += 1
                    B_poly[eb] += 1
                    residuals[eb - ea] += 1
                    nonzero += int(ea != eb)
                    record_count += 1
                    update_digest(digest, [
                        C, X, Y, Q, A, mark, row["B"], row["B_cut"], row["B_mark"],
                        ea, eb, coordinate["insertion_height"],
                        coordinate["closed_kernel_sum"], coordinate["N1_Q"],
                        coordinate["N1_C"], coordinate["N1_suffix_P"],
                    ])
            expected_B = {(B, cut) for B in words(m) if depth(B) == d
                          for cut in return_decomposition(B)["cuts"]}
            require(seen_B == expected_B, (m, d, "B marked coverage"))
            target = collections.Counter(layers[d])
            if d < m:
                target.update(layers[d + 1])
            defect = signed_difference(A_poly, B_poly)
            require(A_poly == target and B_poly == target, (m, d, "finite candidates"))
            rows.append({
                "m": m, "d": d, "marked_records": record_count,
                "A_polynomial": sparse(A_poly), "B_polynomial": sparse(B_poly),
                "target_Q_d_plus_Q_d1": sparse(target),
                "paired_signed_defect": sparse(defect),
                "residual_histogram_B_minus_A": sparse(residuals),
                "nonzero_pointwise_residuals": nonzero,
                "spine_digest": digest.hexdigest(),
            })
    return rows


def branch_census() -> list[dict]:
    rows = []
    for n in CENSUS_ORDERS:
        for r in range(1, n + 1):
            unique = collections.Counter()
            multiple = collections.Counter()
            for word in words(n):
                if depth(word) != r:
                    continue
                parent = first_valley_parent(word)
                minimum_multiplicity = len(minimum_cuts(word))
                if minimum_multiplicity == 1:
                    require(depth(parent) == r - 1, (word, parent, r))
                    unique[statistics(word)["U"]] += 1
                else:
                    require(minimum_multiplicity >= 2 and depth(parent) == r,
                            (word, parent, r, minimum_multiplicity))
                    multiple[statistics(word)["U"]] += 1
            row = {
                "n": n, "r": r,
                "unique_minimum_A_polynomial": sparse(unique),
                "multiple_minimum_B_polynomial": sparse(multiple),
            }
            if r >= 2:
                previous = collections.Counter()
                for word in words(n):
                    if depth(word) == r - 1 and len(minimum_cuts(word)) >= 2:
                        previous[statistics(word)["U"] + 1] += 1
                require(unique == previous, (n, r, "finite cross-branch regression"))
                row["shifted_previous_B_polynomial"] = sparse(previous)
                row["cross_branch_defect"] = sparse(signed_difference(unique, previous))
            rows.append(row)
    return rows


def signature_certificate(m: int) -> dict:
    require(type(m) is int and m >= 2, m)
    A = "01" * m
    B = "10" * (m - 1) + "01"
    FA = raney_decomposition(A)
    FB = raney_decomposition(B)
    require(FA == ("", "10" * (m - 1), ""), (m, FA))
    require(FB == ("10" * (m - 1), "", ""), (m, FB))
    UA = statistics(A)["U"]
    UB = statistics(B)["U"]
    require(UA == m * (m + 1) // 2, (m, UA))
    require(UB == m * (m - 1) // 2 + 1, (m, UB))
    sig_A = (components(FA[1]), UA)
    sig_B = (components(FB[0]), UB + components(FB[1]))
    require(sig_A == (m - 1, UA) and sig_B == (m - 1, UB), (m, sig_A, sig_B))
    require(sig_A[1] - sig_B[1] == m - 1, (m, sig_A, sig_B))
    return {
        "m": m, "d": 1, "A_word": A, "B_word": B,
        "A_signature": list(sig_A), "B_signature": list(sig_B),
        "second_coordinate_gap": sig_A[1] - sig_B[1],
        "B_maximum_return_component_word_is_forced": True,
    }


def finite_signature_census() -> list[dict]:
    rows = []
    for m in range(2, 8):
        A_signatures = collections.Counter()
        B_signatures = collections.Counter()
        forced_B = set()
        for word in words(m):
            if depth(word) != 1:
                continue
            factors = raney_decomposition(word)
            U = statistics(word)["U"]
            cR, cC = components(factors[0]), components(factors[1])
            A_signatures[(cC, U)] += 1
            B_signatures[(cR, U + cC)] += 1
            if cR == m - 1:
                forced_B.add(word)
        example = signature_certificate(m)
        require(forced_B == {example["B_word"]}, (m, forced_B))
        require(A_signatures[tuple(example["A_signature"])] == 1, (m, example))
        require(B_signatures[tuple(example["A_signature"])] == 0, (m, example))
        keys = set(A_signatures) | set(B_signatures)
        l1 = sum(abs(A_signatures[key] - B_signatures[key]) for key in keys)
        require(l1 > 0, (m, "finite signature mismatch"))
        rows.append({
            "m": m, "d": 1,
            "A_signature_types": len(A_signatures),
            "B_signature_types": len(B_signatures),
            "signature_type_union": len(keys),
            "signature_L1_difference": l1,
            "maximum_component_A_signature_absent_from_B": True,
        })
    return rows


def explicit_examples(census: list[dict], branches: list[dict]) -> dict:
    first = a_mark_to_spine("1001", 0)
    second = a_mark_to_spine("0101", 1)
    identity = a_mark_to_spine("0110", 0)
    require((first["A_exponent"], first["B_exponent"]) == (2, 3), first)
    require((second["A_exponent"], second["B_exponent"]) == (4, 2), second)
    require((identity["A_exponent"], identity["B_exponent"]) == (1, 1), identity)

    def brief(row: dict) -> dict:
        coordinate = coordinate_certificate(*(row[key] for key in ("C", "X", "Y", "Q")))
        return {
            key: row[key] for key in
            ("C", "X", "Y", "Q", "P", "cut", "depth", "A", "A_mark", "B",
             "B_cut", "B_mark", "r", "A_dyck", "B_dyck", "A_exponent", "B_exponent")
        } | {
            "W": coordinate["W"], "insertion_height": coordinate["insertion_height"],
            "closed_kernel_sum": coordinate["closed_kernel_sum"],
            "N1_Q": coordinate["N1_Q"], "N1_C": coordinate["N1_C"],
            "N1_suffix_P": coordinate["N1_suffix_P"],
            "residual_B_minus_A": coordinate["residual_B_minus_A"],
        }

    smallest = next(row for row in census if (row["m"], row["d"]) == (2, 1))
    branch = next(row for row in branches if (row["n"], row["r"]) == (2, 2))
    require(branch["unique_minimum_A_polynomial"] == [[4, 1]], branch)
    require(branch["shifted_previous_B_polynomial"] == [[4, 1]], branch)
    return {
        "same_source_A_and_B_but_different_exponents": brief(first),
        "cross_source_A_and_B": brief(second),
        "pointwise_identity_example": brief(identity),
        "smallest_spine_layer": smallest,
        "smallest_cross_branch_account": branch,
        "smallest_signature_obstruction": signature_certificate(2),
        "warning": ("The bijection pairs individual marks across source words; it does not "
                    "preserve exponents pointwise. Its signed sum is still unproved."),
    }


def build_analysis() -> dict:
    census = spine_census()
    branches = branch_census()
    signatures = [signature_certificate(m) for m in SIGNATURE_ORDERS]
    finite_signatures = finite_signature_census()
    examples = explicit_examples(census, branches)
    cross_rows = [row for row in branches if row["n"] >= 2 and row["r"] >= 2]
    raw = {
        "round": ROUND,
        "section": SECTION,
        "construction": {
            "common_spine": ("D=C1XY0Q with marked cut X|Y; A=Y0QC1X and "
                             "B=YQ0C1X; both have depth h_|X|(XY)+1"),
            "A_exponent": "U(A)+c(Q)",
            "B_exponent": "U(B)+c(C)+r-1, r=#zero vertices of XY from the marked cut onward",
            "inverse": ("rotate B at its first minimum, write the last primitive interior as "
                        "PQ using the return cut, then output C1P0Q with the same marked vertex"),
            "cross_branch_equivalence": ("for n=m+1,r=d+1>=2, complete A/B marked equality is "
                                         "equivalent to A_{n,r}=x B_{n,r-1}"),
            "branch_sets": ("A_{n,r}: depth r and unique minimum; B_{n,r}: depth r and at "
                            "least two minima"),
            "coordinate_transport": ("move one Dyck factor Q across one displayed zero; old "
                                     "coordinates are unchanged and new coordinates shift by one"),
            "reads_saved_target_coefficients": False,
            "uses_solver": False,
            "uses_external_symbolic_software": False,
        },
        "exact_formula": {
            "chi": ("chi_s(q)=A^-(s+q)+#{o in O-:o-s-q in {0,1}}+"
                    "#{o in O+:s+q-o in {0,1}}"),
            "U_A": "U(W)+dinv(Q)+sum_q chi_(h-1)(q)",
            "U_B": "U(W)+dinv(Q)+sum_q chi_h(q)",
            "closed_kernel": ("chi_(h-1)(q)-chi_h(q)=2[x<=0]+[x=1]+N_(x-1)(O-)-N_(x+1)(O-)"
                              "+N_(x-2)(O+)-N_x(O+), x=h+q"),
            "component_counts": "c(Q)=N1(Q), c(C)=N1(C), r-1=N1 of P at or after the cut",
            "signed_spine_interface": ("sum_(C,X,Y,Q) (x^(U(Y0QC1X)+c(Q))-"
                                       "x^(U(YQ0C1X)+c(C)+r-1))=0 is equivalent to A=B"),
            "signature_obstruction": ("A((01)^m)=(m-1,m(m+1)/2); forced maximum-return B word "
                                      "(10)^(m-1)01 has signature (m-1,m(m-1)/2+1)"),
            "arbitrary_order_theorem": True,
            "signed_spine_interface_proved_to_vanish": False,
        },
        "finite_spine_census": census,
        "finite_branch_census": branches,
        "arbitrary_order_signature_obstructions": signatures,
        "finite_signature_census": finite_signatures,
        "explicit_examples": examples,
        "verification_summary": {
            "spine_layers": len(census),
            "spine_records": sum(row["marked_records"] for row in census),
            "coordinate_kernel_records": sum(row["marked_records"] for row in census),
            "B_inverse_roundtrip_records": sum(row["marked_records"] for row in census),
            "nonzero_pointwise_residual_records":
                sum(row["nonzero_pointwise_residuals"] for row in census),
            "cross_branch_layers": len(cross_rows),
            "signature_obstruction_orders": len(signatures),
            "finite_signature_layers": len(finite_signatures),
            "all_finite_spine_defects_vanish":
                all(not row["paired_signed_defect"] for row in census),
            "all_finite_cross_branch_defects_vanish":
                all(not row["cross_branch_defect"] for row in cross_rows),
            "finite_computation_is_not_arbitrary_order_weighted_proof": True,
        },
        "scope_boundary": (
            "Arbitrary-order results are the unique/multiple-minimum branch characterization, "
            "the cross-branch equivalence, the explicit Catalan-spine bijection, both exact "
            "exponent laws, the one-zero coordinate kernel, and the depth-one maximum-component "
            "obstruction for every order at least two. The common-spine signed sum is not proved "
            "to vanish. The signature obstruction excludes only per-source whole-polynomial "
            "transport; it does not refute aggregate equality of the complete A/B marked "
            "polynomials or candidates 234.A-B. Pure rotations cannot change cyclic minimum "
            "multiplicity. No candidate 234.A-B, arbitrary-k kernel formula, four-branch "
            "recursion, general marginal, natural area partner, or original problem is proved. "
            "Round 244 keeps its separate joint B interface. No round 246 is started."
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
