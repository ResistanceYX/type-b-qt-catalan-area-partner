"""Round 246: the depth-one primitive-component triangle.

For a Dyck word D with c components, the depth-one words Psi(D,j) have
A-marked polynomial x^(U(D)+j)[j]_x and B-marked polynomial
x^(U(D)+2j-1)[c-j+1]_x.  Summing over j gives the same triangular polynomial
sum_(1<=i<=j<=c) x^(U(D)+i+j-1), via i=a+1 and b=j-a-1.  This proves the
complete depth-one A/B marked equality and A_(m+1,2)=x B_(m+1,1), but does not
identify their common value with Q_(m,1)+Q_(m,2).  No saved target or solver is
used by the construction.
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
DEFAULT_WITNESS = ROOT / "见证" / "运输" / "oblomkov-depth-one-component-triangle.json"
ROUND = 246
SECTION = 252
CENSUS_ORDERS = tuple(range(1, 10))
BRANCH_ORDERS = tuple(range(2, 10))
SHEAR_ORDERS = tuple(range(1, 31))


class VerificationError(ValueError):
    pass


def require(condition: bool, message) -> None:
    if not condition:
        raise VerificationError(message)


def canonical_bytes(payload) -> bytes:
    return (json.dumps(payload, ensure_ascii=False, sort_keys=True, indent=2) + "\n").encode()


def sparse(counter: collections.Counter) -> list[list[int]]:
    return [[key, counter[key]] for key in sorted(counter) if counter[key]]


def from_sparse(values) -> collections.Counter:
    return collections.Counter({int(key): int(value) for key, value in values})


def signed_difference(left: collections.Counter, right: collections.Counter) -> collections.Counter:
    answer = collections.Counter(left)
    answer.subtract(right)
    return collections.Counter({key: value for key, value in answer.items() if value})


def shifted(counter: collections.Counter, amount: int) -> collections.Counter:
    return collections.Counter({key + amount: value for key, value in counter.items()})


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
def dyck_words(n: int) -> tuple[str, ...]:
    """Generate by first return, then sort to fix the certificate order."""
    require(type(n) is int and n >= 0, n)
    if n == 0:
        return ("",)
    answer = []
    for left_size in range(n):
        for left in dyck_words(left_size):
            for right in dyck_words(n - 1 - left_size):
                answer.append("1" + left + "0" + right)
    return tuple(sorted(answer))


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


def raney_depth_one(word: str) -> tuple[str, str, str]:
    require(depth(word) == 1, word)
    h = heights(word)
    first = h.index(-1) - 1
    last = max(i for i, bit in enumerate(word)
               if bit == "1" and h[i] == -1 and h[i + 1] == 0)
    R, L, T = word[:first], word[first + 1:last], word[last + 1:]
    require(R + "0" + L + "1" + T == word, (word, R, L, T))
    require(depth(R) == depth(L) == depth(T) == 0, (word, R, L, T))
    return R, L, T


def primitive_cycle(word: str, j: int) -> str:
    """Psi(D,j), with the j-th primitive component selected."""
    factors = dyck_components(word)
    require(type(j) is int and 1 <= j <= len(factors), (word, j))
    inside = factors[j - 1][1:-1]
    return "".join(factors[j:]) + "0" + "".join(factors[:j - 1]) + "1" + inside


def primitive_cycle_inverse(word: str) -> tuple[str, int]:
    R, L, T = raney_depth_one(word)
    dyck = L + "1" + T + "0" + R
    j = components(L) + 1
    require(primitive_cycle(dyck, j) == word, (word, dyck, j))
    return dyck, j


def cycle_certificate(word: str, j: int) -> dict:
    """Direct A/B marked polynomials on one source word Psi(D,j)."""
    require(depth(word) == 0, word)
    c = components(word)
    source_U = statistics(word)["U"]
    z = primitive_cycle(word, j)
    require(primitive_cycle_inverse(z) == (word, j), (word, j, z))
    R, L, T = raney_depth_one(z)
    require(components(L) == j - 1 and components(R) == c - j,
            (word, j, z, R, L))
    image_U = statistics(z)["U"]
    require(image_U == source_U + j, (word, j, source_U, image_U))
    alpha = len(minimum_cuts(z))
    ret = return_decomposition(z)
    require(alpha == j and ret["M"] - 1 == j - 1 and
            ret["components"] == c - j, (word, j, z, alpha, ret))
    A = collections.Counter({image_U + a: 1 for a in range(j)})
    B = collections.Counter({image_U + j - 1 + b: 1
                             for b in range(c - j + 1)})
    shear_records = []
    for a in range(j):
        i = a + 1
        b = j - a - 1
        require(1 <= i <= c and 0 <= b <= c - i, (word, j, a, i, b))
        A_exponent = image_U + a
        B_exponent = source_U + 2 * i - 1 + b
        require(A_exponent == B_exponent == source_U + i + j - 1,
                (word, j, a, i, b, A_exponent, B_exponent))
        shear_records.append({"a": a, "i": i, "b": b, "exponent": A_exponent})
    return {
        "D": word, "c": c, "j": j, "z": z, "R": R, "L": L, "T": T,
        "D_U": source_U, "z_U": image_U, "alpha": alpha,
        "return_M": ret["M"], "return_components": ret["components"],
        "A_polynomial": sparse(A), "B_polynomial": sparse(B),
        "source_polynomials_equal": A == B,
        "shear_records": shear_records,
    }


def triangle_polynomial(word: str) -> collections.Counter:
    require(depth(word) == 0, word)
    c, U = components(word), statistics(word)["U"]
    answer = collections.Counter()
    for i in range(1, c + 1):
        for j in range(i, c + 1):
            answer[U + i + j - 1] += 1
    return answer


def shear_certificate(c: int) -> dict:
    """Check the finite q-identity for one c, including the inverse map."""
    require(type(c) is int and c >= 1, c)
    A_domain = {(j, a) for j in range(1, c + 1) for a in range(j)}
    B_domain = {(i, b) for i in range(1, c + 1) for b in range(c - i + 1)}
    images = set()
    for j, a in A_domain:
        i, b = a + 1, j - a - 1
        require((i, b) in B_domain, (c, j, a, i, b))
        require(j + a == 2 * i - 1 + b == i + j - 1, (c, j, a, i, b))
        restored_j, restored_a = i + b, i - 1
        require((restored_j, restored_a) == (j, a), (c, j, a, i, b))
        images.add((i, b))
    require(images == B_domain and len(images) == len(A_domain),
            (c, len(images), len(A_domain)))
    left = collections.Counter()
    right = collections.Counter()
    triangle = collections.Counter()
    for j in range(1, c + 1):
        for a in range(j):
            left[j + a] += 1
    for i in range(1, c + 1):
        for b in range(c - i + 1):
            right[2 * i - 1 + b] += 1
        for j in range(i, c + 1):
            triangle[i + j - 1] += 1
    require(left == right == triangle, (c, left, right, triangle))
    return {"c": c, "A_domain_size": len(A_domain), "B_domain_size": len(B_domain),
            "bijection_verified": True, "inverse_verified": True,
            "relative_polynomial": sparse(triangle)}


@lru_cache(maxsize=None)
def order_census(m: int) -> dict:
    require(m in CENSUS_ORDERS, m)
    layers = layer_distributions(m)
    direct_A, direct_B = collections.Counter(), collections.Counter()
    depth_one_words = set()
    for z in words(m):
        if depth(z) != 1:
            continue
        depth_one_words.add(z)
        U = statistics(z)["U"]
        alpha = len(minimum_cuts(z))
        ret = return_decomposition(z)
        for a in range(alpha):
            direct_A[U + a] += 1
        for b in range(ret["components"] + 1):
            direct_B[U + ret["M"] - 1 + b] += 1

    cycle_A, cycle_B, triangle = (collections.Counter() for _ in range(3))
    cycle_digest = hashlib.sha256()
    dyck_digest = hashlib.sha256()
    seen = set()
    cycle_records = mismatch_records = 0
    for D in dyck_words(m):
        require(D in words(m) and depth(D) == 0, D)
        per_A, per_B = collections.Counter(), collections.Counter()
        per_triangle = triangle_polynomial(D)
        for j in range(1, components(D) + 1):
            row = cycle_certificate(D, j)
            require(row["z"] not in seen, (D, j, row["z"]))
            seen.add(row["z"])
            update_digest(cycle_digest, row)
            A, B = from_sparse(row["A_polynomial"]), from_sparse(row["B_polynomial"])
            per_A.update(A)
            per_B.update(B)
            mismatch_records += int(A != B)
            cycle_records += 1
        require(per_A == per_B == per_triangle,
                (m, D, sparse(per_A), sparse(per_B), sparse(per_triangle)))
        update_digest(dyck_digest, {"D": D, "A": sparse(per_A), "B": sparse(per_B),
                                    "triangle": sparse(per_triangle)})
        cycle_A.update(per_A)
        cycle_B.update(per_B)
        triangle.update(per_triangle)
    require(seen == depth_one_words, (m, len(seen), len(depth_one_words)))
    require(cycle_A == cycle_B == triangle == direct_A == direct_B,
            (m, sparse(cycle_A), sparse(cycle_B), sparse(direct_A), sparse(direct_B)))
    target = collections.Counter(layers[1])
    depth_two = layers[2] if len(layers) > 2 else collections.Counter()
    target.update(depth_two)
    return {
        "order": m,
        "balanced_words": len(words(m)),
        "dyck_words": len(dyck_words(m)),
        "depth_one_source_words": len(depth_one_words),
        "cycle_records": cycle_records,
        "triangle_terms": sum(triangle.values()),
        "per_source_mismatch_records": mismatch_records,
        "per_dyck_defects": 0,
        "marked_polynomial": sparse(triangle),
        "Q_depth_1": sparse(layers[1]),
        "Q_depth_2": sparse(depth_two),
        "direct_A_defect": sparse(signed_difference(direct_A, triangle)),
        "direct_B_defect": sparse(signed_difference(direct_B, triangle)),
        "common_target_value_defect": sparse(signed_difference(triangle, target)),
        "cycle_certificate_sha256": cycle_digest.hexdigest(),
        "per_dyck_certificate_sha256": dyck_digest.hexdigest(),
        "direct_definitions_replayed": True,
    }


@lru_cache(maxsize=None)
def branch_census(n: int) -> dict:
    """Directly replay A_(n,2), B_(n,1), and their relation to P_(n-1)."""
    require(n in BRANCH_ORDERS, n)
    A2, B1 = collections.Counter(), collections.Counter()
    for z in words(n):
        multiplicity = len(minimum_cuts(z))
        if depth(z) == 2 and multiplicity == 1:
            A2[statistics(z)["U"]] += 1
        elif depth(z) == 1 and multiplicity >= 2:
            B1[statistics(z)["U"]] += 1
    P = from_sparse(order_census(n - 1)["marked_polynomial"])
    require(A2 == shifted(P, 3), (n, sparse(A2), sparse(shifted(P, 3))))
    require(B1 == shifted(P, 2), (n, sparse(B1), sparse(shifted(P, 2))))
    return {
        "order": n, "A_2": sparse(A2), "B_1": sparse(B1),
        "A2_minus_three_shifted_common": sparse(signed_difference(A2, shifted(P, 3))),
        "B1_minus_two_shifted_common": sparse(signed_difference(B1, shifted(P, 2))),
        "A2_minus_x_B1": sparse(signed_difference(A2, shifted(B1, 1))),
        "unique_minimum_depth_2_words": sum(A2.values()),
        "multiple_minimum_depth_1_words": sum(B1.values()),
    }


def empty_P_example() -> dict:
    """The empty-P C,Q slice is not independently closed, already at m=2."""
    A, B = collections.Counter(), collections.Counter()
    rows = []
    for C, Q in (("", "10"), ("10", "")):
        X = Y = ""
        source_A = Y + "0" + Q + C + "1" + X
        source_B = Y + Q + "0" + C + "1" + X
        A_exponent = statistics(source_A)["U"] + components(Q)
        B_exponent = statistics(source_B)["U"] + components(C)
        A[A_exponent] += 1
        B[B_exponent] += 1
        rows.append({"C": C, "Q": Q, "A": source_A, "B": source_B,
                     "A_exponent": A_exponent, "B_exponent": B_exponent})
    defect = signed_difference(A, B)
    require(defect == collections.Counter({2: -1, 3: 1}), defect)
    return {"order": 2, "rows": rows, "A": sparse(A), "B": sparse(B),
            "signed_defect": sparse(defect),
            "independent_CQ_slice_closed": False}


def build_analysis() -> dict:
    census = [order_census(m) for m in CENSUS_ORDERS]
    branches = [branch_census(n) for n in BRANCH_ORDERS]
    shears = [shear_certificate(c) for c in SHEAR_ORDERS]
    maximum_component_D = "1010"
    fixed_D_rows = [cycle_certificate(maximum_component_D, j) for j in (1, 2)]
    empty_P = empty_P_example()
    raw = {
        "round": ROUND,
        "section": SECTION,
        "construction": {
            "primitive_cycle": ("Psi(D,j)=suffix 0 prefix 1 inside; inverse on R0L1T is "
                                "D=L(1T0)R and j=c(L)+1"),
            "cycle_weight": "U(Psi(D,j))=U(D)+j",
            "A_reindex": "i=a+1 turns U(D)+j+a into U(D)+i+j-1",
            "B_reindex": "j=i+b turns U(D)+2i-1+b into U(D)+i+j-1",
            "cross_shear": "A triple (D,j,a) maps to B triple (D,i,b) by i=a+1,b=j-a-1",
            "branch_consequence": "A_(m+1,2)=x B_(m+1,1), using theorem 251.2 at d=1",
            "reads_saved_target_coefficients": False,
            "uses_solver": False,
            "uses_external_symbolic_software": False,
        },
        "exact_formula": {
            "fixed_source_A": "x^(U(D)+j)[j]_x",
            "fixed_source_B": "x^(U(D)+2j-1)[c(D)-j+1]_x",
            "component_triangle_identity": ("sum_(j=1)^c x^j[j]_x = sum_(i=1)^c x^(2i-1)[c-i+1]_x "
                                            "= sum_(1<=i<=j<=c) x^(i+j-1)"),
            "common_depth_one_marked_polynomial": ("P_m=sum_(D in Dyck_m) sum_(1<=i<=j<=c(D)) "
                                                   "x^(U(D)+i+j-1)"),
            "proved_marked_equality": "A_scr_(m,1)=B_scr_(m,1)=P_m for every m>=1",
            "proved_branch_equality": "A_(m+1,2)=x B_(m+1,1) for every m>=1",
            "common_target_value_proved": False,
            "general_depth_common_spine_sum_proved": False,
            "arbitrary_order_proof": True,
        },
        "finite_depth_one_census": census,
        "finite_cross_branch_census": branches,
        "component_shear_certificates": shears,
        "explicit_examples": {
            "empty_P_slice": empty_P,
            "fixed_D_1010_source_rows": fixed_D_rows,
            "fixed_D_1010_triangle": sparse(triangle_polynomial(maximum_component_D)),
            "m2_common_polynomial": order_census(2)["marked_polynomial"],
        },
        "verification_summary": {
            "orders": len(census),
            "balanced_words": sum(row["balanced_words"] for row in census),
            "dyck_words": sum(row["dyck_words"] for row in census),
            "depth_one_source_words": sum(row["depth_one_source_words"] for row in census),
            "cycle_records": sum(row["cycle_records"] for row in census),
            "triangle_terms": sum(row["triangle_terms"] for row in census),
            "per_source_mismatch_records": sum(row["per_source_mismatch_records"] for row in census),
            "per_dyck_defects": sum(row["per_dyck_defects"] for row in census),
            "cross_branch_rows": len(branches),
            "component_shear_rows": len(shears),
            "all_finite_marked_defects_vanish": all(not row["direct_A_defect"] and
                                                     not row["direct_B_defect"] for row in census),
            "all_finite_cross_branch_defects_vanish": all(not row["A2_minus_x_B1"] for row in branches),
            "all_finite_common_target_defects_vanish": all(not row["common_target_value_defect"]
                                                            for row in census),
            "finite_target_comparison_is_not_arbitrary_order_target_proof": True,
        },
        "scope_boundary": (
            "Arbitrary-order results are the fixed-Dyck-word depth-one component-triangle identity, "
            "the complete A/B marked equality at depth one, and A_(m+1,2)=x B_(m+1,1). Fixed-source "
            "A/B polynomials usually differ; aggregation over j for each fixed D is essential. The "
            "empty-P C,Q slice is not independently closed. This theorem does not prove that the "
            "common value equals Q_(m,1)+Q_(m,2), so it does not by itself close either depth-one "
            "candidate-234 target-value interface. The general-depth common-spine signed sum, "
            "candidates 234.A-B in general, arbitrary-k kernel formula, four-branch recursion, "
            "general marginal, natural area partner, and original problem remain unproved. Round 244 "
            "keeps its joint B interface and round 245 keeps its signature obstruction. No round 247 "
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
