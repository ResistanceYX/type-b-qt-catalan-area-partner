"""Independent round-262 verifier using only the Python standard library.

Filter and sort every balanced binary word; independently rebuild depth,
Raney factors, coordinates, U, nested cycles and their inverses, Gaussian
polynomials, complete depth-two marks, and the fixed-chain obstruction.
No project module is imported and no saved target is read by the construction.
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


class VerificationError(ValueError):
    pass


def require(condition: bool, message) -> None:
    if not condition:
        raise VerificationError(message)


def canonical_bytes(payload) -> bytes:
    return (json.dumps(payload, ensure_ascii=False, sort_keys=True, indent=2) + "\n").encode()


def sparse(values: collections.Counter) -> list[list[int]]:
    return [[key, values[key]] for key in sorted(values) if values[key]]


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
def dyck_words(n: int) -> tuple[str, ...]:
    return tuple(sorted(word for word in words(n) if depth(word) == 0))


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
def layer_distributions(n: int) -> tuple[collections.Counter, ...]:
    layers = tuple(collections.Counter() for _ in range(n + 1))
    for word in words(n):
        layers[depth(word)][statistics(word)["U"]] += 1
    return layers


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


@lru_cache(maxsize=None)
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


@lru_cache(maxsize=None)
def gaussian_polynomial(n: int, k: int) -> tuple:
    require(type(n) is int and type(k) is int and n >= 0, (n, k))
    if k < 0 or k > n:
        return ()
    if k == 0 or k == n:
        return ((0, 1),)
    values = collections.Counter()
    for exponent, coefficient in gaussian_polynomial(n - 1, k - 1):
        values[exponent] += coefficient
    for exponent, coefficient in gaussian_polynomial(n - 1, k):
        values[exponent + k] += coefficient
    return tuple(sorted((exponent, coefficient) for exponent, coefficient in values.items()
                        if coefficient))


ROOT = Path(__file__).resolve().parents[1]
DEFAULT_WITNESS = ROOT / "见证" / "运输" / "oblomkov-depth-two-full-mark-simplex-shear.json"
ROUND = 262
SECTION = 268
CENSUS_ORDERS = tuple(range(1, 10))
SHEAR_COMPONENTS = tuple(range(1, 31))


def counter(rows=()) -> collections.Counter:
    answer = collections.Counter()
    for exponent, coefficient in rows:
        answer[exponent] += coefficient
    return collections.Counter({key: value for key, value in answer.items() if value})


def shifted(values: collections.Counter, amount: int) -> collections.Counter:
    require(type(amount) is int, amount)
    return counter((exponent + amount, coefficient)
                   for exponent, coefficient in values.items())


def combined(*terms: collections.Counter) -> collections.Counter:
    answer = collections.Counter()
    for term in terms:
        answer.update(term)
    return counter(answer.items())


def difference(left: collections.Counter, right: collections.Counter) -> collections.Counter:
    answer = counter(left.items())
    answer.subtract(right)
    return counter(answer.items())


def gaussian(n: int, k: int) -> collections.Counter:
    return counter(gaussian_polynomial(n, k))


def strict_chains(c: int, d: int):
    """Yield c >= k_1 > ... > k_d >= 1 in deterministic order."""
    require(type(c) is int and type(d) is int and c >= 0 and d >= 0, (c, d))
    if d == 0:
        yield ()
        return
    for ascending in itertools.combinations(range(1, c + 1), d):
        yield tuple(reversed(ascending))


def central_cycle(word: str, a: int) -> str:
    """Cycle the a-th primitive component of the central Raney factor."""
    factors = list(raney_decomposition(word))
    d = depth(word)
    central = factors[d]
    primitives = dyck_components(central)
    require(type(a) is int and 1 <= a <= len(primitives), (word, a))
    P = "".join(primitives[:a - 1])
    A = primitives[a - 1][1:-1]
    S = "".join(primitives[a:])
    image = raney_rebuild(tuple(factors[:d] + [S, P, A] + factors[d + 1:]))
    require(depth(image) == d + 1, (word, a, image))
    return image


def nested_cycle(word: str, chain: tuple[int, ...]) -> str:
    require(depth(word) == 0, word)
    image = word
    previous = components(word) + 1
    for a in chain:
        require(1 <= a < previous, (word, chain, a, previous))
        image = central_cycle(image, a)
        previous = a
    return image


def nested_inverse(image: str) -> tuple[str, tuple[int, ...]]:
    """Delete the last displayed 0/1 Raney pair and read its component mark."""
    word = image
    reversed_chain = []
    while depth(word) > 0:
        d = depth(word)
        factors = list(raney_decomposition(word))
        S, P, A = factors[d - 1], factors[d], factors[d + 1]
        reversed_chain.append(components(P) + 1)
        central = P + "1" + A + "0" + S
        prefix = tuple(factors[:d - 1] + [central] + factors[d + 2:])
        word = raney_rebuild(prefix)
    chain = tuple(reversed(reversed_chain))
    require(nested_cycle(word, chain) == image, (image, word, chain))
    return word, chain


def chain_certificate(word: str, chain: tuple[int, ...]) -> dict:
    c = components(word)
    require(len(chain) <= c and tuple(sorted(chain, reverse=True)) == chain and
            len(set(chain)) == len(chain) and (not chain or chain[-1] >= 1),
            (word, chain))
    prefixes = [word]
    for a in chain:
        prefixes.append(central_cycle(prefixes[-1], a))
    image = prefixes[-1]
    require(depth(image) == len(chain), (word, chain, image))
    require(nested_inverse(image) == (word, chain), (word, chain, image))
    source = statistics(word)["U"] + sum(chain)
    actual = statistics(image)["U"]
    return {
        "D": word, "chain": list(chain), "image": image,
        "prefixes": prefixes, "source_x": source, "actual_x": actual,
        "residual": source - actual,
    }


def direct_source_chain_polynomial(m: int, d: int) -> collections.Counter:
    answer = collections.Counter()
    for D in dyck_words(m):
        U = statistics(D)["U"]
        for chain in strict_chains(components(D), d):
            answer[U + sum(chain)] += 1
    return counter(answer.items())


def source_chain_polynomial(m: int, d: int) -> collections.Counter:
    """T_(m,d)=sum_D x^U(D) x^(d(d+1)/2) [c(D) choose d]_x."""
    require(type(m) is int and type(d) is int and m >= 0 and d >= 0, (m, d))
    answer = collections.Counter()
    shift = d * (d + 1) // 2
    for D in dyck_words(m):
        U = statistics(D)["U"]
        for exponent, coefficient in gaussian(components(D), d).items():
            answer[U + shift + exponent] += coefficient
    return counter(answer.items())


def common_depth_two_simplex(m: int) -> collections.Counter:
    """sum_D x^(U(D)+3) [c(D)+1 choose 3]_x."""
    answer = collections.Counter()
    for D in dyck_words(m):
        U = statistics(D)["U"]
        for exponent, coefficient in gaussian(components(D) + 1, 3).items():
            answer[U + 3 + exponent] += coefficient
    return counter(answer.items())


def nested_coverage(m: int) -> dict:
    images = set()
    per_depth = collections.Counter()
    records = 0
    digest = hashlib.sha256()
    for D in dyck_words(m):
        for d in range(components(D) + 1):
            for chain in strict_chains(components(D), d):
                row = chain_certificate(D, chain)
                require(row["image"] not in images, (m, D, chain, row["image"]))
                images.add(row["image"])
                per_depth[d] += 1
                records += 1
                update_digest(digest, {"m": m, "D": D, "chain": list(chain),
                                       "image": row["image"]})
    require(images == set(words(m)), (m, "strict-chain balanced-word coverage", len(images)))
    return {
        "m": m, "strict_chain_records": records,
        "unique_images": len(images), "balanced_words": len(words(m)),
        "per_depth_records": [[key, value] for key, value in sorted(per_depth.items())],
        "coverage_and_inverse_verified": True,
        "chain_images_sha256": digest.hexdigest(),
    }


def depth_two_mark_replay(m: int) -> dict:
    A, B = collections.Counter(), collections.Counter()
    direct_A, direct_B = collections.Counter(), collections.Counter()
    outer = collections.defaultdict(lambda: [collections.Counter(), collections.Counter()])
    numeric = collections.defaultdict(lambda: [collections.Counter(), collections.Counter()])
    images = set()
    for D in dyck_words(m):
        UD = statistics(D)["U"]
        for k1 in range(2, components(D) + 1):
            for k2 in range(1, k1):
                z = nested_cycle(D, (k1, k2))
                require(z not in images and depth(z) == 2, (m, D, k1, k2, z))
                images.add(z)
                U = statistics(z)["U"]
                alpha = len(minimum_cuts(z))
                ret = return_decomposition(z)
                require(alpha == k2 and ret["M"] - 1 == k2 - 1 and
                        ret["components"] == k1 - k2 - 1,
                        (m, D, k1, k2, z, alpha, ret))
                for t in range(alpha):
                    exponent = U + t
                    A[exponent] += 1
                    outer[k1][0][exponent] += 1
                for b in range(ret["components"] + 1):
                    exponent = U + ret["M"] - 1 + b
                    B[exponent] += 1
                    outer[k1][1][exponent] += 1
                numeric[(k1, k2)][0][UD + k1 + k2] += 1
                numeric[(k1, k2)][1][U] += 1
    for z in words(m):
        if depth(z) != 2:
            continue
        U = statistics(z)["U"]
        ret = return_decomposition(z)
        for t in range(len(minimum_cuts(z))):
            direct_A[U + t] += 1
        for b in range(ret["components"] + 1):
            direct_B[U + ret["M"] - 1 + b] += 1
    require(images == {z for z in words(m) if depth(z) == 2}, (m, "depth-two images"))
    require(A == direct_A and B == direct_B, (m, "direct marked definitions"))
    for (k1, k2), (source, actual) in numeric.items():
        require(source == actual, (m, k1, k2, "round-261 numerical-pair transport"))
    for k1, (left, right) in outer.items():
        require(left == right, (m, k1, "outer-mark simplex shear"))
    return {
        "A": counter(A.items()), "B": counter(B.items()),
        "nested_records": len(images),
        "fixed_numeric_pair_cells": len(numeric),
        "fixed_numeric_pair_nonzero_defects": 0,
        "fixed_outer_mark_cells": len(outer),
        "fixed_outer_mark_nonzero_defects": 0,
    }


def order_replay(m: int) -> dict:
    coverage = nested_coverage(m)
    marked = depth_two_mark_replay(m)
    layers = layer_distributions(m)
    Q = [layers[d] if d < len(layers) else collections.Counter() for d in range(4)]
    T = [source_chain_polynomial(m, d) for d in range(4)]
    for d in range(4):
        require(T[d] == direct_source_chain_polynomial(m, d), (m, d, "Gaussian chain sum"))
    require(T[0] == Q[0] and T[1] == Q[1] and T[2] == Q[2], (m, "proved T0/T1/T2 cases"))
    common = common_depth_two_simplex(m)
    require(marked["A"] == marked["B"] == common, (m, "depth-two complete marks"))
    require(common == combined(T[2], T[3]), (m, "T2+T3 simplex decomposition"))
    # These last two comparisons are finite regression only, not proof scope.
    require(T[3] == Q[3], (m, "finite depth-three transport regression"))
    target = combined(Q[2], Q[3])
    require(common == target, (m, "finite depth-two candidate regression"))
    return {
        **coverage,
        "Q_m0": sparse(Q[0]), "Q_m1": sparse(Q[1]),
        "Q_m2": sparse(Q[2]), "Q_m3": sparse(Q[3]),
        "T_m0": sparse(T[0]), "T_m1": sparse(T[1]),
        "T_m2": sparse(T[2]), "T_m3": sparse(T[3]),
        "depth_two_nested_records": marked["nested_records"],
        "depth_two_A_terms": sum(marked["A"].values()),
        "depth_two_B_terms": sum(marked["B"].values()),
        "fixed_numeric_pair_cells": marked["fixed_numeric_pair_cells"],
        "fixed_numeric_pair_nonzero_defects": 0,
        "fixed_outer_mark_cells": marked["fixed_outer_mark_cells"],
        "fixed_outer_mark_nonzero_defects": 0,
        "common_simplex_x": sparse(common),
        "A_minus_common": sparse(difference(marked["A"], common)),
        "B_minus_common": sparse(difference(marked["B"], common)),
        "common_minus_T2_T3": sparse(difference(common, combined(T[2], T[3]))),
        "T2_minus_Q2": sparse(difference(T[2], Q[2])),
        "T3_minus_Q3_finite": sparse(difference(T[3], Q[3])),
        "A_depth_two_minus_Q2_Q3_finite": sparse(difference(marked["A"], target)),
        "B_depth_two_minus_Q2_Q3_finite": sparse(difference(marked["B"], target)),
        "finite_regression_not_arbitrary_order_proof": True,
    }


def shear_replay() -> dict:
    rows = []
    total_cells = 0
    digest = hashlib.sha256()
    for c in SHEAR_COMPONENTS:
        A, B, T2, T3 = (collections.Counter() for _ in range(4))
        images = set()
        cells = 0
        for k1 in range(2, c + 1):
            for k2 in range(1, k1):
                T2[k1 + k2] += 1
                for k3 in range(1, k2):
                    T3[k1 + k2 + k3] += 1
                for t in range(k2):
                    exponent = k1 + k2 + t
                    A[exponent] += 1
                    i = t + 1
                    b = k2 - i
                    require(1 <= i < k1 and 0 <= b <= k1 - i - 1, (c, k1, k2, t))
                    require(exponent == k1 + 2 * i - 1 + b, (c, k1, k2, t))
                    require((k2, t) == (i + b, i - 1), (c, k1, k2, t))
                    key = (k1, i, b)
                    require(key not in images, (c, key, "duplicate shear image"))
                    images.add(key)
                    B[exponent] += 1
                    cells += 1
        expected_B_domain = {(k1, i, b)
                             for k1 in range(2, c + 1)
                             for i in range(1, k1)
                             for b in range(k1 - i)}
        require(images == expected_B_domain, (c, "shear image coverage"))
        common = shifted(gaussian(c + 1, 3), 3)
        require(A == B == combined(T2, T3) == common, (c, "depth-two source shear"))
        require(T2 == shifted(gaussian(c, 2), 3), (c, "T2 Gaussian"))
        require(T3 == shifted(gaussian(c, 3), 6), (c, "T3 Gaussian"))
        row = {
            "c": c, "shear_cells": cells,
            "A_relative": sparse(A), "B_relative": sparse(B),
            "T2_relative": sparse(T2), "T3_relative": sparse(T3),
            "common_simplex_relative": sparse(common),
            "bijection_and_inverse_verified": True,
        }
        update_digest(digest, row)
        rows.append(row)
        total_cells += cells
    require(total_cells == 35960, total_cells)
    return {
        "component_values": list(SHEAR_COMPONENTS),
        "component_cells": len(rows), "shear_cells": total_cells,
        "rows": rows, "rows_sha256": digest.hexdigest(),
        "formula": "sum chains x^(sum)+[last]_x = T2+T3 = x^3[c+1 choose 3]_x",
    }


def obstruction_replay() -> dict:
    source, actual, pure_source = (collections.Counter() for _ in range(3))
    rows = []
    chain = (3, 2, 1)
    for D in dyck_words(4):
        if components(D) < 3:
            continue
        z1 = central_cycle(D, 3)
        z2 = central_cycle(z1, 2)
        image = central_cycle(z2, 1)
        prefix_exponent = statistics(z2)["U"] + 1
        actual_exponent = statistics(image)["U"]
        source[prefix_exponent] += 1
        actual[actual_exponent] += 1
        pure_source[statistics(D)["U"] + sum(chain)] += 1
        rows.append({
            "D": D, "depth_two_prefix": z2, "image": image,
            "source_chain_x": statistics(D)["U"] + sum(chain),
            "depth_two_prefix_plus_mark_x": prefix_exponent,
            "actual_x": actual_exponent,
        })
    source, actual, pure_source = (counter(value.items()) for value in (source, actual, pure_source))
    require(source == pure_source, ("fixed numerical pair lifting", sparse(source), sparse(pure_source)))
    require(source == counter(((9, 1), (10, 1), (11, 1), (12, 1))), sparse(source))
    require(actual == counter(((9, 1), (10, 1), (11, 1), (13, 1))), sparse(actual))
    defect = difference(source, actual)
    require(defect == counter(((12, 1), (13, -1))), sparse(defect))
    return {
        "m": 4, "chain": list(chain), "rows": rows,
        "source_x": sparse(source), "actual_x": sparse(actual),
        "source_minus_actual_x": sparse(defect),
        "only_nonzero_record_D": "11001010",
        "fixed_numerical_triple_transport_closed": False,
        "global_depth_three_transport_disproved": False,
        "reason": "one fixed-chain defect obstructs mechanical fixed-chain induction, not the aggregate identity",
    }


def build_analysis() -> dict:
    orders = [order_replay(m) for m in CENSUS_ORDERS]
    shear = shear_replay()
    obstruction = obstruction_replay()
    totals = {
        key: sum(order[key] for order in orders)
        for key in ("strict_chain_records", "depth_two_nested_records", "depth_two_A_terms",
                    "depth_two_B_terms", "fixed_numeric_pair_cells", "fixed_outer_mark_cells")
    }
    require(totals == {
        "strict_chain_records": 66196,
        "depth_two_nested_records": 18277,
        "depth_two_A_terms": 31655,
        "depth_two_B_terms": 31655,
        "fixed_numeric_pair_cells": 120,
        "fixed_outer_mark_cells": 36,
    }, totals)
    return {
        "round": ROUND, "documentation_section": SECTION,
        "construction": "strict-chain nested Raney cycles, Gaussian source polynomials, and the last-mark simplex shear",
        "proof_scope": {
            "nested_bijection": "strictly decreasing primitive-component chains map bijectively to balanced words by nested central cycles",
            "source_chain": "T_(m,d)=sum_D x^(U(D)+d(d+1)/2) [c(D) choose d]_x",
            "known_transport": "T_(m,0)=Q_(m,0), T_(m,1)=Q_(m,1), and T_(m,2)=Q_(m,2) for every m",
            "complete_depth_two_marks": "A_(m,2)=B_(m,2)=T_(m,2)+T_(m,3)=sum_D x^(U(D)+3)[c(D)+1 choose 3]_x for every m",
            "remaining_equivalence": "both depth-two q-Raney candidates hold exactly when T_(m,3)=Q_(m,3)",
            "obstruction": "at m=4 and chain (3,2,1), fixed-chain source minus actual is x^12-x^13",
        },
        "order_replay": {"orders": list(CENSUS_ORDERS), "rows": orders, "totals": totals},
        "shear_replay": shear,
        "obstructions": obstruction,
        "summary": {
            **totals,
            "shear_component_cells": shear["component_cells"],
            "shear_cells": shear["shear_cells"],
            "strict_chain_nested_cycle_bijection_proved": True,
            "source_chain_Gaussian_formula_proved": True,
            "T0_T1_T2_equal_Q0_Q1_Q2_all_orders_proved": True,
            "depth_two_complete_A_B_equality_all_orders_proved": True,
            "depth_two_common_simplex_closed_form_all_orders_proved": True,
            "fixed_outer_mark_A_B_equality_all_orders_proved": True,
            "depth_two_candidates_reduced_to_T3_equals_Q3": True,
            "depth_three_source_transport_all_orders_proved": False,
            "fixed_numerical_triple_transport_closed": False,
            "candidate234A_depth_two_proved": False,
            "candidate234B_depth_two_proved": False,
            "candidate234_general_depth_proved": False,
            "arbitrary_k_kernel_formula_proved": False,
            "target_four_branch_recursion_proved": False,
            "general_marginal_proved": False,
            "natural_area_partner_found": False,
            "original_problem_solved": False,
            "third_party_pdf_or_full_text_saved": False,
            "package_created": False, "branch01_touched": False,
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
