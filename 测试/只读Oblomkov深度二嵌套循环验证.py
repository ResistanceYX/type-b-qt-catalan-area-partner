"""Independent round-247 verifier; standard library only, no project imports."""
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
DEFAULT_WITNESS = ROOT / "见证" / "运输" / "oblomkov-depth-two-nested-cycle.json"
ROUND = 247
SECTION = 253
CENSUS_ORDERS = tuple(range(1, 10))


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


def grouped_defects(groups) -> list[dict]:
    answer = []
    for key in sorted(groups):
        target, actual = groups[key]
        defect = clean_counter(signed_difference(target, actual))
        if defect:
            answer.append({"key": list(key), "signed_defect": sparse(defect)})
    return answer


def order_census(m: int) -> tuple[dict, list[dict]]:
    require(type(m) is int and m >= 1, m)
    target = collections.Counter()
    actual = collections.Counter()
    images = set()
    records = []
    residual_histogram = collections.Counter()
    per_dyck_defective = per_outer_mark_defective = 0
    ja_groups = collections.defaultdict(lambda: (collections.Counter(), collections.Counter()))
    middle_groups = collections.defaultdict(lambda: (collections.Counter(), collections.Counter()))
    digest = hashlib.sha256()

    for D in dyck_words(m):
        source_U = statistics(D)["U"]
        c = components(D)
        d_target = collections.Counter()
        d_actual = collections.Counter()
        for j in range(1, c + 1):
            dj_target = collections.Counter()
            dj_actual = collections.Counter()
            for a in range(1, j):
                row = nested_certificate(D, j, a)
                row = {"m": m, **row}
                records.append(row)
                update_digest(digest, row)
                image = row["y"]
                require(image not in images, (m, D, j, a, image))
                images.add(image)
                E, U = row["target_exponent"], row["image_U"]
                for counter in (target, d_target, dj_target):
                    add_term(counter, E)
                for counter in (actual, d_actual, dj_actual):
                    add_term(counter, U)
                for groups, key in ((ja_groups, (j, a)),
                                    (middle_groups, (j, a, row["S"]))):
                    add_term(groups[key][0], E)
                    add_term(groups[key][1], U)
                add_term(residual_histogram, row["residual"])
            if signed_difference(dj_target, dj_actual):
                per_outer_mark_defective += 1
        if signed_difference(d_target, d_actual):
            per_dyck_defective += 1

    depth_two_words = {word for word in words(m) if depth(word) == 2}
    require(images == depth_two_words,
            (m, len(images), len(depth_two_words),
             sorted(depth_two_words - images)[:1], sorted(images - depth_two_words)[:1]))
    layers = layer_distributions(m)
    direct_Q2 = layers[2] if len(layers) > 2 else collections.Counter()
    direct_Q1 = layers[1] if len(layers) > 1 else collections.Counter()

    Q1 = collections.Counter()
    triangle = collections.Counter()
    for D in dyck_words(m):
        U = statistics(D)["U"]
        c = components(D)
        for j in range(1, c + 1):
            add_term(Q1, U + j)
        for i in range(1, c + 1):
            for j in range(i, c + 1):
                add_term(triangle, U + i + j - 1)
    require(Q1 == direct_Q1, (m, "depth-one base"))
    combined = collections.Counter(Q1)
    combined.update(target)
    require(combined == triangle, (m, "a=0/a>=1 decomposition"))

    ja_defects = grouped_defects(ja_groups)
    middle_defects = grouped_defects(middle_groups)
    global_defect = clean_counter(signed_difference(target, actual))
    combined_direct = collections.Counter(direct_Q1)
    combined_direct.update(direct_Q2)
    common_target_defect = clean_counter(signed_difference(triangle, combined_direct))

    # The finite census is deliberately checked, but is not promoted to a theorem.
    require(not global_defect, (m, "finite global defect", sparse(global_defect)))
    require(not ja_defects, (m, "finite fixed-(j,a) defect", ja_defects[:1]))
    require(not middle_defects, (m, "finite fixed-middle defect", middle_defects[:1]))

    row = {
        "m": m,
        "balanced_words": len(words(m)),
        "dyck_words": len(dyck_words(m)),
        "depth_two_words": len(depth_two_words),
        "nested_records": len(records),
        "unique_images": len(images),
        "inverse_and_coverage_verified": True,
        "target_extra_polynomial": sparse(target),
        "actual_Q2_polynomial": sparse(direct_Q2),
        "global_signed_defect": sparse(global_defect),
        "per_dyck_defective": per_dyck_defective,
        "per_outer_mark_defective": per_outer_mark_defective,
        "fixed_numeric_mark_groups": len(ja_groups),
        "fixed_numeric_mark_nonzero_defects": ja_defects,
        "fixed_middle_word_groups": len(middle_groups),
        "fixed_middle_word_nonzero_defects": middle_defects,
        "residual_histogram": sparse(residual_histogram),
        "Q1_polynomial": sparse(Q1),
        "component_triangle_polynomial": sparse(triangle),
        "Q1_plus_extra_minus_triangle": sparse(signed_difference(combined, triangle)),
        "triangle_minus_Q1_plus_Q2": sparse(common_target_defect),
        "records_sha256": digest.hexdigest(),
    }
    return row, records


def explicit_examples() -> dict:
    off_by_one = nested_certificate("1010", 2, 1)
    require(off_by_one["target_exponent"] == 4 and off_by_one["image_U"] == 4,
            off_by_one)

    D = "101010"
    fixed_target = collections.Counter()
    fixed_actual = collections.Counter()
    fixed_ja_target = collections.Counter()
    fixed_ja_actual = collections.Counter()
    ja_rows = []
    for dyck in dyck_words(3):
        for j in range(1, components(dyck) + 1):
            for a in range(1, j):
                row = nested_certificate(dyck, j, a)
                if dyck == D:
                    add_term(fixed_target, row["target_exponent"])
                    add_term(fixed_actual, row["image_U"])
                if (j, a) == (2, 1):
                    add_term(fixed_ja_target, row["target_exponent"])
                    add_term(fixed_ja_actual, row["image_U"])
                    ja_rows.append({key: row[key] for key in
                                    ("D", "j", "a", "y", "target_exponent", "image_U")})
    return {
        "off_by_one_guard": {
            "D": "1010", "j": 2, "a": 1,
            "correct_exponent": off_by_one["target_exponent"],
            "incorrect_exponent_U_plus_j_plus_a_minus_one": 3,
            "image": off_by_one["y"], "image_U": off_by_one["image_U"],
        },
        "fixed_D_101010": {
            "target_polynomial": sparse(fixed_target),
            "actual_polynomial": sparse(fixed_actual),
            "signed_defect": sparse(signed_difference(fixed_target, fixed_actual)),
        },
        "fixed_numeric_mark_m3_j2_a1": {
            "rows": ja_rows,
            "target_polynomial": sparse(fixed_ja_target),
            "actual_polynomial": sparse(fixed_ja_actual),
            "signed_defect": sparse(signed_difference(fixed_ja_target, fixed_ja_actual)),
        },
        "residual_example_D_101010_j2_a1": nested_certificate(D, 2, 1),
    }


def build_analysis() -> dict:
    census = []
    records = []
    for m in CENSUS_ORDERS:
        row, new_records = order_census(m)
        census.append(row)
        records.extend(new_records)
    summary = {
        "orders": len(CENSUS_ORDERS),
        "balanced_words": sum(row["balanced_words"] for row in census),
        "dyck_words": sum(row["dyck_words"] for row in census),
        "depth_two_words": sum(row["depth_two_words"] for row in census),
        "nested_records": len(records),
        "inverse_coverage_and_residual_formula_checks": len(records),
        "per_dyck_defective": sum(row["per_dyck_defective"] for row in census),
        "per_outer_mark_defective": sum(row["per_outer_mark_defective"] for row in census),
        "fixed_numeric_mark_groups": sum(row["fixed_numeric_mark_groups"] for row in census),
        "fixed_middle_word_groups": sum(row["fixed_middle_word_groups"] for row in census),
        "all_finite_global_defects_vanish": all(not row["global_signed_defect"] for row in census),
        "all_finite_fixed_numeric_mark_defects_vanish": all(
            not row["fixed_numeric_mark_nonzero_defects"] for row in census),
        "all_finite_fixed_middle_word_defects_vanish": all(
            not row["fixed_middle_word_nonzero_defects"] for row in census),
        "all_finite_common_target_comparisons_vanish": all(
            not row["triangle_minus_Q1_plus_Q2"] for row in census),
        "finite_zero_defect_is_not_arbitrary_order_proof": True,
        "common_target_value_proved": False,
        "fixed_numeric_mark_vanishing_proved": False,
        "fixed_middle_word_vanishing_proved": False,
    }
    raw = {
        "round": ROUND,
        "section": SECTION,
        "parameters": {"census_orders": list(CENSUS_ORDERS)},
        "exact_formula": {
            "domain": "D is Dyck and 1 <= a < j <= c(D)",
            "nested_cycle": "Psi(D,j)=R0L1B; Psi^(2)(D,j,a)=R0Psi(L,a)1B",
            "inverse": ("for y=R0S0P1A1B, set L=P(1A0)S, z=R0L1B, "
                        "(D,j)=Psi^(-1)(z), a=c(P)+1"),
            "target_exponent": "U(D)+j+a",
            "Q2_candidate": "sum_D sum_(1<=a<j<=c(D)) x^(U(D)+j+a)",
            "residual": "r=U(D)+j+a-U(Psi^(2)(D,j,a))=a-D_L-D_R-H",
            "H": "2N_1(P)+N_2(P)+N_1(A)+2",
            "signed_interface": "sum_(D,j,a)(x^(U(D)+j+a)-x^U(Psi^(2)(D,j,a)))",
            "common_target_value_proved": False,
        },
        "finite_census": census,
        "cycle_records": records,
        "explicit_examples": explicit_examples(),
        "verification_summary": summary,
        "scope_boundary": (
            "Arbitrary-order results are the explicit nested-cycle bijection onto depth-two words "
            "and its exact coordinate-residual interface with transport exponent U(D)+j+a. "
            "Fixed-D and fixed-(D,j) defects can be nonzero. Global, fixed-numeric-(j,a), and "
            "fixed-middle-word zero defects are certified only for orders one through nine; they "
            "are not arbitrary-order vanishing theorems. Consequently this round does not prove "
            "P_m=Q_(m,1)+Q_(m,2), does not close candidate 234.A or 234.B at depth one, and does "
            "not prove the general common-spine sum, arbitrary-k kernel formula, four-branch "
            "recursion, general marginal, natural area partner, or original problem. Round 244 "
            "keeps its independent joint B interface. No round 248 is started."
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
