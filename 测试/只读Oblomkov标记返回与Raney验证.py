"""Standard-library independent verifier for round 228.

No project module is imported.  All words, statistics, rotations and branches
are regenerated directly.  Section 234 contains the arbitrary-order proofs.

Original construction notes:

The construction enumerates balanced words from their definitions.  It never
reads a saved target, calls a solver, or uses the candidate identities to
construct their own finite evidence.  Arbitrary-order proofs are in Section 234;
all polynomial identities reported here are finite checks only.
"""
from __future__ import annotations

import argparse
import collections
from functools import lru_cache
import hashlib
import json
import math
from pathlib import Path
import sys

import itertools

ROOT = Path(__file__).resolve().parents[1]
DEFAULT_WITNESS = ROOT / "见证" / "运输" / "oblomkov-marked-return-raney.json"
ROUND = 228
SECTION = 234
CENSUS_ORDERS = tuple(range(1, 11))


@lru_cache(maxsize=None)
def words(n: int) -> tuple[str, ...]:
    require(type(n) is int and n >= 0, n)
    if n == 0:
        return ("",)
    answer = []
    for positions in itertools.combinations(range(2 * n), n):
        selected = frozenset(positions)
        answer.append("".join("1" if i in selected else "0" for i in range(2 * n)))
    answer.sort(key=lambda word: tuple(0 if bit == "1" else 1 for bit in word))
    return tuple(answer)


@lru_cache(maxsize=None)
def heights(word: str) -> tuple[int, ...]:
    answer = [0]
    for bit in word:
        answer.append(answer[-1] + (1 if bit == "1" else -1))
    return tuple(answer)


@lru_cache(maxsize=None)
def statistics(word: str) -> dict:
    if not word:
        return {"heights_b": (), "dinv1": 0, "A_minus": 0, "U": 0}
    east = 0
    e = []
    for bit in word:
        if bit == "0":
            east += 1
        else:
            e.append(east)
    b = tuple(i + 1 - e[i] for i in range(len(e)))
    dinv = sum(b[i] - b[j] in (0, 1)
               for i in range(len(b)) for j in range(i + 1, len(b)))
    a_minus = sum(1 - 2 * value for value in b if value <= 0)
    return {"heights_b": b, "dinv1": dinv, "A_minus": a_minus, "U": dinv + a_minus}


@lru_cache(maxsize=None)
def depth(word: str) -> int:
    return -min(heights(word))


def b_values(word: str) -> tuple[int, ...]:
    return tuple(statistics(word)["heights_b"])


def rotate(word: str, cut: int) -> str:
    require(type(cut) is int and 0 <= cut <= len(word), (word, cut))
    return word[cut:] + word[:cut]


@lru_cache(maxsize=None)
def minimum_cuts(word: str) -> tuple[int, ...]:
    h = heights(word)
    lowest = min(h)
    return tuple(i for i, value in enumerate(h) if value == lowest)


@lru_cache(maxsize=None)
def same_depth_cuts(word: str) -> tuple[int, ...]:
    d = depth(word)
    if d == 0:
        return ()
    h = heights(word)
    first_old_minimum = h.index(-d)
    return tuple(i for i in range(first_old_minimum) if h[i] == 1 - d)


@lru_cache(maxsize=None)
def layer_distributions(n: int) -> tuple[collections.Counter, ...]:
    layers = [collections.Counter() for _ in range(n + 1)]
    for word in words(n):
        layers[depth(word)][statistics(word)["U"]] += 1
    return tuple(layers)


class VerificationError(ValueError):
    pass


def require(condition: bool, message) -> None:
    if not condition:
        raise VerificationError(message)


def canonical_bytes(payload) -> bytes:
    return (json.dumps(payload, ensure_ascii=False, sort_keys=True, indent=2) + "\n").encode()


def update_digest(digest, payload) -> None:
    digest.update(canonical_bytes(payload))


def sparse(counter: collections.Counter) -> list[list[int]]:
    return [[key, counter[key]] for key in sorted(counter)]


def add_poly(target: collections.Counter, source: collections.Counter, shift: int = 0) -> None:
    for exponent, coefficient in source.items():
        target[exponent + shift] += coefficient


def shifted(source: collections.Counter, shift: int) -> collections.Counter:
    return collections.Counter({key + shift: value for key, value in source.items()})


def subtract_nonnegative(left: collections.Counter, right: collections.Counter) -> collections.Counter:
    answer = collections.Counter(left)
    for exponent, coefficient in right.items():
        answer[exponent] -= coefficient
        require(answer[exponent] >= 0, (exponent, answer[exponent]))
    return collections.Counter({key: value for key, value in answer.items() if value})


def q_integer(length: int) -> collections.Counter:
    require(type(length) is int and length >= 0, length)
    return collections.Counter({exponent: 1 for exponent in range(length)})


def binomial(n: int, k: int) -> int:
    return math.comb(n, k) if 0 <= k <= n else 0


def layer_size(m: int, d: int) -> int:
    return binomial(2 * m, m + d) - binomial(2 * m, m + d + 1)


def marked_size(m: int, d: int) -> int:
    first = binomial(2 * m, m + d) - binomial(2 * m, m + d + 2)
    second_numerator = (d + 1) * binomial(2 * m + 2, m - d)
    require(second_numerator % (m + 1) == 0, (m, d, second_numerator))
    require(first == second_numerator // (m + 1), (m, d, first))
    require(first == layer_size(m, d) + layer_size(m, d + 1), (m, d))
    return first


@lru_cache(maxsize=None)
def dyck_words(n: int) -> tuple[str, ...]:
    return tuple(word for word in words(n) if depth(word) == 0)


@lru_cache(maxsize=None)
def zero_cuts(word: str) -> tuple[int, ...]:
    return tuple(index for index, value in enumerate(heights(word)) if value == 0)


@lru_cache(maxsize=None)
def primitive_components(word: str) -> int:
    require(depth(word) == 0, word)
    return len(zero_cuts(word)) - 1


def minimum_marked_certificate(word: str) -> dict:
    """Rotate every minimum vertex and certify its arbitrary Dyck representative."""
    n = len(word) // 2
    require(len(word) == 2 * n and set(word) <= {"0", "1"}, word)
    d = depth(word)
    cuts = minimum_cuts(word)
    rows = []
    for j, cut in enumerate(cuts):
        dyck = rotate(word, cut)
        marked = 2 * n - cut
        dyck_h = heights(dyck)
        require(depth(dyck) == 0 and dyck_h[marked] == d, (word, cut, dyck, marked))
        require(rotate(dyck, marked) == word, (word, cut, dyck, marked))
        zero = zero_cuts(dyck)
        internal = sum(marked < position < 2 * n for position in zero)
        j_check = internal + int(d == 0 and marked < 2 * n)
        require(j_check == j, (word, cut, j, j_check, zero, marked))
        rows.append({"cut": cut, "dyck": dyck, "marked": marked, "j": j})
    return {"word": word, "depth": d, "alpha": len(cuts), "marks": rows}


def alpha_translation_certificate(word: str) -> dict:
    """Translate the number of minimum cuts into primitive-component data."""
    d = depth(word)
    alpha = len(minimum_cuts(word))
    if d == 0:
        components = primitive_components(word)
        require(alpha == components + 1, (word, alpha, components))
        return {"word": word, "depth": d, "alpha": alpha,
                "dyck": word, "components": components, "rule": "c+1"}
    first = minimum_cuts(word)[0]
    dyck = rotate(word, first)
    components = primitive_components(dyck)
    require(alpha == components, (word, dyck, alpha, components))
    return {"word": word, "depth": d, "alpha": alpha,
            "dyck": dyck, "components": components, "rule": "c"}


def return_decomposition_certificate(word: str) -> dict:
    """Replace all same-depth cut states by zero vertices of one Dyck factor."""
    d = depth(word)
    require(d >= 1, word)
    h = heights(word)
    tau = h.index(-d)
    s = h.index(1 - d)
    factor = word[s:tau - 1]
    require(depth(factor) == 0, (word, factor))
    zeros = zero_cuts(factor)
    cuts = same_depth_cuts(word)
    require(cuts == tuple(s + position for position in zeros),
            (word, cuts, s, zeros))
    b = b_values(word)
    M = sum(value == 1 - d for value in b)
    rows = []
    for j, cut in enumerate(cuts):
        before = word[:cut].count("1")
        K = sum(value == 2 - d for value in b[:before])
        require(K == j, (word, cut, K, j))
        rows.append({"cut": cut, "K": K})
    return {"word": word, "depth": d, "tau": tau, "s": s,
            "D": factor, "zero_cuts": zeros, "components": len(zeros) - 1,
            "M": M, "cuts": rows}


def failed_last_component_embedding(word: str, minimum_index: int) -> dict:
    """Replay the rejected geometric embedding; this is not used as a bijection."""
    n = len(word) // 2
    d = depth(word)
    require(d >= 1, word)
    cut = minimum_cuts(word)[minimum_index]
    dyck = rotate(word, cut)
    marked = 2 * n - cut
    zeros = zero_cuts(dyck)
    s = next(position for position in zeros if position > marked)
    last_start = zeros[-2]
    A, D, B = dyck[:s], dyck[s:last_start], dyck[last_start:]
    E = B[1:-1]
    image_dyck = D + "1" + E + A + "0"
    image_marked = len(D) + 1 + len(E) + marked
    image = rotate(image_dyck, image_marked)
    require(depth(image_dyck) == 0 and depth(image) == d + 1,
            (word, dyck, image_dyck, image))
    return {"source": word, "j": minimum_index, "dyck": dyck, "marked": marked,
            "A": A, "D": D, "E": E, "image_dyck": image_dyck,
            "image_marked": image_marked, "image": image,
            "source_U": statistics(word)["U"], "image_U": statistics(image)["U"],
            "actual_U_delta": statistics(image)["U"] - statistics(word)["U"],
            "required_U_delta": minimum_index}


def order_census(n: int, layers, previous_layers) -> dict:
    objects = words(n)
    alpha_digest = hashlib.sha256()
    return_digest = hashlib.sha256()
    rotation_digest = hashlib.sha256()
    rows = []
    total_alpha_marks = total_return_marks = total_height_vertices = 0
    for d in range(n + 1):
        Q = layers[d]
        target = collections.Counter(Q)
        add_poly(target, layers[d + 1] if d < n else collections.Counter())
        alpha_poly = collections.Counter()
        return_poly = collections.Counter()
        alpha_marks = return_marks = 0
        height_vertices = sum(heights(y).count(d) for y in dyck_words(n))
        for word in objects:
            if depth(word) != d:
                continue
            U = statistics(word)["U"]
            alpha_row = alpha_translation_certificate(word)
            alpha = alpha_row["alpha"]
            alpha_marks += alpha
            for j in range(alpha):
                alpha_poly[U + j] += 1
            marked_row = minimum_marked_certificate(word)
            require(marked_row["alpha"] == alpha, (word, alpha_row, marked_row))
            for mark in marked_row["marks"]:
                update_digest(rotation_digest,
                              [word, mark["cut"], mark["dyck"], mark["marked"], mark["j"]])
            update_digest(alpha_digest, [word, alpha_row["dyck"], alpha, alpha_row["rule"]])
            if d >= 1:
                ret = return_decomposition_certificate(word)
                c = ret["components"]
                M = ret["M"]
                require(c + 1 == len(ret["cuts"]), (word, ret))
                return_marks += c + 1
                for j in range(c + 1):
                    return_poly[U + M - 1 + j] += 1
                update_digest(return_digest,
                              [word, ret["D"], ret["M"], c,
                               [[row["cut"], row["K"]] for row in ret["cuts"]]])
        expected = marked_size(n, d)
        require(alpha_marks == expected, (n, d, alpha_marks, expected))
        require(height_vertices == expected, (n, d, height_vertices, expected))
        require(sum(alpha_poly.values()) == expected, (n, d))
        if d >= 1:
            require(return_marks == expected, (n, d, return_marks, expected))
            require(sum(return_poly.values()) == expected, (n, d))
        else:
            require(not return_poly and return_marks == 0, (n, d))
        # These equalities are evidence for candidates, never an arbitrary-order proof.
        require(alpha_poly == target, (n, d, "alpha candidate", alpha_poly, target))
        if d >= 1:
            require(return_poly == target, (n, d, "return candidate", return_poly, target))
        total_alpha_marks += alpha_marks
        total_return_marks += return_marks
        total_height_vertices += height_vertices
        rows.append({
            "depth": d, "words": sum(Q.values()), "Q": sparse(Q),
            "dyck_height_vertices": height_vertices,
            "alpha_marks": alpha_marks, "return_marks": return_marks,
            "unweighted_marked_formula": expected,
            "alpha_marked_polynomial": sparse(alpha_poly),
            "return_marked_polynomial": sparse(return_poly),
            "target_Q_d_plus_Q_d1": sparse(target),
            "alpha_q_Raney_candidate_matches": alpha_poly == target,
            "return_q_Raney_candidate_matches": d >= 1 and return_poly == target,
        })
    return {
        "order": n, "balanced_words": len(objects), "dyck_words": len(dyck_words(n)),
        "alpha_marked_records": total_alpha_marks,
        "return_marked_records": total_return_marks,
        "dyck_height_vertices": total_height_vertices,
        "alpha_translation_digest": alpha_digest.hexdigest(),
        "minimum_rotation_digest": rotation_digest.hexdigest(),
        "return_decomposition_digest": return_digest.hexdigest(),
        "layers": rows,
    }


def branch_rearrangement_census(n: int, layers, previous_layers) -> list[dict]:
    if n == 1:
        return []
    rows = []
    for r in range(1, n + 1):
        A = collections.Counter()
        B = collections.Counter()
        for parent in words(n - 1):
            d = depth(parent)
            U = statistics(parent)["U"]
            if d == r - 1:
                for j, cut in enumerate(minimum_cuts(parent)):
                    A[U + 2 * r - 1 + j] += 1
            if d == r:
                ret = return_decomposition_certificate(parent)
                for j, cut_row in enumerate(ret["cuts"]):
                    B[U + 2 * r + ret["M"] - 1 + j] += 1
        require(A + B == layers[r], (n, r, "actual deletion branches"))
        down = shifted(previous_layers[r - 1], 2 * r - 1)
        same = shifted(previous_layers[r], 2 * r) if r <= n - 1 else collections.Counter()
        up = shifted(previous_layers[r + 1], 2 * r) if r + 1 <= n - 1 else collections.Counter()
        extra_A = subtract_nonnegative(A, down)
        guessed_A = collections.Counter(down)
        add_poly(guessed_A, shifted(previous_layers[r], 2 * r - 1) if r <= n - 1 else collections.Counter())
        guessed_B = collections.Counter(same)
        add_poly(guessed_B, up)
        require(A == guessed_A and B == guessed_B, (n, r, "finite branch candidate"))
        rows.append({"depth": r, "A": sparse(A), "B": sparse(B),
                     "extra_A": sparse(extra_A),
                     "candidate_A_matches": A == guessed_A,
                     "candidate_B_matches": B == guessed_B})
    return rows


def build_analysis() -> dict:
    layers = {n: layer_distributions(n) for n in range(0, 11)}
    censuses = []
    branches = []
    for n in CENSUS_ORDERS:
        censuses.append(order_census(n, layers[n], layers[n - 1]))
        branches.extend(branch_rearrangement_census(n, layers[n], layers[n - 1]))
    counterexample = failed_last_component_embedding("100101", 1)
    require(counterexample["actual_U_delta"] == 0 and counterexample["required_U_delta"] == 1,
            counterexample)
    return {
        "metadata": {
            "witness_kind": "oblomkov-marked-return-raney-round228-v1",
            "round": ROUND, "section": SECTION, "date": "2026-12-12",
            "title": "Oblomkov marked-return decomposition, unweighted Raney laws, and finite q-Raney reduction",
            "construction_reads_target_coefficients": False,
            "target_file_read": False, "saved_target_compared": False,
            "solver_used": False, "old_formal_witnesses_modified": False,
            "github_uploaded": False, "update_package_created": False,
            "full_repository_tests_run": False, "next_round_started": False,
            "natural_area_partner_constructed": False, "original_problem_solved": False,
            "general_marginal_theorem_proved": False, "U_depth_recurrence_proved": False,
            "minimum_marked_rotation_proved": True,
            "return_decomposition_and_K_index_proved": True,
            "unweighted_marked_identities_proved": True,
            "conditional_q_Raney_reduction_proved": True,
            "general_q_Raney_identities_proved": False,
            "last_component_weight_preserving_bijection_constructed": False,
        },
        "arbitrary_order_results": {
            "minimum_rotation": "For every depth-d balanced word, its minimum-height cuts rotate bijectively to all height-d vertices of Dyck words; the selected minimum becomes the marked vertex.",
            "alpha_translation": "For a Dyck word alpha=c+1; for positive depth, rotation at the first minimum gives alpha=c(y), where c counts primitive Dyck components.",
            "return_decomposition": "For d>=1, D=z[s:tau-1] is Dyck and the legal same-depth cuts are exactly s+u_j for the zero vertices u_j of D; K=j and their number is c(D)+1.",
            "simplified_B": "B_(n,r)=x^(2r) sum_z x^(U(z)+M(z)-1) [c(z)+1]_x.",
            "unweighted_law": "Both marked totals are q_(m,d)+q_(m,d+1)=binomial(2m,m+d)-binomial(2m,m+d+2)=(d+1)/(m+1) binomial(2m+2,m-d).",
            "generating_functions": "V_d(z)=F_d(z)^2=z^(2d)C(z^2)^(2d+2); the return-marked class has z^2 C(z^2)^2 F_(d-1)(z)^2, the same function.",
            "conditional_reduction": "If sum_z x^U[alpha]_x=Q_(m,d)+Q_(m,d+1), and for d>=1 sum_z x^(U+M-1)[c+1]_x=Q_(m,d)+Q_(m,d+1), then A=down+up and B=same+up, hence the target four-branch recursion follows.",
            "proof_location": "文档/定理/Oblomkov标记返回与qRaney归约.md, Theorems 234.1--234.4",
        },
        "finite_censuses": censuses,
        "finite_branch_rearrangements": branches,
        "failed_embedding_counterexample": counterexample,
        "evidence_summary": {
            "orders": list(CENSUS_ORDERS),
            "balanced_words": sum(row["balanced_words"] for row in censuses),
            "dyck_words": sum(row["dyck_words"] for row in censuses),
            "alpha_marked_records": sum(row["alpha_marked_records"] for row in censuses),
            "return_marked_records": sum(row["return_marked_records"] for row in censuses),
            "dyck_height_vertices": sum(row["dyck_height_vertices"] for row in censuses),
            "recursive_cells_checked": len(branches),
            "both_q_Raney_candidates_hold_coefficientwise_through_order": 10,
            "finite_computation_is_not_general_proof": True,
            "target_two_step_recurrence_remains_unproved": True,
            "general_marginal_remains_unresolved": True,
        },
        "scope_boundary": "The rotation, return decomposition, unweighted marked laws, and conditional reduction are arbitrary-order results. Both general-x q-Raney identities and the branch rearrangement are only verified through order 10. The target four-branch recursion, general U/area marginal, natural area partner, actual second statistic, saved target, complete decomposition, and original problem remain unresolved.",
    }


def write_new(result: dict, path=DEFAULT_WITNESS) -> None:
    path = Path(path)
    require(not path.exists(), (str(path), "refuse to overwrite"))
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_bytes(canonical_bytes(result))


def verify_witness(path=DEFAULT_WITNESS) -> None:
    path = Path(path)
    raw = path.read_bytes()
    result = json.loads(raw)
    require(raw == canonical_bytes(result), (str(path), "noncanonical bytes"))
    require(result == build_analysis(), (str(path), "content mismatch"))


def main(argv=None) -> None:
    parser = argparse.ArgumentParser()
    parser.add_argument("--write", action="store_true")
    parser.add_argument("--verify", action="store_true")
    args = parser.parse_args(argv)
    if args.verify:
        verify_witness()
        print(f"verified {DEFAULT_WITNESS}", file=sys.stderr)
        return
    result = build_analysis()
    if args.write:
        write_new(result)
    sys.stdout.buffer.write(canonical_bytes(result))


if __name__ == "__main__":
    main()
