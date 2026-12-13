"""Round 238: single-block initial weights and marked zero-cut factorization.

The arbitrary-order results are the initial weight law and the prefix/suffix
factorization. They do not close the suffix generating function or prove the
arbitrary-k kernel formula. Exact integer coordinates and signed external
linear forms are used; finite regressions and explicit obstructions are kept
separate. No saved target coefficients, solver, or external symbolic package
is used.
"""
from __future__ import annotations

import argparse
import collections
from functools import lru_cache
import itertools
import json
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[3]
DEFAULT_WITNESS = ROOT / "见证" / "运输" / "oblomkov-raney-orbit-initial-zerocut.json"
ROUND = 238
SECTION = 244


class VerificationError(ValueError):
    pass


def require(condition: bool, message) -> None:
    if not condition:
        raise VerificationError(message)


def canonical_bytes(payload) -> bytes:
    return (json.dumps(payload, ensure_ascii=False, sort_keys=True, indent=2) + "\n").encode()


def clean(counter: collections.Counter) -> collections.Counter:
    return collections.Counter({key: value for key, value in counter.items() if value})


def signed_difference(left: collections.Counter, right: collections.Counter) -> collections.Counter:
    answer = collections.Counter(left)
    answer.subtract(right)
    return clean(answer)


@lru_cache(maxsize=None)
def words(n: int) -> tuple[str, ...]:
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
    require(depth(word) == 0, word)
    cuts = zero_cuts(word)
    return tuple(word[cuts[i]:cuts[i + 1]] for i in range(len(cuts) - 1))


@lru_cache(maxsize=None)
def dyck_words(n: int) -> tuple[str, ...]:
    return tuple(word for word in words(n) if depth(word) == 0)


@lru_cache(maxsize=None)
def primitive_words(n: int) -> tuple[str, ...]:
    if n == 0:
        return ("",)
    return tuple("1" + word + "0" for word in dyck_words(n - 1))


@lru_cache(maxsize=None)
def dyck_coordinates(word: str) -> tuple[int, ...]:
    require(depth(word) == 0 and word.count("0") == word.count("1"), word)
    return b_values(word)


def coordinate_shift(d: int, i: int) -> int:
    require(type(d) is int and d >= 0 and 0 <= i <= 2 * d, (d, i))
    return -i if i <= d else i - 2 * d


def inserted_coordinates(d: int, i: int, block: str) -> tuple[int, ...]:
    shift = coordinate_shift(d, i)
    return tuple(shift + value for value in dyck_coordinates(block))


def single_increment(d: int, i: int, block: str) -> int:
    old = tuple(range(1 - d, 1))
    s = max(0, i - d)
    before, after = old[:s], old[s:]
    answer = statistics(block)["U"]
    for x in inserted_coordinates(d, i, block):
        if x <= 0:
            answer += 1 - 2 * x
        answer += sum(y in (x, x + 1) for y in before)
        answer += sum(y in (x, x - 1) for y in after)
    return answer


def pair_cross(d: int, i: int, left: str, j: int, right: str) -> int:
    require(0 <= i < j <= 2 * d, (d, i, j))
    return sum(x - y in (0, 1)
               for x in inserted_coordinates(d, i, left)
               for y in inserted_coordinates(d, j, right))


def configuration_U(d: int, factors) -> int:
    factors = tuple(factors)
    require(len(factors) == 2 * d + 1, (d, factors))
    for factor in factors:
        dyck_coordinates(factor)
    answer = d * d + sum(single_increment(d, i, factor)
                         for i, factor in enumerate(factors))
    answer += sum(pair_cross(d, i, factors[i], j, factors[j])
                  for i in range(len(factors)) for j in range(i + 1, len(factors)))
    return answer


def offset_factors(d: int, offsets, inside) -> tuple[str, ...]:
    offsets = tuple(offsets)
    inside = tuple(inside)
    require(len(offsets) == len(inside), (offsets, inside))
    factors = [""] * (2 * d + 1)
    for offset, block in zip(offsets, inside):
        require(0 <= d + offset <= 2 * d and depth(block) == 0, (d, offset, block))
        factors[d + offset] = block
    return tuple(factors)


def factor_configurations(slot_count: int, total: int):
    require(type(slot_count) is int and slot_count >= 0, slot_count)
    require(type(total) is int and total >= 0, total)
    factors = [""] * slot_count

    def visit(position: int, remaining: int):
        if position == slot_count:
            if remaining == 0:
                yield tuple(factors)
            return
        for size in range(remaining + 1):
            for block in dyck_words(size):
                factors[position] = block
                yield from visit(position + 1, remaining - size)
        factors[position] = ""

    yield from visit(0, total)


def old_offsets(k: int, d: int | None = None) -> tuple[int, ...]:
    require(type(k) is int and k >= 1, k)
    offsets = tuple(range(-k, k))
    if d is not None:
        require(type(d) is int and d >= 1, d)
        offsets = tuple(offset for offset in offsets if -d <= offset <= d)
    return offsets


def reachable_external_targets(k: int, offsets, inside, d: int | None = None) -> tuple:
    left_exists = d is None or d >= k + 1
    right_exists = d is None or d >= k
    targets = collections.Counter()
    for offset, block in zip(offsets, inside):
        for constant in (abs(offset) + value for value in dyck_coordinates(block)):
            if left_exists:
                for external in (constant, constant + 1):
                    if external >= k + 2:
                        targets[("L", external)] += 1
            if right_exists:
                for external in (constant, constant - 1):
                    if external >= k + 1:
                        targets[("R", external)] += 1
    return tuple(sorted((side, external, n)
                        for (side, external), n in targets.items()))


def vector_counter(vector: tuple) -> collections.Counter:
    return collections.Counter({(side, external): n for side, external, n in vector})


def canonical_vector(counter: collections.Counter) -> tuple:
    counter = clean(counter)
    return tuple(sorted((side, external, n)
                        for (side, external), n in counter.items()))


def sparse_environment(environment) -> dict[int, str]:
    answer = {int(offset): block for offset, block in dict(environment).items() if block}
    for offset, block in answer.items():
        require(offset not in (-1, 0, 1) and depth(block) == 0, (offset, block))
    return answer


def validate_jump_arguments(k: int, d: int, B: str, environment) -> dict[int, str]:
    require(type(k) is int and k >= 2, k)
    require(type(d) is int and d >= 1, d)
    require(B in primitive_words(len(B) // 2) and len(B) >= 2, B)
    environment = sparse_environment(environment)
    allowed = set(old_offsets(k, d)) - {-1, 0, 1}
    require(set(environment) <= allowed, (k, d, environment, allowed))
    return environment


def weight_form(k: int, d: int, base: dict[int, str]) -> tuple[int, tuple]:
    """Return U-d^2-2kd and its arbitrary-exterior coordinate linear form."""
    offsets = tuple(sorted(base))
    inside = tuple(base[offset] for offset in offsets)
    require(set(offsets) <= set(old_offsets(k, d)), (k, d, offsets))
    factors = offset_factors(d, offsets, inside)
    constant = configuration_U(d, factors) - d * d - 2 * k * d
    vector = reachable_external_targets(k, offsets, inside, d)
    return constant, vector


def coordinate_jump_form(k: int, d: int, B: str, environment=None) -> tuple[int, tuple]:
    """The proved Phi_(k,d,E)(B), including the signed exterior difference."""
    environment = validate_jump_arguments(k, d, B, {} if environment is None else environment)
    A = B[1:-1]
    constant = -len(dyck_components(environment.get(-2, "")))
    external = collections.Counter()
    left_exists = d >= k + 1
    right_exists = d >= k
    for a in dyck_coordinates(A):
        constant += int(1 <= a <= d - 1) + int(2 <= a <= d)
        if left_exists:
            if a + 1 >= k + 2:
                external[("L", a + 1)] += 1
            if a + 3 >= k + 2:
                external[("L", a + 3)] -= 1
        if right_exists:
            if a >= k + 1:
                external[("R", a)] += 1
            if a + 2 >= k + 1:
                external[("R", a + 2)] -= 1
        for offset, block in environment.items():
            for value in dyck_coordinates(block):
                x = abs(offset) + value
                if offset < -1:
                    constant += int(a == x - 1) - int(a == x - 3)
                elif offset > 1:
                    constant += int(a == x) - int(a == x - 2)
    return constant, canonical_vector(external)


def stable_coordinate_jump_form(k: int, B: str, environment=None) -> tuple[int, tuple]:
    """The d-large specialization; this is not used as an all-depth proof."""
    require(type(k) is int and k >= 2, k)
    environment = sparse_environment({} if environment is None else environment)
    require(B in primitive_words(len(B) // 2) and len(B) >= 2, B)
    A = B[1:-1]
    constant = -len(dyck_components(environment.get(-2, "")))
    external = collections.Counter()
    for a in dyck_coordinates(A):
        constant += min(a, 2)
        if a + 1 >= k + 2:
            external[("L", a + 1)] += 1
        if a + 3 >= k + 2:
            external[("L", a + 3)] -= 1
        if a >= k + 1:
            external[("R", a)] += 1
        if a + 2 >= k + 1:
            external[("R", a + 2)] -= 1
        for offset, block in environment.items():
            for value in dyck_coordinates(block):
                x = abs(offset) + value
                if offset < -1:
                    constant += int(a == x - 1) - int(a == x - 3)
                elif offset > 1:
                    constant += int(a == x) - int(a == x - 2)
    return constant, canonical_vector(external)


def actual_coordinate_jump(k: int, d: int, B: str, environment,
                           C: str, S: str, Rp: str) -> tuple[int, tuple]:
    """Directly rebuild both adjacent Raney configurations and subtract."""
    environment = validate_jump_arguments(k, d, B, environment)
    require(all(depth(block) == 0 for block in (C, S, Rp)), (C, S, Rp))
    A = B[1:-1]
    before = {-1: B + Rp, 0: C, 1: S}
    after = {-1: Rp, 0: C + "1" + S + "0", 1: A}
    before.update(environment)
    after.update(environment)
    u0, v0 = weight_form(k, d, before)
    u1, v1 = weight_form(k, d, after)
    vector = signed_difference(vector_counter(v1), vector_counter(v0))
    return u1 - u0 - 1, canonical_vector(vector)


def cycle_state(word: str, r: int) -> tuple[str, str, str]:
    components = dyck_components(word)
    require(1 <= r <= len(components), (word, r))
    special = components[r - 1]
    C = "".join(components[:r - 1])
    S = special[1:-1]
    R = "".join(components[r:])
    return R, C, S


def orbit_H_form(k: int, d: int, D: str, r: int, environment=None) -> tuple[int, tuple]:
    environment = sparse_environment({} if environment is None else environment)
    R, C, S = cycle_state(D, r)
    base = {-1: R, 0: C, 1: S}
    base.update(environment)
    constant, vector = weight_form(k, d, base)
    return constant - r, vector


def filtered_environment(k: int, d: int, candidate: dict[int, str]) -> dict[int, str]:
    allowed = set(old_offsets(k, d)) - {-1, 0, 1}
    return {offset: block for offset, block in sorted(candidate.items())
            if offset in allowed}


ENVIRONMENT_TEMPLATES = (
    {},
    {-2: "10"},
    {-2: "1010"},
    {-3: "10", 2: "10"},
    {-4: "1010", -2: "10", 2: "1100", 3: "10"},
    {2: "1010"},
    {-3: "1100", 3: "1010"},
)

CONTEXTS = (
    ("", "10", ""),
    ("10", "", "1010"),
    ("1100", "10", "10"),
)


def add_monomial(polynomial: collections.Counter, constant: int, vector: tuple,
                 coefficient: int) -> None:
    polynomial[(constant, vector)] += coefficient


def multiply_constant(polynomial: collections.Counter, factor: collections.Counter,
                      constant: int, vector: tuple, sign: int) -> None:
    for exponent, coefficient in factor.items():
        add_monomial(polynomial, constant + exponent, vector, sign * coefficient)


def direct_orbit_residual(z: list[tuple[int, tuple]]) -> collections.Counter:
    c = len(z)
    answer = collections.Counter()
    for s in range(1, c + 1):
        for r in range(s + 1, c + 1):
            zr, zs = z[r - 1], z[s - 1]
            add_monomial(answer, zr[0] + r + s - 1, zr[1], 1)
            add_monomial(answer, zs[0] + s + r - 1, zs[1], -1)
    return clean(answer)


def suffix_factor(c: int, i: int) -> collections.Counter:
    h = min(i - 1, c - i + 1)
    answer = collections.Counter()
    for left in range(h):
        for right in range(c - h):
            answer[i + left + right] += 1
    return clean(answer)


def component_suffix_factor(c: int, i: int) -> collections.Counter:
    p, q = i - 2, c - i
    answer = collections.Counter()
    for left in range(p + 1):
        for right in range(q + 1):
            answer[p + 2 + left + right] += 1
    return clean(answer)


def summation_by_parts_orbit_residual(z: list[tuple[int, tuple]]) -> collections.Counter:
    c = len(z)
    answer = collections.Counter()
    for i in range(2, c + 1):
        factor = suffix_factor(c, i)
        multiply_constant(answer, factor, z[i - 1][0], z[i - 1][1], 1)
        multiply_constant(answer, factor, z[i - 2][0], z[i - 2][1], -1)
    return clean(answer)




def validate_initial_arguments(k: int, d: int, D: str, environment) -> dict[int, str]:
    require(type(k) is int and k >= 2, k)
    require(type(d) is int and d >= 1, d)
    require(type(D) is str and len(D) >= 2, D)
    dyck_coordinates(D)
    environment = sparse_environment({} if environment is None else environment)
    allowed = set(old_offsets(k, d)) - {-1, 0, 1}
    require(set(environment) <= allowed, (k, d, environment, allowed))
    return environment


def split_initial(D: str) -> tuple[str, str, str]:
    """Return R,A,T=RA for D=(1A0)R."""
    dyck_coordinates(D)
    components = dyck_components(D)
    require(bool(components), D)
    A = components[0][1:-1]
    R = "".join(components[1:])
    return R, A, R + A


def single_block_initial_form(k: int, d: int, D: str, environment=None) -> tuple[int, tuple]:
    """H_E(D,1), using only the single block T=RA at offset -1."""
    environment = validate_initial_arguments(k, d, D, environment)
    _, A, T = split_initial(D)
    base = dict(environment)
    base[-1] = T
    u, vector = weight_form(k, d, base)
    return u - 1 - len(dyck_components(A)), vector


def initial_coordinate_form(k: int, d: int, D: str, environment=None) -> tuple[int, tuple]:
    """The same initial law through tau_d and explicit environment crosses."""
    environment = validate_initial_arguments(k, d, D, environment)
    _, A, T = split_initial(D)
    u0, v0 = weight_form(k, d, environment)
    constant = u0 + statistics(T)["U"] - 1 - len(dyck_components(A))
    coordinates = dyck_coordinates(T)
    for t in coordinates:
        if t < d:
            constant += 2 * d + 1 - 2 * t
        elif t == d:
            constant += 1
    for offset, block in environment.items():
        for value in dyck_coordinates(block):
            x = abs(offset) + value
            for t in coordinates:
                if offset < -1:
                    constant += int(t == x - 1) + int(t == x - 2)
                elif offset > 1:
                    constant += int(t == x - 1) + int(t == x)
    vector = vector_counter(v0)
    vector.update(vector_counter(reachable_external_targets(k, (-1,), (T,), d)))
    return constant, canonical_vector(vector)


def marked_zero_cut_word(T: str, j: int) -> str:
    """The inverse of D=(1A0)R |-> (T=RA,j=c(R))."""
    dyck_coordinates(T)
    components = dyck_components(T)
    require(type(j) is int and 0 <= j <= len(components), (T, j))
    R = "".join(components[:j])
    A = "".join(components[j:])
    return "1" + A + "0" + R


def add_linear_forms(left: tuple[int, tuple], right: tuple[int, tuple]) -> tuple[int, tuple]:
    vector = vector_counter(left[1])
    vector.update(vector_counter(right[1]))
    return left[0] + right[0], canonical_vector(vector)


def zero_cut_prefix_form(k: int, d: int, T: str, j: int, r: int,
                         environment=None) -> tuple[str, tuple[int, tuple]]:
    """Return D and z_r=z_1(T,j) product_(u<r) J_E(P_u)."""
    D = marked_zero_cut_word(T, j)
    environment = validate_initial_arguments(k, d, D, environment)
    components = dyck_components(T)
    require(1 <= r <= j + 1, (T, j, r))
    z = single_block_initial_form(k, d, D, environment)
    for B in components[:r - 1]:
        z = add_linear_forms(z, coordinate_jump_form(k, d, B, environment))
    return D, z


def zero_cut_orbit_forms(k: int, d: int, T: str, j: int,
                         environment=None) -> tuple[str, list[tuple[int, tuple]]]:
    D = marked_zero_cut_word(T, j)
    z = [zero_cut_prefix_form(k, d, T, j, r, environment)[1]
         for r in range(1, j + 2)]
    return D, z


def suffix_separated_residual_form(k: int, d: int, R: str, A: str,
                                   environment=None) -> collections.Counter:
    """Residual using w_-1(RA) and prefix jumps, never direct orbit states."""
    dyck_coordinates(R)
    dyck_coordinates(A)
    T = R + A
    j = len(dyck_components(R))
    _, z = zero_cut_orbit_forms(k, d, T, j, environment)
    return direct_orbit_residual(z)


def initial_weight_regression() -> dict:
    rows = []
    total = 0
    for k in (2, 3, 4):
        for d in range(1, 2 * k + 1):
            count = 0
            for n in (1, 2, 3):
                for D in dyck_words(n):
                    for template in ENVIRONMENT_TEMPLATES:
                        environment = filtered_environment(k, d, template)
                        actual = orbit_H_form(k, d, D, 1, environment)
                        compact = single_block_initial_form(k, d, D, environment)
                        explicit = initial_coordinate_form(k, d, D, environment)
                        require(actual == compact == explicit,
                                (k, d, D, environment, actual, compact, explicit))
                        count += 1
                        total += 1
            rows.append({"k": k, "d": d, "initial_weight_matches": count})
    return {
        "dyck_semicounts": [1, 2, 3],
        "environment_template_count": len(ENVIRONMENT_TEMPLATES),
        "rows": rows,
        "direct_compact_and_tau_coordinate_matches": total,
        "failures": 0,
        "finite_evidence_not_proof": True,
    }


def larger_initial_weight_regression() -> dict:
    interiors = ("", "10", "1100", "1010", "111000", "110100",
                 "11110000", "1111100000", "10101010", "11001100")
    words_to_check = tuple("1" + A + "0" for A in interiors) + (
        "10101010", "11001010", "1010110010")
    rows = []
    total = 0
    for k in (5, 6):
        for d in sorted({1, k - 1, k, k + 1, 2 * k}):
            count = 0
            for D in words_to_check:
                dyck_coordinates(D)
                for template in (
                    {-2: "1010", 2: "1100"},
                    {-5: "10", -3: "1100", -2: "1010", 2: "10", 4: "1010"},
                ):
                    environment = filtered_environment(k, d, template)
                    actual = orbit_H_form(k, d, D, 1, environment)
                    compact = single_block_initial_form(k, d, D, environment)
                    explicit = initial_coordinate_form(k, d, D, environment)
                    require(actual == compact == explicit,
                            (k, d, D, environment, actual, compact, explicit))
                    count += 1
                    total += 1
            rows.append({"k": k, "d": d, "initial_weight_matches": count})
    return {
        "maximum_dyck_semicount": 6,
        "rows": rows,
        "direct_compact_and_tau_coordinate_matches": total,
        "failures": 0,
        "finite_evidence_not_proof": True,
    }


def zero_cut_bijection_regression() -> dict:
    total = 0
    maximum_components = 0
    for n in range(0, 6):
        for T in dyck_words(n):
            components = dyck_components(T)
            maximum_components = max(maximum_components, len(components))
            for j in range(len(components) + 1):
                D = marked_zero_cut_word(T, j)
                R, A, reconstructed_T = split_initial(D)
                reconstructed_j = len(dyck_components(D)) - 1
                require((reconstructed_T, reconstructed_j) == (T, j),
                        (T, j, D, reconstructed_T, reconstructed_j))
                require(len(dyck_components(D)) == j + 1, (T, j, D))
                require(len(dyck_components(A)) == len(components) - j, (T, j, D))
                require(R == "".join(components[:j]), (T, j, D, R))
                total += 1
    return {
        "T_semicounts": [0, 1, 2, 3, 4, 5],
        "marked_zero_cut_pairs_checked": total,
        "maximum_T_primitive_components": maximum_components,
        "round_trip_failures": 0,
        "finite_evidence_not_proof": True,
    }


def zero_cut_orbit_regression() -> dict:
    orbit_count = state_count = residual_count = 0
    maximum_states = 0
    mixed = {-4: "10", -2: "1010", 2: "1100", 3: "10"}
    for k, d in ((2, 1), (2, 4), (3, 2), (3, 6), (4, 3)):
        for n in range(0, 4):
            for T in dyck_words(n):
                components = dyck_components(T)
                for environment_template in ({}, mixed):
                    environment = filtered_environment(k, d, environment_template)
                    for j in range(len(components) + 1):
                        D, predicted_z = zero_cut_orbit_forms(k, d, T, j, environment)
                        direct_z = [orbit_H_form(k, d, D, r, environment)
                                    for r in range(1, j + 2)]
                        require(predicted_z == direct_z,
                                (k, d, T, j, environment, predicted_z, direct_z))
                        state_count += j + 1
                        maximum_states = max(maximum_states, j + 1)
                        predicted_residual = direct_orbit_residual(predicted_z)
                        direct_residual = direct_orbit_residual(direct_z)
                        by_parts = summation_by_parts_orbit_residual(predicted_z)
                        require(predicted_residual == direct_residual == by_parts,
                                (k, d, T, j, environment,
                                 predicted_residual, direct_residual, by_parts))
                        R, A, reconstructed_T = split_initial(D)
                        separated = suffix_separated_residual_form(k, d, R, A, environment)
                        require(separated == direct_residual,
                                (k, d, R, A, environment, separated, direct_residual))
                        require(reconstructed_T == T, (T, D, reconstructed_T))
                        orbit_count += 1
                        residual_count += 1
    return {
        "k_depth_pairs": [[2, 1], [2, 4], [3, 2], [3, 6], [4, 3]],
        "T_semicounts": [0, 1, 2, 3],
        "marked_orbits_checked": orbit_count,
        "prefix_state_weight_matches": state_count,
        "full_residual_and_summation_by_parts_matches": residual_count,
        "maximum_orbit_states": maximum_states,
        "failures": 0,
        "finite_evidence_not_proof": True,
    }


def naive_rotation_obstructions() -> dict:
    rows = []
    for D in ("110010", "101100"):
        k, d, r = 2, 4, 2
        components = dyck_components(D)
        rotated = "".join(components[r - 1:] + components[:r - 1])
        actual = orbit_H_form(k, d, D, r, {})
        naive = single_block_initial_form(k, d, rotated, {})
        require(actual != naive, (D, rotated, actual, naive))
        rows.append({
            "k": k, "d": d, "D": D, "r": r,
            "cyclically_rotated_D": rotated,
            "actual_H": [actual[0], [list(entry) for entry in actual[1]]],
            "naive_rotated_initial_H": [naive[0], [list(entry) for entry in naive[1]]],
            "equal": False,
        })
    return {
        "rows": rows,
        "naive_cyclic_rotation_initial_formula_valid": False,
        "route_negation_scope": "Only direct reuse of the r=1 formula after cyclic component rotation is rejected; corrected rotation laws are not excluded.",
    }


def scalar_suffix_obstruction() -> dict:
    k, d, A = 6, 12, "10"
    prefixes = ("1110100010", "1101011000")
    rows = []
    for R in prefixes:
        T = R + A
        cross = sum(x - y in (0, 1)
                    for x in dyck_coordinates(R) for y in dyck_coordinates(A))
        weight = weight_form(k, d, {-1: T})
        rows.append({
            "R": R,
            "semilength": len(R) // 2,
            "area": sum(value - 1 for value in dyck_coordinates(R)),
            "U": statistics(R)["U"],
            "common_suffix_A": A,
            "concatenation_cross_kappa": cross,
            "single_block_weight_at_k6_d12": [weight[0], [list(entry) for entry in weight[1]]],
        })
    scalars = {(row["semilength"], row["area"], row["U"]) for row in rows}
    require(len(scalars) == 1, rows)
    require(rows[0]["concatenation_cross_kappa"] == 3, rows)
    require(rows[1]["concatenation_cross_kappa"] == 4, rows)
    require(rows[0]["single_block_weight_at_k6_d12"][0] == -10, rows)
    require(rows[1]["single_block_weight_at_k6_d12"][0] == -9, rows)
    return {
        "rows": rows,
        "same_n_area_U": True,
        "cross_and_single_block_weight_differ": True,
        "n_area_U_scalar_suffix_reduction_sufficient": False,
        "minimum_extra_information": "At least coordinate multiplicities/profile data are required; no finite scalar sufficient state is claimed.",
    }


def build_analysis() -> dict:
    initial = initial_weight_regression()
    larger = larger_initial_weight_regression()
    bijection = zero_cut_bijection_regression()
    orbit = zero_cut_orbit_regression()
    rotations = naive_rotation_obstructions()
    obstruction = scalar_suffix_obstruction()
    return {
        "metadata": {
            "witness_kind": "oblomkov-raney-orbit-initial-zerocut-round238-v1",
            "round": ROUND,
            "section": SECTION,
            "date": "2026-12-12",
            "title": "Single-block initial weights and marked zero-cut orbit factorization",
            "construction_reads_target_coefficients": False,
            "target_file_read": False,
            "saved_target_compared": False,
            "solver_used": False,
            "external_symbolic_package_used_in_certificate": False,
            "old_formal_witnesses_modified": False,
            "round237_code_modified": False,
            "round237_proof_text_erratum_recorded": True,
            "github_uploaded": False,
            "update_package_created": False,
            "full_repository_tests_run": False,
            "next_round_started": False,
            "natural_area_partner_constructed": False,
            "original_problem_solved": False,
            "general_marginal_theorem_proved": False,
            "U_depth_recurrence_proved": False,
            "general_q_Raney_identities_proved": False,
            "initial_single_block_weight_law_proved": True,
            "marked_zero_cut_prefix_factorization_proved": True,
            "suffix_generating_function_closed": False,
            "arbitrary_k_kernel_formula_proved": False,
            "general_marked_return_polynomial_equality_proved": False,
            "arbitrary_k_inclusion_minimality_proved": False,
        },
        "arbitrary_order_results_within_proved_scope": {
            "single_block_initial_law": "For every k>=2, d>=1, nonempty Dyck D=(1A0)R and old-window environment E, z_1=x^(-1-c(A))*w_(-1,E)(RA), where w is the normalized single-configuration weight and its signed external linear form.",
            "tau_coordinate_law": "tau_d(t)=2d+1-2t for t<d, tau_d(d)=1, and tau_d(t)=0 for t>d. The explicit initial constant is u_0+U(T)+sum_(t in b(T))tau_d(t)+K_E(T)-1-c(A), T=RA; the external vector is additive.",
            "environment_crosses": "For x=|o|+v with v in b(E_o), K_E(T) adds N_(x-1)(T)+N_(x-2)(T) for o<-1 and N_(x-1)(T)+N_x(T) for o>1. Existing-side and reachable-lower-bound filters remain in force.",
            "zero_cut_bijection": "If T=P_1...P_c and 0<=j<=c, then D=(1P_(j+1)...P_c 0)P_1...P_j satisfies D<->(T,j), c(D)=j+1 and c(A)=c(T)-j.",
            "prefix_factorization": "For 1<=r<=j+1, z_r(T,j)=z_1(T,j) product_(u=1)^(r-1)J_E(P_u). The full residual is therefore computed from the single-block initial weight and jumps of P_1,...,P_j only.",
            "suffix_separation": "Summing over R,A leaves the exact factor x^(-1-c(A)) w_(-1,E)(RA) multiplied by the prefix-only residual factor. This is an exact generating-function reduction, not a closed suffix sum or a telescoping proof.",
            "proof_location": "文档/定理/OblomkovRaney轨道初值与零切口分解.md, Theorems 244.1--244.3",
            "not_proved": "No closed all-component-sequence sum, arbitrary-k kernel formula, general marked-polynomial identity, Q_(m,d)+Q_(m,d+1) relation, four-branch recurrence, general marginal, or original-problem solution is claimed.",
        },
        "initial_weight_regression": initial,
        "larger_initial_weight_regression": larger,
        "zero_cut_bijection_regression": bijection,
        "zero_cut_orbit_regression": orbit,
        "naive_rotation_obstructions": rotations,
        "scalar_suffix_obstruction": obstruction,
        "evidence_summary": {
            "systematic_initial_weight_matches": initial["direct_compact_and_tau_coordinate_matches"],
            "larger_initial_weight_matches": larger["direct_compact_and_tau_coordinate_matches"],
            "marked_zero_cut_round_trips": bijection["marked_zero_cut_pairs_checked"],
            "prefix_state_weight_matches": orbit["prefix_state_weight_matches"],
            "full_residual_polynomial_matches": orbit["full_residual_and_summation_by_parts_matches"],
            "explicit_naive_rotation_counterexamples": len(rotations["rows"]),
            "explicit_scalar_suffix_counterexample_pairs": 1,
            "all_finite_checks_passed": True,
            "finite_computation_is_not_arbitrary_k_proof": True,
        },
        "scope_boundary": "The arbitrary-order theorem closes the initial weight as a single-block configuration weight and factorizes each marked orbit over its zero-cut prefix. It does not close the suffix Dyck-concatenation generating function. The cross kernel kappa(R,A) depends on coordinate profiles, and the exhibited pair proves that semilength, area and U alone are insufficient. Naive cyclic rotation is separately rejected. Round 236's six central cycles plus two cross repairs remain distinct; no unified eight-pair mechanism is claimed. No package, upload, full-repository test run, or round 239 is claimed.",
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
