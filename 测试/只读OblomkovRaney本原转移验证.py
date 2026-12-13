"""Independent standard-library verifier for round 239; no project imports.

Primitive transfer and double-context suffix recursion.

The arbitrary-order results are the primitive transfer law, the same-block
orbit product law, normalized partial/full prefix transport, and a
context-indexed first-return q-difference system. They do not close the suffix
sum, telescope every discrete derivative, or prove the arbitrary-k kernel
formula. Exact integer coordinates and signed external linear forms are used;
finite regressions and explicit obstructions remain separate. No saved target
coefficients, solver, or external symbolic package is used.
"""
from __future__ import annotations

import argparse
import collections
from functools import lru_cache
import itertools
import json
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[1]
DEFAULT_WITNESS = ROOT / "见证" / "运输" / "oblomkov-raney-primitive-transfer.json"
ROUND = 239
SECTION = 245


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



# ---------------------------------------------------------------------------
# Round 239: primitive transfer and context-indexed generating functions.


def shift_linear_form(form: tuple[int, tuple], constant: int) -> tuple[int, tuple]:
    return form[0] + constant, form[1]


def negate_linear_form(form: tuple[int, tuple]) -> tuple[int, tuple]:
    vector = collections.Counter()
    vector.subtract(vector_counter(form[1]))
    return -form[0], canonical_vector(vector)


def sum_linear_forms(forms) -> tuple[int, tuple]:
    answer = (0, ())
    for form in forms:
        answer = add_linear_forms(answer, form)
    return answer


def component_count(word: str) -> int:
    return len(dyck_components(word))


def weight_at_minus_one(k: int, d: int, T: str, environment=None) -> tuple[int, tuple]:
    require(type(k) is int and k >= 2 and type(d) is int and d >= 1, (k, d))
    dyck_coordinates(T)
    environment = sparse_environment({} if environment is None else environment)
    allowed = set(old_offsets(k, d)) - {-1, 0, 1}
    require(set(environment) <= allowed, (k, d, environment, allowed))
    base = dict(environment)
    base[-1] = T
    return weight_form(k, d, base)


def normalized_weight_form(k: int, d: int, T: str, environment=None) -> tuple[int, tuple]:
    """omega_(-1,E)(T)=x^(-(2d-1)|T|) w_(-1,E)(T)."""
    form = weight_at_minus_one(k, d, T, environment)
    return shift_linear_form(form, -(2 * d - 1) * (len(T) // 2))


def primitive_transfer_forms(k: int, d: int, P: str, Y: str, environment=None):
    """Return the two sides of J_E(P) w(PY)=x^(2d-1+c(Y)-c(X))w(YX)."""
    environment = validate_jump_arguments(k, d, P, {} if environment is None else environment)
    dyck_coordinates(Y)
    X = P[1:-1]
    jump = coordinate_jump_form(k, d, P, environment)
    left = add_linear_forms(jump, weight_at_minus_one(k, d, P + Y, environment))
    right = shift_linear_form(weight_at_minus_one(k, d, Y + X, environment),
                              2 * d - 1 + component_count(Y) - component_count(X))
    return left, right


def normalized_primitive_transfer_forms(k: int, d: int, P: str, Y: str,
                                        environment=None):
    environment = validate_jump_arguments(k, d, P, {} if environment is None else environment)
    dyck_coordinates(Y)
    X = P[1:-1]
    jump = coordinate_jump_form(k, d, P, environment)
    left = add_linear_forms(jump, normalized_weight_form(k, d, P + Y, environment))
    right = shift_linear_form(normalized_weight_form(k, d, Y + X, environment),
                              component_count(Y) - component_count(X))
    return left, right


def same_block_orbit_forms(k: int, d: int, D: str, environment=None):
    """z_r=x^(-2d-j)w(D) product_(u=0)^(r-1)J(B_u), j=c(D)-1."""
    environment = validate_initial_arguments(k, d, D, {} if environment is None else environment)
    components = dyck_components(D)
    j = len(components) - 1
    weight = weight_at_minus_one(k, d, D, environment)
    answer = []
    for r in range(1, len(components) + 1):
        jumps = [coordinate_jump_form(k, d, B, environment) for B in components[:r]]
        form = sum_linear_forms([weight] + jumps)
        answer.append(shift_linear_form(form, -2 * d - j))
    return answer


def prefix_transport_alpha(components: tuple[str, ...], p: int) -> int:
    """alpha_p=pj-p(p+1)/2+sum_(i=1)^p(p-i-1)c(Q_i)."""
    j = len(components)
    require(type(p) is int and 0 <= p <= j, (components, p))
    interiors = [B[1:-1] for B in components[:p]]
    # Zero-based Python index i corresponds to mathematical index i+1.
    correction = sum((p - i - 2) * component_count(Q)
                     for i, Q in enumerate(interiors))
    return p * j - p * (p + 1) // 2 + correction


def partial_prefix_transport_forms(k: int, d: int, R: str, A: str, p: int,
                                   environment=None):
    """The two sides of the corrected per-A partial prefix transport law."""
    dyck_coordinates(R)
    dyck_coordinates(A)
    environment = sparse_environment({} if environment is None else environment)
    components = dyck_components(R)
    j = len(components)
    require(type(p) is int and 0 <= p <= j, (R, p))
    jumps = [coordinate_jump_form(k, d, B, environment) for B in components[:p]]
    left = sum_linear_forms(jumps + [normalized_weight_form(k, d, R + A, environment)])
    remaining = "".join(components[p:])
    interiors = "".join(B[1:-1] for B in components[:p])
    exponent = prefix_transport_alpha(components, p) + p * component_count(A)
    right = shift_linear_form(
        normalized_weight_form(k, d, remaining + A + interiors, environment), exponent)
    return left, right


def context_series_truncated(k: int, d: int, Y: str, X: str, environment,
                             maximum_A_semicount: int) -> collections.Counter:
    """Coefficients of S-hat(Y,X;u,z) through the specified u-degree.

    A key is (u_exponent,z_exponent,x_exponent,external_vector). Every value is
    an integer coefficient. This is a finite direct check, not a closed form.
    """
    require(type(maximum_A_semicount) is int and maximum_A_semicount >= 0,
            maximum_A_semicount)
    dyck_coordinates(Y)
    dyck_coordinates(X)
    answer = collections.Counter()
    for n in range(maximum_A_semicount + 1):
        for A in dyck_words(n):
            form = normalized_weight_form(k, d, Y + A + X, environment)
            answer[(n, component_count(A), form[0], form[1])] += 1
    return clean(answer)


def primitive_context_recursion_truncated(k: int, d: int, P: str, Y: str, X: str,
                                          environment, maximum_A_semicount: int):
    """Check J*S-hat(PY,X;u,z)=prefactor*S-hat(Y,XQ;u,xz)."""
    environment = validate_jump_arguments(k, d, P, {} if environment is None else environment)
    dyck_coordinates(Y)
    dyck_coordinates(X)
    Q = P[1:-1]
    jump = coordinate_jump_form(k, d, P, environment)
    direct = context_series_truncated(k, d, P + Y, X, environment, maximum_A_semicount)
    transported = context_series_truncated(k, d, Y, X + Q, environment,
                                           maximum_A_semicount)
    left = collections.Counter()
    for (u, z, constant, vector), coefficient in direct.items():
        form = add_linear_forms(jump, (constant, vector))
        left[(u, z, form[0], form[1])] += coefficient
    right = collections.Counter()
    prefactor = (component_count(Y) + component_count(X) - component_count(Q))
    for (u, z, constant, vector), coefficient in transported.items():
        # z -> xz contributes x^c(A), i.e. x^z_exponent.
        right[(u, z, prefactor + z + constant, vector)] += coefficient
    return clean(left), clean(right)


def prefix_transport_series_truncated(k: int, d: int, R: str, p: int,
                                      environment, maximum_A_semicount: int):
    """Finite (u,z)-coefficient check of partial/full prefix transport."""
    dyck_coordinates(R)
    environment = sparse_environment({} if environment is None else environment)
    components = dyck_components(R)
    require(type(p) is int and 0 <= p <= len(components), (R, p))
    direct = context_series_truncated(k, d, R, "", environment, maximum_A_semicount)
    remaining = "".join(components[p:])
    interiors = "".join(B[1:-1] for B in components[:p])
    transported = context_series_truncated(k, d, remaining, interiors, environment,
                                           maximum_A_semicount)
    product = sum_linear_forms(coordinate_jump_form(k, d, B, environment)
                               for B in components[:p])
    alpha = prefix_transport_alpha(components, p)
    left = collections.Counter()
    for (u, z, constant, vector), coefficient in direct.items():
        form = add_linear_forms(product, (constant, vector))
        left[(u, z, form[0], form[1])] += coefficient
    right = collections.Counter()
    for (u, z, constant, vector), coefficient in transported.items():
        right[(u, z, alpha + p * z + constant, vector)] += coefficient
    return clean(left), clean(right)


def first_return_series_truncated(k: int, d: int, X: str, environment,
                                  maximum_A_semicount: int) -> collections.Counter:
    """Right side of the context-indexed first-return q-difference system."""
    require(type(maximum_A_semicount) is int and maximum_A_semicount >= 0,
            maximum_A_semicount)
    dyck_coordinates(X)
    answer = collections.Counter()
    empty = normalized_weight_form(k, d, X, environment)
    answer[(0, 0, empty[0], empty[1])] += 1
    # Nonempty A=(1Q0)Y. The loops enumerate Q,Y independently rather than
    # reading the direct series, so equality also checks the first-return map.
    for q_semicount in range(maximum_A_semicount):
        for Q in dyck_words(q_semicount):
            P = "1" + Q + "0"
            jump = coordinate_jump_form(k, d, P, environment)
            for y_semicount in range(maximum_A_semicount - q_semicount):
                for Y in dyck_words(y_semicount):
                    form = sum_linear_forms([
                        negate_linear_form(jump),
                        normalized_weight_form(k, d, Y + X + Q, environment),
                    ])
                    constant = (component_count(X) - component_count(Q)
                                + component_count(Y) + form[0])
                    key = (1 + q_semicount + y_semicount,
                           1 + component_count(Y), constant, form[1])
                    answer[key] += 1
    return clean(answer)


def json_form(form: tuple[int, tuple]) -> list:
    return [form[0], [list(entry) for entry in form[1]]]


def primitive_transfer_regression() -> dict:
    rows = []
    total = 0
    for k in (2, 3, 4):
        k_count = 0
        for d in range(1, 2 * k + 1):
            for n in (1, 2, 3):
                for P in primitive_words(n):
                    for y_size in range(3):
                        for Y in dyck_words(y_size):
                            for template in ENVIRONMENT_TEMPLATES:
                                environment = filtered_environment(k, d, template)
                                left, right = primitive_transfer_forms(
                                    k, d, P, Y, environment)
                                require(left == right, (k, d, P, Y, environment, left, right))
                                normalized = normalized_primitive_transfer_forms(
                                    k, d, P, Y, environment)
                                require(normalized[0] == normalized[1],
                                        (k, d, P, Y, environment, normalized))
                                k_count += 1
                                total += 1
        rows.append({"k": k, "depths": list(range(1, 2 * k + 1)),
                     "transfer_cases": k_count})
    return {
        "primitive_semicounts": [1, 2, 3],
        "Y_semicounts": [0, 1, 2],
        "environment_template_count": len(ENVIRONMENT_TEMPLATES),
        "rows": rows,
        "direct_and_normalized_transfer_matches": total,
        "identity_checks_per_case": 2,
        "failures": 0,
        "finite_evidence_not_proof": True,
    }


def larger_primitive_transfer_regression() -> dict:
    rows = []
    total = 0
    for k in (5, 6):
        for d in sorted({1, k - 1, k, k + 1, 2 * k}):
            count = 0
            for n in range(1, 5):
                for P in primitive_words(n):
                    for y_size in range(4):
                        for Y in dyck_words(y_size):
                            for template in (
                                {},
                                {-5: "10", -2: "1010", 2: "1100", 4: "10"},
                            ):
                                environment = filtered_environment(k, d, template)
                                left, right = primitive_transfer_forms(
                                    k, d, P, Y, environment)
                                require(left == right, (k, d, P, Y, environment, left, right))
                                count += 1
                                total += 1
            rows.append({"k": k, "d": d, "transfer_cases": count})
    return {
        "primitive_semicounts": [1, 2, 3, 4],
        "Y_semicounts": [0, 1, 2, 3],
        "rows": rows,
        "direct_transfer_matches": total,
        "failures": 0,
        "finite_evidence_not_proof": True,
    }


def same_block_orbit_regression() -> dict:
    orbit_count = state_count = residual_count = 0
    for k, d in ((2, 1), (2, 4), (3, 2), (3, 6), (4, 3)):
        for n in range(1, 5):
            for D in dyck_words(n):
                for template in ({}, {-4: "10", -2: "1010", 2: "1100", 3: "10"}):
                    environment = filtered_environment(k, d, template)
                    components = dyck_components(D)
                    direct = [orbit_H_form(k, d, D, r, environment)
                              for r in range(1, len(components) + 1)]
                    predicted = same_block_orbit_forms(k, d, D, environment)
                    require(predicted == direct, (k, d, D, environment, predicted, direct))
                    old_initial = single_block_initial_form(k, d, D, environment)
                    require(predicted[0] == old_initial,
                            (k, d, D, environment, predicted[0], old_initial))
                    require(direct_orbit_residual(predicted) == direct_orbit_residual(direct),
                            (k, d, D, environment))
                    orbit_count += 1
                    state_count += len(components)
                    residual_count += 1
    return {
        "k_depth_pairs": [[2, 1], [2, 4], [3, 2], [3, 6], [4, 3]],
        "D_semicounts": [1, 2, 3, 4],
        "same_block_orbits_checked": orbit_count,
        "same_block_initial_matches": orbit_count,
        "same_block_state_weight_matches": state_count,
        "full_residual_matches": residual_count,
        "failures": 0,
        "finite_evidence_not_proof": True,
    }


def prefix_transport_regression() -> dict:
    prefix_cases = partial_terms = full_cases = 0
    old_valid = old_invalid = 0
    counterexample = None
    for R in [word for n in range(4) for word in dyck_words(n)]:
        components = dyck_components(R)
        j = len(components)
        for A in [word for n in range(3) for word in dyck_words(n)]:
            for k, d, template in (
                (2, 1, {}),
                (2, 4, {}),
                (3, 6, {-2: "1010", 2: "1100"}),
                (4, 3, {}),
            ):
                environment = filtered_environment(k, d, template)
                for p in range(j + 1):
                    left, right = partial_prefix_transport_forms(
                        k, d, R, A, p, environment)
                    require(left == right, (k, d, R, A, p, environment, left, right))
                    partial_terms += 1
                prefix_cases += 1
                left, right = partial_prefix_transport_forms(k, d, R, A, j, environment)
                corrected = prefix_transport_alpha(components, j) + j * component_count(A)
                old = (j * (j - 1) // 2
                       + sum((i - 1) * component_count(B[1:-1])
                             for i, B in enumerate(components))
                       + j * component_count(A))
                unshifted_right = shift_linear_form(right, -corrected)
                if left == shift_linear_form(unshifted_right, old):
                    old_valid += 1
                else:
                    old_invalid += 1
                    if counterexample is None:
                        counterexample = {
                            "k": k, "d": d, "R": R, "A": A,
                            "old_exponent": old, "corrected_exponent": corrected,
                            "left": json_form(left),
                            "unshifted_right": json_form(unshifted_right),
                        }
                full_cases += 1
    require(old_invalid > 0 and counterexample is not None, "missing old-exponent obstruction")
    return {
        "R_semicounts": [0, 1, 2, 3],
        "A_semicounts": [0, 1, 2],
        "prefix_cases": prefix_cases,
        "partial_transport_matches_including_every_cut": partial_terms,
        "full_transport_cases": full_cases,
        "rejected_old_exponent_accidental_matches": old_valid,
        "rejected_old_exponent_failures": old_invalid,
        "first_old_exponent_failure": counterexample,
        "corrected_formula_failures": 0,
        "finite_evidence_not_proof": True,
    }


def transport_series_regression() -> dict:
    context_systems = context_terms = 0
    prefix_systems = prefix_terms = 0
    for k, d, template in (
        (2, 1, {}),
        (2, 4, {}),
        (3, 6, {-2: "1010", 2: "1100"}),
    ):
        environment = filtered_environment(k, d, template)
        for n in (1, 2, 3):
            for P in primitive_words(n):
                for Y in ("", "10"):
                    for X in ("", "10", "1100"):
                        left, right = primitive_context_recursion_truncated(
                            k, d, P, Y, X, environment, 3)
                        require(left == right, (k, d, P, Y, X, environment, left, right))
                        context_systems += 1
                        context_terms += sum(left.values())
        for r_size in range(4):
            for R in dyck_words(r_size):
                for p in range(component_count(R) + 1):
                    left, right = prefix_transport_series_truncated(
                        k, d, R, p, environment, 2)
                    require(left == right, (k, d, R, p, environment, left, right))
                    prefix_systems += 1
                    prefix_terms += sum(left.values())
    return {
        "maximum_A_semicount_for_primitive_context_recursion": 3,
        "maximum_A_semicount_for_prefix_transport": 2,
        "primitive_double_context_system_matches": context_systems,
        "primitive_double_context_coefficient_terms": context_terms,
        "partial_and_full_prefix_series_matches": prefix_systems,
        "prefix_series_coefficient_terms": prefix_terms,
        "u_z_degrees_and_q_shifts_checked": True,
        "failures": 0,
        "finite_evidence_not_proof": True,
    }


def first_return_regression() -> dict:
    systems = direct_terms = nonempty_rhs_terms = 0
    for k, d, template in (
        (2, 1, {}),
        (2, 4, {-2: "10", 2: "10"}),
        (3, 6, {-2: "1010", 2: "1100"}),
    ):
        environment = filtered_environment(k, d, template)
        for X in ("", "10", "1100", "1010", "101010"):
            direct = context_series_truncated(k, d, "", X, environment, 3)
            rhs = first_return_series_truncated(k, d, X, environment, 3)
            require(direct == rhs, (k, d, X, environment, direct - rhs, rhs - direct))
            systems += 1
            direct_terms += sum(direct.values())
            nonempty_rhs_terms += sum(value for key, value in rhs.items() if key[0] > 0)
    return {
        "right_contexts": ["", "10", "1100", "1010", "101010"],
        "maximum_A_semicount": 3,
        "first_return_system_matches": systems,
        "direct_coefficient_terms": direct_terms,
        "nonempty_first_return_terms": nonempty_rhs_terms,
        "new_right_contexts_XQ_are_not_collapsed": True,
        "failures": 0,
        "finite_evidence_not_proof": True,
    }


def polynomial_rows(polynomial: collections.Counter) -> list:
    rows = []
    for (constant, vector), coefficient in sorted(polynomial.items(), key=lambda row: repr(row[0])):
        if coefficient:
            rows.append({"constant": constant,
                         "external_vector": [list(entry) for entry in vector],
                         "coefficient": coefficient})
    return rows


def residual_factor_obstruction() -> dict:
    """A one-prefix-component example: full transport is not residual telescoping."""
    k, d, R = 2, 4, "1100"
    components = dyck_components(R)
    require(len(components) == 1, components)
    jump = coordinate_jump_form(k, d, components[0], {})
    require(jump == (1, (("L", 4, -1), ("R", 3, -1))), jump)
    residual = direct_orbit_residual([(0, ()), jump])
    require(residual, residual)
    return {
        "k": k, "d": d, "R": R, "j": 1,
        "J_E_of_unique_component": json_form(jump),
        "prefix_products": {"Pi_0": [0, []], "Pi_1": json_form(jump)},
        "orbit_residual_factor": "F_R=x^2*(J_E(1100)-1)",
        "full_residual_terms": polynomial_rows(residual),
        "general_common_factor_claim": "F_R is divisible by the full prefix product Pi_j in the polynomial ring",
        "general_common_factor_claim_valid": False,
        "reason": "Here Pi_1=J and F_R=x^2*(J-1). Every term of J has x-degree 1, whereas J-1 has the nonzero x-degree-0 term -1; no polynomial multiplier by J can produce that term. Formal Laurent division is still possible but leaves J^(-1), not a closed residual.",
        "scope": "This refutes factoring out the full prefix product as a general polynomial telescoping step. It does not prove that every richer context-indexed summation method is impossible.",
    }


def build_analysis() -> dict:
    transfer = primitive_transfer_regression()
    larger = larger_primitive_transfer_regression()
    orbit = same_block_orbit_regression()
    prefix = prefix_transport_regression()
    series = transport_series_regression()
    first_return = first_return_regression()
    obstruction = residual_factor_obstruction()
    return {
        "metadata": {
            "witness_kind": "oblomkov-raney-primitive-transfer-round239-v1",
            "round": ROUND,
            "section": SECTION,
            "date": "2026-12-12",
            "title": "Primitive transfer, double-context suffix recursion, and the residual telescoping obstruction",
            "construction_reads_target_coefficients": False,
            "target_file_read": False,
            "saved_target_compared": False,
            "solver_used": False,
            "external_symbolic_package_used_in_certificate": False,
            "old_formal_witnesses_modified": False,
            "round236_237_238_code_modified": False,
            "github_uploaded": False,
            "update_package_created": False,
            "full_repository_tests_run": False,
            "next_round_started": False,
            "natural_area_partner_constructed": False,
            "original_problem_solved": False,
            "general_marginal_theorem_proved": False,
            "U_depth_recurrence_proved": False,
            "general_q_Raney_identities_proved": False,
            "primitive_transfer_law_proved": True,
            "same_block_orbit_product_law_proved": True,
            "normalized_double_context_recursion_proved": True,
            "corrected_partial_and_full_prefix_transport_proved": True,
            "context_indexed_first_return_q_system_derived": True,
            "suffix_generating_function_closed": False,
            "all_component_discrete_derivative_sum_closed": False,
            "residual_telescoping_proved": False,
            "arbitrary_k_kernel_formula_proved": False,
            "general_marked_return_polynomial_equality_proved": False,
            "arbitrary_k_inclusion_minimality_proved": False,
        },
        "arbitrary_order_results_within_proved_scope": {
            "primitive_transfer": "For every k>=2, d>=1, primitive P=1X0, Dyck Y and old-window environment E, J_E(P)w_(-1,E)(PY)=x^(2d-1+c(Y)-c(X))w_(-1,E)(YX), including the signed external linear form.",
            "normalized_transfer": "With omega(T)=x^(-(2d-1)|T|)w(T), the same law is J_E(P)omega(PY)=x^(c(Y)-c(X))omega(YX).",
            "same_block_orbit": "If D=B_0...B_j has j+1 primitive components, then z_r=x^(-2d-j)w_(-1,E)(D) product_(u=0)^(r-1)J_E(B_u) for 1<=r<=j+1.",
            "double_context_recursion": "For S-hat(Y,X;u,z)=sum_A u^|A|z^c(A)omega(YAX) and P=1Q0, J_E(P)S-hat(PY,X;u,z)=x^(c(Y)+c(X)-c(Q))S-hat(Y,XQ;u,xz).",
            "partial_prefix_transport": "For R=B_1...B_j, B_i=1Q_i0 and Pi_p=product_(i<=p)J_E(B_i), Pi_p omega(RA)=x^(alpha_p+p c(A))omega(B_(p+1)...B_j A Q_1...Q_p), where alpha_p=pj-p(p+1)/2+sum_(i=1)^p(p-i-1)c(Q_i).",
            "full_prefix_transport": "At p=j, Pi_j S-hat(R,empty;u,z)=x^alpha_j S-hat(empty,Q_1...Q_j;u,x^j z). The exponent uses p-i-1, not the rejected i-2 candidate.",
            "first_return_system": "S_X(u,z)=omega(X)+u z x^c(X) sum_Q u^|Q|J_E(1Q0)^(-1)x^(-c(Q))S_(XQ)(u,xz), for every right context X. This is an infinite context-indexed formal-series system, not a finite scalar q-difference equation or its closed solution.",
            "proof_location": "文档/定理/OblomkovRaney本原转移与双上下文后缀递归.md, Section 245",
            "not_proved": "No closed suffix sum, all-component residual telescoping, arbitrary-k kernel formula, general marked-polynomial identity, Q_(m,d)+Q_(m,d+1) relation, four-branch recurrence, general marginal, or original-problem solution is claimed.",
        },
        "primitive_transfer_regression": transfer,
        "larger_primitive_transfer_regression": larger,
        "same_block_orbit_regression": orbit,
        "prefix_transport_regression": prefix,
        "transport_series_regression": series,
        "first_return_regression": first_return,
        "residual_factor_obstruction": obstruction,
        "residual_obstruction": {
            "original_sum": "sum_R F_R S_R with S_R=sum_A x^(-1-c(A))w(RA) and F_R containing every partial product Pi_(r-1),Pi_(s-1).",
            "after_full_prefix_transport": "Pi_j S_R can be expressed by one right-context series, but the original summand is F_R S_R, not Pi_j S_R. Dividing by Pi_j leaves inverse suffix products product_(i=r)^jJ_E(B_i)^(-1) and product_(i=s)^jJ_E(B_i)^(-1).",
            "term_by_term_transport": "Transporting each partial product separately leaves S-hat(B_(p+1)...B_j,Q_1...Q_p;u,x^(p-1)) after the original specialization u=x^(2d-1),z=x^(-1). Its left remainder, right context and q-shift all depend on p=r-1 or p=s-1.",
            "remaining_cross_kernel": "The residual still couples the arbitrary right-context extension XQ in the first-return system to the p-dependent discrete-derivative coefficients. No common finite scalar state or cancellation of arbitrary signed external linear forms has been proved.",
            "not_a_route_negation": "This is a precise unresolved kernel and an explicit counterexample to one common-factor shortcut, not a proof that all telescoping or richer basis methods are impossible.",
        },
        "evidence_summary": {
            "systematic_direct_and_normalized_transfer_cases": transfer["direct_and_normalized_transfer_matches"],
            "larger_direct_transfer_cases": larger["direct_transfer_matches"],
            "same_block_orbits": orbit["same_block_orbits_checked"],
            "same_block_state_weights": orbit["same_block_state_weight_matches"],
            "same_block_full_residuals": orbit["full_residual_matches"],
            "partial_prefix_transport_terms": prefix["partial_transport_matches_including_every_cut"],
            "rejected_old_exponent_failures": prefix["rejected_old_exponent_failures"],
            "primitive_double_context_systems": series["primitive_double_context_system_matches"],
            "primitive_double_context_terms": series["primitive_double_context_coefficient_terms"],
            "prefix_transport_series_systems": series["partial_and_full_prefix_series_matches"],
            "first_return_truncated_systems": first_return["first_return_system_matches"],
            "first_return_direct_terms": first_return["direct_coefficient_terms"],
            "explicit_full_prefix_factor_counterexamples": 1,
            "all_finite_checks_passed": True,
            "finite_computation_is_not_arbitrary_k_proof": True,
        },
        "scope_boundary": "The arbitrary-order theorem puts orbit jumps and single-block weights in one primitive transfer law and reduces suffix transport to a double-context q-shift system. It does not sum the system or telescope F_R. The old i-2 exponent candidate is corrected by a 32-case finite rejection and the arbitrary-index derivation; finite checks are not proof premises. Round 236's six central cycles plus two cross repairs remain distinct. No package, upload, full-repository test run, or round 240 is claimed.",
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
