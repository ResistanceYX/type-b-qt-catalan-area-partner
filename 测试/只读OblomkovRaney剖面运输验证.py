"""Round 240: bilateral profiles and transport-invariant suffix bases.

The arbitrary-order results are the universal bilateral-profile factorization,
the common-basis invariance under every partial prefix transport, the geometric
summation of the two discrete derivative indices, and an arbitrary-level finite
coordinate truncation obstruction. They do not evaluate the universal profile
series, sum the remaining prefix index, or prove the arbitrary-k kernel formula.
Exact integer coordinates and signed external linear forms are used throughout.
No saved target coefficients, solver, or external symbolic package is used.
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
DEFAULT_WITNESS = ROOT / "见证" / "运输" / "oblomkov-raney-profile-transport.json"
ROUND = 240
SECTION = 246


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



# ---------------------------------------------------------------------------
# Round 240: universal bilateral profiles and common transported bases.


def json_form(form: tuple[int, tuple]) -> list:
    return [form[0], [list(entry) for entry in form[1]]]


def coordinate_multiplicities(word: str) -> collections.Counter:
    return collections.Counter(dyck_coordinates(word))


def concatenation_cross(left: str, right: str) -> int:
    """kappa(left,right), with the left coordinate minus the right in {0,1}."""
    return sum(a - b in (0, 1)
               for a in dyck_coordinates(left)
               for b in dyck_coordinates(right))


def local_normalized_form(k: int, d: int, word: str, environment=None) -> tuple:
    """eta_E(T)=B_E^(-1) omega_E(T), as a Laurent linear form."""
    base = normalized_weight_form(k, d, "", environment)
    form = normalized_weight_form(k, d, word, environment)
    return add_linear_forms(form, negate_linear_form(base))


def bilateral_profile_exponents(Y: str, X: str) -> dict[int, int]:
    """theta_a(Y,X)=x^h_a; only nonzero h_a need to be stored."""
    dyck_coordinates(Y)
    dyck_coordinates(X)
    left = coordinate_multiplicities(Y)
    right = coordinate_multiplicities(X)
    upper = max([1] + list(left) + list(right))
    answer = {}
    for a in range(1, upper + 2):
        exponent = left[a] + left[a + 1] + right[a] + right[a - 1]
        if exponent:
            answer[a] = exponent
    return answer


def shift_series_by_form(series: collections.Counter, form: tuple) -> collections.Counter:
    answer = collections.Counter()
    for (u_exponent, z_exponent, constant, vector), coefficient in series.items():
        shifted = add_linear_forms(form, (constant, vector))
        answer[(u_exponent, z_exponent, shifted[0], shifted[1])] += coefficient
    return clean(answer)


def profile_series_truncated(k: int, d: int, Y: str, X: str, environment,
                             maximum_A_semicount: int, z_shift: int = 0) -> collections.Counter:
    """U(theta(Y,X);u,x^z_shift z), without the base omega(YX).

    Keys are (u_exponent,z_exponent,x_exponent,external_vector). The profile
    substitution and every external Laurent variable are retained coefficient
    by coefficient. This finite truncation is only a regression device.
    """
    require(type(z_shift) is int, z_shift)
    exponents = bilateral_profile_exponents(Y, X)
    answer = collections.Counter()
    for n in range(maximum_A_semicount + 1):
        for A in dyck_words(n):
            multiplicities = coordinate_multiplicities(A)
            cross = sum(multiplicities[a] * exponent
                        for a, exponent in exponents.items())
            form = local_normalized_form(k, d, A, environment)
            components = component_count(A)
            answer[(n, components,
                    form[0] + cross + z_shift * components,
                    form[1])] += 1
    return clean(answer)


def profile_factorization_truncated(k: int, d: int, Y: str, X: str, environment,
                                    maximum_A_semicount: int):
    """Direct S-hat(Y,X) versus omega(YX) times the universal profile series."""
    direct = context_series_truncated(k, d, Y, X, environment,
                                      maximum_A_semicount)
    profile = profile_series_truncated(k, d, Y, X, environment,
                                       maximum_A_semicount)
    base = normalized_weight_form(k, d, Y + X, environment)
    return direct, shift_series_by_form(profile, base)


def transported_context(R: str, p: int) -> tuple[str, str]:
    components = dyck_components(R)
    require(type(p) is int and 0 <= p <= len(components), (R, p))
    remaining = "".join(components[p:])
    interiors = "".join(B[1:-1] for B in components[:p])
    return remaining, interiors


def common_prefix_transport_truncated(k: int, d: int, R: str, p: int,
                                      environment, maximum_A_semicount: int):
    """Pi_p S-hat(R) versus x^alpha_p omega(Y_pX_p) K_R."""
    components = dyck_components(R)
    require(type(p) is int and 0 <= p <= len(components), (R, p))
    direct = context_series_truncated(k, d, R, "", environment,
                                      maximum_A_semicount)
    product = sum_linear_forms(coordinate_jump_form(k, d, B, environment)
                               for B in components[:p])
    left = shift_series_by_form(direct, product)
    Y, X = transported_context(R, p)
    prefactor = shift_linear_form(normalized_weight_form(k, d, Y + X, environment),
                                  prefix_transport_alpha(components, p))
    common_profile = profile_series_truncated(k, d, R, "", environment,
                                              maximum_A_semicount)
    right = shift_series_by_form(common_profile, prefactor)
    return left, right


def profile_invariance_truncated(k: int, d: int, R: str, environment,
                                 maximum_A_semicount: int):
    """Return K_R and every transported profile with its paired q-shift."""
    components = dyck_components(R)
    baseline = profile_series_truncated(k, d, R, "", environment,
                                        maximum_A_semicount)
    transported = []
    for p in range(len(components) + 1):
        Y, X = transported_context(R, p)
        transported.append(profile_series_truncated(
            k, d, Y, X, environment, maximum_A_semicount, z_shift=p))
    return baseline, transported


def transported_prefactors(k: int, d: int, R: str, environment=None) -> list[tuple]:
    """C_p=x^alpha_p omega(Y_pX_p), for 0<=p<=c(R)."""
    components = dyck_components(R)
    answer = []
    for p in range(len(components) + 1):
        Y, X = transported_context(R, p)
        form = normalized_weight_form(k, d, Y + X, environment)
        answer.append(shift_linear_form(form, prefix_transport_alpha(components, p)))
    return answer


def double_index_geometric_forms(k: int, d: int, R: str, environment=None):
    """Direct (r,s) double sum versus its two geometric inner summations."""
    components = dyck_components(R)
    j = len(components)
    prefactors = transported_prefactors(k, d, R, environment)
    direct = collections.Counter()
    for r in range(2, j + 2):
        for s in range(1, r):
            for sign, p in ((1, r - 1), (-1, s - 1)):
                form = prefactors[p]
                direct[(r, s, form[0], form[1])] += sign
    geometric = collections.Counter()
    # Positive terms: sum_(p=1)^j C_p sum_(s=1)^p a^(p+1)b^s.
    for p in range(1, j + 1):
        form = prefactors[p]
        for s in range(1, p + 1):
            geometric[(p + 1, s, form[0], form[1])] += 1
    # Negative terms: -sum_(p=0)^(j-1) C_p sum_(r=p+2)^(j+1)a^r b^(p+1).
    for p in range(j):
        form = prefactors[p]
        for r in range(p + 2, j + 2):
            geometric[(r, p + 1, form[0], form[1])] -= 1
    return clean(direct), clean(geometric)


def double_index_common_series_truncated(k: int, d: int, R: str, environment,
                                         maximum_A_semicount: int):
    """The full (a,b,u,z) residual series, direct and in the common K_R basis."""
    components = dyck_components(R)
    j = len(components)
    direct_series = context_series_truncated(k, d, R, "", environment,
                                             maximum_A_semicount)
    common_profile = profile_series_truncated(k, d, R, "", environment,
                                              maximum_A_semicount)
    prefactors = transported_prefactors(k, d, R, environment)
    direct = collections.Counter()
    common = collections.Counter()
    for r in range(2, j + 2):
        for s in range(1, r):
            for sign, p in ((1, r - 1), (-1, s - 1)):
                product = sum_linear_forms(
                    coordinate_jump_form(k, d, B, environment)
                    for B in components[:p])
                for (u, z, constant, vector), coefficient in direct_series.items():
                    form = add_linear_forms(product, (constant, vector))
                    direct[(r, s, u, z, form[0], form[1])] += sign * coefficient
                for (u, z, constant, vector), coefficient in common_profile.items():
                    form = add_linear_forms(prefactors[p], (constant, vector))
                    common[(r, s, u, z, form[0], form[1])] += sign * coefficient
    return clean(direct), clean(common)


def wrapped_contexts(m: int) -> tuple[str, str, str]:
    """The arbitrary-level coordinate-truncation family and its detector."""
    require(type(m) is int and m >= 1, m)
    stair = "1" * (m + 1) + "0" * (m + 1)
    left = "1" * m + "110100" + "0" * m
    right = "1" * m + "101100" + "0" * m
    expected_left = tuple(range(1, m + 1)) + (m + 1, m + 2, m + 2)
    expected_right = tuple(range(1, m + 1)) + (m + 1, m + 1, m + 2)
    require(dyck_coordinates(left) == expected_left, (m, dyck_coordinates(left)))
    require(dyck_coordinates(right) == expected_right, (m, dyck_coordinates(right)))
    require(statistics(left)["U"] == statistics(right)["U"] == 1, m)
    require(component_count(left) == component_count(right) == 1, m)
    require(dyck_coordinates(stair) == tuple(range(1, m + 2)), m)
    return stair, left, right


def depth_one_primitive_coefficient(k: int, context: str, semicount: int) -> collections.Counter:
    """The complete u^semicount z coefficient, with empty exterior at d=1."""
    answer = collections.Counter()
    for A in primitive_words(semicount):
        form = normalized_weight_form(k, 1, A + context)
        require(form[1] == (), (k, context, A, form))
        answer[form[0]] += 1
    return clean(answer)


def truncation_obstruction_case(k: int, m: int) -> dict:
    """Check the proved minimum-degree separation of the entire coefficient."""
    require(type(k) is int and k >= 2, k)
    stair, left, right = wrapped_contexts(m)
    n = m + 1
    require([a for a in dyck_coordinates(left) if a <= m]
            == [a for a in dyck_coordinates(right) if a <= m], m)
    left_base = normalized_weight_form(k, 1, left)
    right_base = normalized_weight_form(k, 1, right)
    require(left_base == right_base == (-2 * k - m - 1, ()),
            (k, m, left_base, right_base))
    left_kappa = concatenation_cross(stair, left)
    right_kappa = concatenation_cross(stair, right)
    require(left_kappa == 2 * n - 1, (m, left_kappa))
    require(right_kappa == 2 * n, (m, right_kappa))
    for A in primitive_words(n):
        U = statistics(A)["U"]
        left_total = U + concatenation_cross(A, left)
        right_total = U + concatenation_cross(A, right)
        require(concatenation_cross(A, left) >= 2 * n -1, (m, A, "left lower bound"))
        require(concatenation_cross(A, right) >= 2 * n - 1, (m, A, "right lower bound"))
        require(left_total >= 2 * n - 1 and right_total >= 2 * n, (m, A))
        if A != stair:
            require(U >= 1, (m, A, "nonzero U"))
            require(left_total >= 2 * n, (m, A, left_total))
    left_coefficient = depth_one_primitive_coefficient(k, left, n)
    right_coefficient = depth_one_primitive_coefficient(k, right, n)
    require(min(left_coefficient) == -2 * k, (k, m, left_coefficient))
    require(min(right_coefficient) == -2 * k + 1, (k, m, right_coefficient))
    require(left_coefficient[-2 * k] == 1, (k, m, left_coefficient))
    require(left_coefficient != right_coefficient, (k, m))
    return {
        "k": k,
        "truncation_level": m,
        "suffix_semicount": n,
        "stair_detector": stair,
        "left_context": left,
        "right_context": right,
        "left_coordinates": list(dyck_coordinates(left)),
        "right_coordinates": list(dyck_coordinates(right)),
        "common_low_coordinates": list(range(1, m + 1)),
        "common_base_form": json_form(left_base),
        "left_stair_kappa": left_kappa,
        "right_stair_kappa": right_kappa,
        "left_coefficient_minimum_x_degree": min(left_coefficient),
        "right_coefficient_minimum_x_degree": min(right_coefficient),
        "left_minimum_coefficient": left_coefficient[min(left_coefficient)],
        "right_minimum_coefficient": right_coefficient[min(right_coefficient)],
        "primitive_words_in_each_complete_coefficient": sum(left_coefficient.values()),
        "complete_coefficients_differ": True,
        "exterior_vectors_empty_at_depth_one": True,
    }


def profile_factorization_regression() -> dict:
    systems = terms = 0
    case_rows = []
    cases = (
        (2, 1, {}, 3),
        (2, 4, {}, 3),
        (3, 6, {-2: "1010", 2: "1100"}, 3),
        (4, 3, {-3: "10", 3: "10"}, 3),
        (5, 8, {-4: "10", -2: "1100", 2: "1010", 4: "10"}, 4),
    )
    for k, d, template, maximum in cases:
        environment = filtered_environment(k, d, template)
        case_systems = case_terms = 0
        for y_size in range(3):
            for Y in dyck_words(y_size):
                for x_size in range(3):
                    for X in dyck_words(x_size):
                        direct, predicted = profile_factorization_truncated(
                            k, d, Y, X, environment, maximum)
                        require(direct == predicted,
                                (k, d, Y, X, environment, direct, predicted))
                        case_systems += 1
                        case_terms += len(direct)
        case_rows.append({
            "k": k, "d": d, "maximum_A_semicount": maximum,
            "systems": case_systems, "coefficient_terms": case_terms,
        })
        systems += case_systems
        terms += case_terms
    # A separate larger-context batch checks that no low-coordinate accident is used.
    larger_systems = larger_terms = 0
    larger_pairs = (
        ("11101000", "110100"),
        ("11011000", "111000"),
        ("11001010", "10110010"),
        ("1110001100", "11001100"),
    )
    for k, d, template in (
        (2, 7, {}),
        (3, 2, {}),
        (5, 9, {-4: "10", -2: "1010", 2: "1100", 4: "10"}),
    ):
        environment = filtered_environment(k, d, template)
        for Y, X in larger_pairs:
            direct, predicted = profile_factorization_truncated(
                k, d, Y, X, environment, 4)
            require(direct == predicted, (k, d, Y, X, direct, predicted))
            larger_systems += 1
            larger_terms += len(direct)
    return {
        "systematic_rows": case_rows,
        "systematic_factorization_systems": systems,
        "systematic_coefficient_terms": terms,
        "larger_context_systems": larger_systems,
        "larger_context_coefficient_terms": larger_terms,
        "external_vectors_retained": True,
        "failures": 0,
        "finite_evidence_not_proof": True,
    }


def transport_invariance_regression() -> dict:
    prefix_systems = cuts = common_matches = profile_terms = 0
    rows = []
    words = [word for n in range(4) for word in dyck_words(n)]
    for k, d, template in (
        (2, 1, {}),
        (2, 4, {}),
        (3, 6, {-2: "1010", 2: "1100"}),
        (4, 3, {-3: "10", 3: "10"}),
    ):
        environment = filtered_environment(k, d, template)
        row_cuts = 0
        for R in words:
            baseline, transported = profile_invariance_truncated(
                k, d, R, environment, 3)
            require(all(series == baseline for series in transported),
                    (k, d, R, "profile invariance"))
            profile_terms += len(baseline) * len(transported)
            components = dyck_components(R)
            for p in range(len(components) + 1):
                left, right = common_prefix_transport_truncated(
                    k, d, R, p, environment, 3)
                require(left == right, (k, d, R, p, left, right))
                common_matches += 1
                row_cuts += 1
            prefix_systems += 1
        cuts += row_cuts
        rows.append({"k": k, "d": d, "R_systems": len(words),
                     "partial_and_full_cuts": row_cuts})
    larger_cuts = larger_terms = 0
    larger_words = ("1110100010", "1101011000", "110100110010", "101100111000")
    for k, d, template in (
        (2, 7, {}),
        (5, 9, {-4: "10", -2: "1010", 2: "1100", 4: "10"}),
    ):
        environment = filtered_environment(k, d, template)
        for R in larger_words:
            baseline, transported = profile_invariance_truncated(
                k, d, R, environment, 4)
            require(all(series == baseline for series in transported),
                    (k, d, R, "larger profile invariance"))
            for p in range(len(dyck_components(R)) + 1):
                left, right = common_prefix_transport_truncated(
                    k, d, R, p, environment, 4)
                require(left == right, (k, d, R, p, left, right))
                larger_cuts += 1
                larger_terms += len(left)
    return {
        "R_semicounts": [0, 1, 2, 3],
        "rows": rows,
        "systematic_R_systems": prefix_systems,
        "systematic_transport_cuts": cuts,
        "common_prefix_series_matches": common_matches,
        "transported_profile_coefficient_terms": profile_terms,
        "larger_transport_cuts": larger_cuts,
        "larger_common_basis_terms": larger_terms,
        "all_transport_cuts_share_initial_profile": True,
        "failures": 0,
        "finite_evidence_not_proof": True,
    }


def double_index_regression() -> dict:
    systems = pairs = coefficient_terms = 0
    for k, d, template in (
        (2, 1, {}),
        (2, 4, {}),
        (3, 6, {-2: "1010", 2: "1100"}),
        (4, 3, {-3: "10", 3: "10"}),
    ):
        environment = filtered_environment(k, d, template)
        for n in range(4):
            for R in dyck_words(n):
                direct_forms, geometric_forms = double_index_geometric_forms(
                    k, d, R, environment)
                require(direct_forms == geometric_forms,
                        (k, d, R, "geometric inner sums"))
                direct, common = double_index_common_series_truncated(
                    k, d, R, environment, 2)
                require(direct == common, (k, d, R, direct, common))
                systems += 1
                pairs += len(dyck_components(R)) * (len(dyck_components(R)) + 1) // 2
                coefficient_terms += len(direct)
    return {
        "R_semicounts": [0, 1, 2, 3],
        "double_index_systems": systems,
        "ordered_r_s_pairs": pairs,
        "direct_and_geometric_form_matches": systems,
        "direct_and_common_basis_series_matches": systems,
        "double_index_coefficient_terms": coefficient_terms,
        "remaining_prefix_index_not_summed": True,
        "failures": 0,
        "finite_evidence_not_proof": True,
    }


def zero_u_regression() -> dict:
    rows = []
    for n in range(1, 8):
        zero = [word for word in dyck_words(n) if statistics(word)["U"] == 0]
        require(zero == ["1" * n + "0" * n], (n, zero))
        rows.append({"semicount": n, "unique_zero_U_word": zero[0]})
    return {"rows": rows, "all_Dyck_words_checked_through_semicount": 7,
            "finite_evidence_not_proof": True}


def truncation_obstruction_regression() -> dict:
    cases = []
    for m in range(1, 6):
        for k in (2, 3, 5):
            cases.append(truncation_obstruction_case(k, m))
    # One larger complete coefficient protects the minimum-degree bookkeeping.
    cases.append(truncation_obstruction_case(7, 6))
    return {
        "cases": cases,
        "complete_scalar_coefficient_counterexamples": len(cases),
        "truncation_levels": [1, 2, 3, 4, 5, 6],
        "arbitrary_level_theorem_not_inferred_from_finite_cases": True,
        "failures": 0,
    }


def json_ready(value):
    """Recursively use JSON-native lists, including vectors nested in keys."""
    if isinstance(value, tuple):
        return [json_ready(item) for item in value]
    if isinstance(value, list):
        return [json_ready(item) for item in value]
    if isinstance(value, dict):
        return {key: json_ready(item) for key, item in value.items()}
    return value


def json_counter(counter: collections.Counter) -> list:
    """Canonical diagnostic counter with JSON-native nested keys."""
    return [[json_ready(key), value] for key, value in sorted(counter.items())]


def build_analysis() -> dict:
    factorization = profile_factorization_regression()
    transport = transport_invariance_regression()
    double_index = double_index_regression()
    zero_u = zero_u_regression()
    obstruction = truncation_obstruction_regression()

    example_k, example_d, example_R = 2, 4, "110010"
    example_baseline, example_transported = profile_invariance_truncated(
        example_k, example_d, example_R, {}, 2)
    require(all(series == example_baseline for series in example_transported), example_R)
    example_direct, example_geometric = double_index_geometric_forms(
        example_k, example_d, "1100", {})

    return {
        "round": ROUND,
        "section": SECTION,
        "title": "Bilateral coordinate profiles and a transport-invariant common suffix basis",
        "arbitrary_order_theorems": {
            "bilateral_profile_factorization": (
                "S-hat(Y,X;u,z)=omega(YX) U(theta(Y,X);u,z), where "
                "theta_a=x^(N_a(Y)+N_(a+1)(Y)+N_a(X)+N_(a-1)(X)) and "
                "U(t;u,z)=sum_A u^|A| z^c(A) eta(A) prod_a t_a^N_a(A)."
            ),
            "transport_invariant_common_basis": (
                "For R=B_1...B_j, Y_p=B_(p+1)...B_j and X_p=Q_1...Q_p, "
                "theta_a(Y_p,X_p)=x^(-p 1_(a=1)) theta_a(R,empty). Since c(A)=N_1(A), "
                "U(theta(Y_p,X_p);u,x^p z)=U(theta(R,empty);u,z) for every p."
            ),
            "common_prefix_transport": (
                "Pi_p S-hat(R,empty;u,z)=x^alpha_p omega(Y_pX_p) K_R(u,z), "
                "with the same K_R for every 0<=p<=j."
            ),
            "double_index_geometric_sum": (
                "The direct sum over 1<=s<r<=j+1 of a^r b^s(C_(r-1)-C_(s-1)) "
                "equals sum_(p=1)^j C_p sum_(s=1)^p a^(p+1)b^s "
                "minus sum_(p=0)^(j-1) C_p sum_(r=p+2)^(j+1)a^r b^(p+1). "
                "Equivalently the two inner sums have rational geometric evaluations; "
                "the remaining p index is not summed."
            ),
            "finite_coordinate_truncation_obstruction": (
                "At d=1, for every k>=2 and m>=1, wrapped contexts with identical "
                "coordinates through m and identical base weights have different complete "
                "u^(m+1)z scalar suffix coefficients. Their minimum x-degrees are -2k and "
                "-2k+1; positivity prevents cancellation of the minimum terms."
            ),
        },
        "minimal_common_basis_example": {
            "k": example_k, "d": example_d, "R": example_R,
            "maximum_A_semicount": 2,
            "cuts": len(example_transported) - 1,
            "all_transported_profiles_equal": True,
            "common_profile_coefficients": json_counter(example_baseline),
        },
        "double_index_example": {
            "k": example_k, "d": example_d, "R": "1100",
            "direct_equals_geometric": example_direct == example_geometric,
            "coefficients": json_counter(example_direct),
        },
        "regressions": {
            "profile_factorization": factorization,
            "transport_invariance": transport,
            "double_index": double_index,
            "zero_U_uniqueness": zero_u,
            "finite_truncation_obstruction": obstruction,
        },
        "verification_summary": {
            "profile_factorization_systems": (
                factorization["systematic_factorization_systems"]
                + factorization["larger_context_systems"]),
            "profile_factorization_terms": (
                factorization["systematic_coefficient_terms"]
                + factorization["larger_context_coefficient_terms"]),
            "transport_R_systems": transport["systematic_R_systems"] + 8,
            "transport_cuts": transport["systematic_transport_cuts"]
                + transport["larger_transport_cuts"],
            "double_index_systems": double_index["double_index_systems"],
            "ordered_r_s_pairs": double_index["ordered_r_s_pairs"],
            "complete_truncation_counterexamples": obstruction[
                "complete_scalar_coefficient_counterexamples"],
            "all_finite_checks_passed": True,
            "finite_computation_is_not_arbitrary_order_proof": True,
        },
        "scope_boundary": (
            "The varying double contexts and q-shifts from round 239 collapse to one "
            "common profile series under every partial prefix transport, and the (r,s) "
            "indices have an exact geometric summation. This does not evaluate the "
            "universal profile series, sum the remaining R or p indices, telescope the "
            "whole arbitrary-k residual, or prove the arbitrary-k kernel formula. The "
            "finite-coordinate obstruction is proved at d=1 for every k and m; it does "
            "not exclude every non-coordinate basis. No relation to Q_(m,d)+Q_(m,d+1), "
            "the four-branch recursion, general marginals, a natural area partner, or "
            "the original problem is claimed. No package, upload, full-repository test "
            "run, or round 241 is claimed."
        ),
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
