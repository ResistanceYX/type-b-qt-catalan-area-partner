"""Round 237: arbitrary-depth coordinate jumps on primitive-component orbits.

The theorem is the local adjacent-state jump law, not the arbitrary-k kernel
formula.  Exact integer coordinates and signed external linear forms are used.
Finite regressions and external-vector fiber audits are evidence only.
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

ROOT = Path(__file__).resolve().parents[3]
DEFAULT_WITNESS = ROOT / "见证" / "运输" / "oblomkov-raney-orbit-coordinate-jump.json"
ROUND = 237
SECTION = 243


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


def coordinate_jump_regression() -> dict:
    rows = []
    total = stable_matches = 0
    for k in (2, 3, 4):
        primitives = tuple(B for n in range(1, 4) for B in primitive_words(n))
        for d in range(1, 2 * k + 1):
            count = 0
            for B in primitives:
                for template in ENVIRONMENT_TEMPLATES:
                    environment = filtered_environment(k, d, template)
                    expected = coordinate_jump_form(k, d, B, environment)
                    for C, S, Rp in CONTEXTS:
                        actual = actual_coordinate_jump(k, d, B, environment, C, S, Rp)
                        require(actual == expected,
                                (k, d, B, environment, C, S, Rp, actual, expected))
                        count += 1
                        total += 1
                    if d == 2 * k:
                        stable = stable_coordinate_jump_form(k, B, environment)
                        require(stable == expected, (k, d, B, environment, stable, expected))
                        stable_matches += 1
            rows.append({"k": k, "d": d, "direct_jump_matches": count})
    return {
        "primitive_semicounts": [1, 2, 3],
        "contexts": [list(context) for context in CONTEXTS],
        "environment_template_count": len(ENVIRONMENT_TEMPLATES),
        "rows": rows,
        "direct_jump_matches": total,
        "stable_specialization_matches": stable_matches,
        "failures": 0,
        "finite_evidence_not_proof": True,
    }


def large_coordinate_regression() -> dict:
    interiors = ("", "10", "1100", "1010", "111000", "110100",
                 "11110000", "1111100000", "10101010", "11001100")
    rows = []
    total = 0
    for k in (5, 6):
        depths = sorted({1, k - 1, k, k + 1, 2 * k})
        for d in depths:
            count = 0
            for A in interiors:
                require(depth(A) == 0, A)
                B = "1" + A + "0"
                for template in (
                    {-2: "1010", 2: "1100"},
                    {-5: "10", -3: "1100", -2: "1010", 2: "10", 4: "1010"},
                ):
                    environment = filtered_environment(k, d, template)
                    expected = coordinate_jump_form(k, d, B, environment)
                    actual = actual_coordinate_jump(k, d, B, environment,
                                                    "1010", "1100", "10")
                    require(actual == expected,
                            (k, d, B, environment, actual, expected))
                    count += 1
                    total += 1
            rows.append({"k": k, "d": d, "direct_jump_matches": count})
    return {
        "primitive_semicounts_through": 6,
        "rows": rows,
        "direct_jump_matches": total,
        "failures": 0,
        "finite_evidence_not_proof": True,
    }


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


def orbit_prefix_and_residual_regression() -> dict:
    orbit_count = jump_count = algebra_count = component_factor_count = 0
    maximum_components = 0
    for k in (2, 3, 4):
        for d in range(1, 2 * k + 1):
            for n in (2, 3):
                for D in dyck_words(n):
                    components = dyck_components(D)
                    c = len(components)
                    if c < 2:
                        continue
                    maximum_components = max(maximum_components, c)
                    for template in ({}, {-4: "10", -2: "1010", 2: "1100", 3: "10"}):
                        environment = filtered_environment(k, d, template)
                        z = [orbit_H_form(k, d, D, r, environment)
                             for r in range(1, c + 1)]
                        for r in range(1, c):
                            B = components[r]
                            R, C, S = cycle_state(D, r)
                            require(R.startswith(B), (D, r, R, B))
                            Rp = R[len(B):]
                            direct = actual_coordinate_jump(k, d, B, environment, C, S, Rp)
                            predicted = coordinate_jump_form(k, d, B, environment)
                            require(direct == predicted,
                                    (k, d, D, r, environment, direct, predicted))
                            vector = signed_difference(vector_counter(z[r][1]),
                                                       vector_counter(z[r - 1][1]))
                            adjacent = (z[r][0] - z[r - 1][0], canonical_vector(vector))
                            require(adjacent == predicted,
                                    (k, d, D, r, environment, adjacent, predicted))
                            jump_count += 1
                        direct_residual = direct_orbit_residual(z)
                        parts_residual = summation_by_parts_orbit_residual(z)
                        require(direct_residual == parts_residual,
                                (k, d, D, environment, direct_residual, parts_residual))
                        algebra_count += 1
                        for i in range(2, c + 1):
                            require(suffix_factor(c, i) == component_suffix_factor(c, i),
                                    (c, i))
                            component_factor_count += 1
                        orbit_count += 1
    return {
        "dyck_semicounts": [2, 3],
        "orbits_checked": orbit_count,
        "adjacent_prefix_jump_matches": jump_count,
        "direct_equals_summation_by_parts_identities": algebra_count,
        "component_suffix_factor_matches": component_factor_count,
        "maximum_primitive_components": maximum_components,
        "failures": 0,
        "initial_z1_generating_function_closed": False,
        "arbitrary_k_kernel_formula_proved": False,
        "finite_evidence_not_proof": True,
    }


def stable_external_vector_fiber_audit(k: int) -> dict:
    """Finite stable audit: zero residues are grouped by the same full vector."""
    require(k in (2, 3, 4), k)
    offsets = old_offsets(k)
    d = 2 * k
    groups = {}
    row_count = residual_count = 0
    for inside in factor_configurations(len(offsets), k):
        row_count += 1
        u = configuration_U(d, offset_factors(d, offsets, inside)) - d * d - 2 * k * d
        vector = reachable_external_targets(k, offsets, inside, d)
        blocks = dict(zip(offsets, inside))
        a = len(dyck_components(blocks[0]))
        b = len(dyck_components(blocks[-1]))
        residual_count += a + b
        group = groups.setdefault(vector, collections.Counter())
        for j in range(a):
            group[u + j] += 1
        for q in range(1, b + 1):
            group[u + a + q] -= 1
    groups = {vector: clean(group) for vector, group in groups.items()}
    nonzero = {vector: group for vector, group in groups.items() if group}
    chi = (("L", k + 2, 1), ("R", k + 1, 1))
    expected = {
        (): collections.Counter({-k * (k - 1): 1}),
        chi: collections.Counter({-k * (k - 1): -1}),
    }
    require(nonzero == expected, (k, nonzero, expected))
    records = [{
        "external_coordinate_linear_form": [list(entry) for entry in vector],
        "signed_constant_coefficients": sorted([constant, coefficient]
                                                for constant, coefficient in group.items()),
    } for vector, group in sorted(nonzero.items())]
    return {
        "k": k,
        "regression_depth": d,
        "configuration_rows": row_count,
        "raw_signed_residuals": residual_count,
        "external_vector_groups": len(groups),
        "zero_vector_groups": len(groups) - len(nonzero),
        "nonzero_vector_groups": len(nonzero),
        "nonzero_records": records,
        "exact_empty_and_lowest_boundary_fiber_match": True,
        "finite_audit_not_arbitrary_k_theorem": True,
    }


def build_analysis() -> dict:
    coordinate = coordinate_jump_regression()
    large = large_coordinate_regression()
    orbit = orbit_prefix_and_residual_regression()
    fibers = [stable_external_vector_fiber_audit(k) for k in (2, 3, 4)]
    return {
        "metadata": {
            "witness_kind": "oblomkov-raney-orbit-coordinate-jump-round237-v1",
            "round": ROUND,
            "section": SECTION,
            "date": "2026-12-12",
            "title": "Arbitrary-depth coordinate jumps on primitive-component orbits",
            "construction_reads_target_coefficients": False,
            "target_file_read": False,
            "saved_target_compared": False,
            "solver_used": False,
            "external_symbolic_package_used_in_certificate": False,
            "old_formal_witnesses_modified": False,
            "github_uploaded": False,
            "update_package_created": False,
            "full_repository_tests_run": False,
            "next_round_started": False,
            "natural_area_partner_constructed": False,
            "original_problem_solved": False,
            "general_marginal_theorem_proved": False,
            "U_depth_recurrence_proved": False,
            "general_q_Raney_identities_proved": False,
            "arbitrary_k_d_coordinate_jump_law_proved": True,
            "orbit_prefix_product_interface_proved": True,
            "initial_z1_generating_function_closed": False,
            "arbitrary_k_kernel_formula_proved": False,
            "general_marked_return_polynomial_equality_proved": False,
            "arbitrary_k_inclusion_minimality_proved": False,
            "old_position_necessity_for_arbitrary_k_proved": False,
        },
        "arbitrary_order_results_within_proved_scope": {
            "coordinate_jump_law": "For every k>=2, d>=1, primitive B=1A0 and old-window environment E, Phi_(k,d,E)(B)=H_E(D,r+1)-H_E(D,r) is -c(E_-2)+sum_a(phi_d(a)+L_(a+1)-L_(a+3)+R_a-R_(a+2)+sum_(o<-1)ell_(|o|+v)(a)+sum_(o>1)rho_(|o|+v)(a)).",
            "depth_truncation": "phi_d(a)=1_(1<=a<=d-1)+1_(2<=a<=d); ell_x(a)=1_(a=x-1)-1_(a=x-3), rho_x(a)=1_(a=x)-1_(a=x-2).",
            "external_reachability": "Retain L_e only when d>=k+1 and e>=k+2; retain R_e only when d>=k and e>=k+1. Omitting an entire nonexistent side is part of the theorem.",
            "stable_specialization": "When coordinates are fixed and d is sufficiently large, phi_d(a)=min(a,2). The formula is independent of C,S,R' and additive over environment coordinates.",
            "prefix_product": "With J_E(B)=x^Phi, z_r=z_1*product_(s=2)^r J_E(B_s). Equivalently O(D,E)=sum_(i=2)^c B_i*z_(i-1)*(J_E(B_i)-1).",
            "summation_by_parts": "B_i=x^i[h_i]_x[c-h_i]_x with h_i=min(i-1,c-i+1); if i=p+2 and c=p+q+2 then B_i=x^(p+2)[p+1]_x[q+1]_x.",
            "proof_location": "文档/定理/OblomkovRaney轨道坐标跳跃律.md, Theorems 243.1--243.3",
            "not_proved": "No closed generating function for z_1, no summed all-k kernel identity, no unified eight-pair mechanism, and no general marked-polynomial or Q_(m,d)+Q_(m,d+1) identity is claimed.",
        },
        "coordinate_jump_regression": coordinate,
        "larger_primitive_coordinate_regression": large,
        "orbit_prefix_and_residual_regression": orbit,
        "stable_external_vector_fiber_audits": fibers,
        "evidence_summary": {
            "systematic_direct_jump_matches": coordinate["direct_jump_matches"],
            "larger_primitive_direct_jump_matches": large["direct_jump_matches"],
            "orbit_adjacent_jump_matches": orbit["adjacent_prefix_jump_matches"],
            "orbit_summation_by_parts_identities": orbit["direct_equals_summation_by_parts_identities"],
            "stable_external_vector_audit_rows": [row["configuration_rows"] for row in fibers],
            "stable_external_vector_zero_groups": [row["zero_vector_groups"] for row in fibers],
            "all_finite_checks_passed": True,
            "finite_computation_is_not_arbitrary_k_proof": True,
        },
        "scope_boundary": "The arbitrary-order theorem is only the adjacent orbit coordinate jump law and its algebraic prefix/summation-by-parts interface. It does not close z_1 or sum over all component sequences, so it does not prove the arbitrary-k kernel formula. The external-vector audits are finite stable-depth computations for k=2,3,4 only. Six central cycles plus two cross repairs from round 236 remain separate; no unified eight-pair mechanism is claimed. No package, upload, full-repository test run, or round 238 is claimed.",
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
