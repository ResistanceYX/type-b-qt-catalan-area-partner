"""Independent standard-library verifier for round 236; no project imports.

Raney kernel defects and the five-level recursive interface.

For 1<=k<=5, exact coordinate/linear-form certificates prove the old-window
kernel formula for every depth and every fixed exterior.  Induction then proves
the natural-window identities through five particles.  The arbitrary-k kernel
formula remains a conjecture; only its conditional consequences are recorded.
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


def marked_polynomials(d: int, factors) -> tuple[collections.Counter, collections.Counter]:
    require(type(d) is int and d >= 1, d)
    factors = tuple(factors)
    require(len(factors) == 2 * d + 1, (d, factors))
    u = configuration_U(d, factors)
    a = len(dyck_components(factors[d]))
    b = len(dyck_components(factors[d - 1]))
    alpha = collections.Counter({u + mark: 1 for mark in range(a + 1)})
    returned = collections.Counter({u + a + mark: 1 for mark in range(b + 1)})
    return alpha, returned


def residual_exponents(u: int, a: int, b: int) -> collections.Counter:
    """x^u([a]_x-x^(a+1)[b]_x), with common terms already removed."""
    answer = collections.Counter()
    for j in range(a):
        answer[u + j] += 1
    for q in range(1, b + 1):
        answer[u + a + q] -= 1
    return clean(answer)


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


def offset_factors(d: int, offsets, inside, exterior=None):
    offsets = tuple(offsets)
    require(len(offsets) == len(inside), (offsets, inside))
    exterior = {} if exterior is None else dict(exterior)
    factors = [""] * (2 * d + 1)
    for offset, block in exterior.items():
        require(0 <= d + offset <= 2 * d and offset not in offsets, (d, offset, offsets))
        require(depth(block) == 0, (offset, block))
        factors[d + offset] = block
    for offset, block in zip(offsets, inside):
        require(0 <= d + offset <= 2 * d and depth(block) == 0, (d, offset, block))
        factors[d + offset] = block
    return tuple(factors)


class Quadratic:
    """Exact c+l*d+q*d^2 arithmetic, never polynomial fitting."""
    __slots__ = ("c", "l", "q")

    def __init__(self, c: int = 0, l: int = 0, q: int = 0):
        self.c, self.l, self.q = c, l, q

    def __add__(self, other):
        return Quadratic(self.c + other.c, self.l + other.l, self.q + other.q)

    def __radd__(self, other):
        return self if other == 0 else self + other

    def evaluate(self, d: int) -> int:
        return self.c + self.l * d + self.q * d * d

    def triple(self) -> list[int]:
        return [self.c, self.l, self.q]


def count_range(values, low: int, high: int) -> int:
    return sum(low <= value <= high for value in values)


def coordinate_constants(configuration) -> tuple[int, ...]:
    return tuple(abs(offset) + value for offset, block in configuration
                 for value in dyck_coordinates(block))


def small_symbolic_U(configuration) -> Quadratic:
    """Exact coordinate proof when d is at least every coordinate constant."""
    configuration = tuple(configuration)
    answer = Quadratic(q=1)
    coordinates = []
    bound = max(coordinate_constants(configuration), default=0)
    for offset, block in configuration:
        constants = tuple(abs(offset) + value for value in dyck_coordinates(block))
        coordinates.append((offset, constants))
        answer += Quadratic(c=statistics(block)["U"])
        s = max(0, offset)
        for constant in constants:
            answer += Quadratic(c=1 - 2 * constant, l=2)
            if offset <= 0:
                answer += Quadratic(c=count_range((constant, constant - 1), 1, bound))
            else:
                answer += Quadratic(c=count_range((constant, constant + 1), 1, s))
                answer += Quadratic(c=count_range((constant, constant - 1), s + 1, bound))
    for p, (offset, left) in enumerate(coordinates):
        for other_offset, right in coordinates[p + 1:]:
            require(offset < other_offset, (configuration, offset, other_offset))
            answer += Quadratic(c=sum(x - y in (0, 1) for x in left for y in right))
    return answer


def old_offsets(k: int, d: int | None = None) -> tuple[int, ...]:
    require(type(k) is int and k >= 1, k)
    offsets = tuple(range(-k, k))
    if d is not None:
        require(type(d) is int and d >= 1, d)
        offsets = tuple(offset for offset in offsets if -d <= offset <= d)
    return offsets


def natural_offsets(k: int, d: int | None = None) -> tuple[int, ...]:
    require(type(k) is int and k >= 0, k)
    offsets = tuple(range(-k - 1, k + 1))
    if d is not None:
        require(type(d) is int and d >= 1, d)
        offsets = tuple(offset for offset in offsets if -d <= offset <= d)
    return offsets


def boundary_chi_vector(k: int, d: int) -> tuple:
    """The two lowest external coordinates, omitting nonexistent boundaries."""
    vector = []
    if d >= k + 1:
        vector.append(("L", k + 2, 1))
    if d >= k:
        vector.append(("R", k + 1, 1))
    return tuple(vector)


def reachable_external_targets(k: int, offsets, inside, d: int | None = None) -> tuple:
    """Linear forms in arbitrary external coordinate multiplicities L_e,R_e.

    At low depth a nonexistent nearest boundary means that the old window
    reaches the corresponding global end, so that entire side has no exterior.
    """
    left_exists = d is None or d >= k + 1
    right_exists = d is None or d >= k
    targets = collections.Counter()
    for offset, block in zip(offsets, inside):
        for c in (abs(offset) + value for value in dyck_coordinates(block)):
            if left_exists:
                for e in (c, c + 1):
                    if e >= k + 2:
                        targets[("L", e)] += 1
            if right_exists:
                for e in (c, c - 1):
                    if e >= k + 1:
                        targets[("R", e)] += 1
    return tuple(sorted((side, e, n) for (side, e), n in targets.items()))


def expected_kernel_forms(k: int, chi_vector: tuple) -> collections.Counter:
    expected = collections.Counter()
    constant = -k * (k - 1)
    expected[(constant, ())] += 1
    expected[(constant, tuple(chi_vector))] -= 1
    return clean(expected)


def form_list(forms: collections.Counter) -> list:
    return [{
        "relative_constant": constant,
        "external_coordinate_linear_form": [list(entry) for entry in vector],
        "coefficient": forms[(constant, vector)],
    } for constant, vector in sorted(forms)]


EXPECTED_STABLE = {
    1: (2, 2, 2),
    2: (14, 12, 4),
    3: (110, 88, 6),
    4: (910, 700, 8),
    5: (7752, 5814, 10),
}

EXPECTED_LOW = {
    3: {1: (28, 40), 2: (75, 70)},
    4: {1: (90, 150), 2: (275, 308), 3: (637, 546)},
    5: {1: (297, 550), 2: (1001, 1274), 3: (2548, 2520), 4: (5508, 4488)},
}


@lru_cache(maxsize=None)
def stable_kernel_certificate(k: int) -> dict:
    """The d>=2*k branch, retaining arbitrary exterior linear forms."""
    require(k in EXPECTED_STABLE, k)
    offsets = old_offsets(k)
    forms = collections.Counter()
    row_count = raw_residual_count = maximum_bound = 0
    regression_d = 2 * k
    direct_weight_matches = 0
    for inside in factor_configurations(len(offsets), k):
        row_count += 1
        configuration = tuple(zip(offsets, inside))
        weight = small_symbolic_U(configuration)
        require((weight.l, weight.q) == (2 * k, 1), (k, inside, weight.triple()))
        maximum_bound = max(maximum_bound, max(coordinate_constants(configuration), default=0))
        vector = reachable_external_targets(k, offsets, inside)
        blocks = dict(zip(offsets, inside))
        a = len(dyck_components(blocks[0]))
        b = len(dyck_components(blocks[-1]))
        raw_residual_count += a + b
        for j in range(a):
            forms[(weight.c + j, vector)] += 1
        for q in range(1, b + 1):
            forms[(weight.c + a + q, vector)] -= 1
        direct_u = configuration_U(regression_d, offset_factors(regression_d, offsets, inside))
        require(weight.evaluate(regression_d) == direct_u,
                (k, regression_d, inside, weight.triple(), direct_u))
        direct_weight_matches += 1
    forms = clean(forms)
    expected = expected_kernel_forms(k, boundary_chi_vector(k, regression_d))
    require(forms == expected, (k, "stable kernel", forms, expected))
    require((row_count, raw_residual_count, maximum_bound) == EXPECTED_STABLE[k],
            (k, row_count, raw_residual_count, maximum_bound))
    require(maximum_bound <= 2 * k, (k, maximum_bound))
    return {
        "k": k, "proof_branch": f"d>={2 * k}: exact symbolic coordinates",
        "old_window_offsets": list(offsets),
        "new_window_offsets": list(natural_offsets(k)),
        "new_boundary_offsets": {"L": -k - 1, "T": k},
        "base_quadratic": [0, 2 * k, 1],
        "kernel_relative_constant": -k * (k - 1),
        "kernel_delta_formula": "2*k*d-k*(k-1), with d^2+2*k*d retained as the quadratic base",
        "configuration_row_count": row_count,
        "raw_signed_residual_count": raw_residual_count,
        "maximum_internal_coordinate_constant": maximum_bound,
        "symbolic_direct_regression_depth": regression_d,
        "symbolic_direct_weight_match_count": direct_weight_matches,
        "left_external_minimum_coordinate_constant": k + 2,
        "right_external_minimum_coordinate_constant": k + 1,
        "compressed_form_count": len(forms),
        "compressed_forms": form_list(forms),
        "expected_forms": form_list(expected),
        "exact_match": True,
        "arbitrary_exterior_linear_forms_retained": True,
        "finite_exterior_enumeration_used": False,
        "finite_interpolation_used": False,
    }


@lru_cache(maxsize=None)
def low_depth_kernel_certificate(k: int, d: int) -> dict:
    """A complete fixed-depth branch, still with arbitrary exterior forms."""
    require(k in EXPECTED_STABLE and type(d) is int and 1 <= d < 2 * k, (k, d))
    offsets = old_offsets(k, d)
    forms = collections.Counter()
    row_count = raw_residual_count = direct_word_matches = 0
    for inside in factor_configurations(len(offsets), k):
        row_count += 1
        factors = offset_factors(d, offsets, inside)
        u = configuration_U(d, factors)
        word = raney_rebuild(factors)
        require(depth(word) == d and raney_decomposition(word) == factors, (k, d, word))
        require(statistics(word)["U"] == u, (k, d, word, u, statistics(word)))
        direct_word_matches += 1
        blocks = dict(zip(offsets, inside))
        a = len(dyck_components(blocks[0]))
        b = len(dyck_components(blocks[-1]))
        direct_residual = signed_difference(*marked_polynomials(d, factors))
        require(direct_residual == residual_exponents(u, a, b), (k, d, inside, direct_residual))
        raw_residual_count += a + b
        vector = reachable_external_targets(k, offsets, inside, d)
        constant = u - d * d - 2 * k * d
        for j in range(a):
            forms[(constant + j, vector)] += 1
        for q in range(1, b + 1):
            forms[(constant + a + q, vector)] -= 1
    forms = clean(forms)
    chi_vector = boundary_chi_vector(k, d)
    expected = expected_kernel_forms(k, chi_vector)
    require(forms == expected, (k, d, "low-depth kernel", forms, expected))
    if k in EXPECTED_LOW and d in EXPECTED_LOW[k]:
        require((row_count, raw_residual_count) == EXPECTED_LOW[k][d],
                (k, d, row_count, raw_residual_count))
    require(len(forms) == (0 if d < k else 2), (k, d, forms))
    return {
        "k": k, "d": d, "proof_branch": "complete fixed-depth integer coordinates",
        "old_window_offsets": list(offsets),
        "new_window_offsets": list(natural_offsets(k, d)),
        "existing_new_boundaries": {
            "L": d >= k + 1, "T": d >= k,
        },
        "configuration_row_count": row_count,
        "raw_signed_residual_count": raw_residual_count,
        "direct_word_weight_and_residual_match_count": direct_word_matches,
        "base_quadratic_evaluated": [d * d + 2 * k * d],
        "kernel_delta_evaluated": 2 * k * d - k * (k - 1),
        "boundary_chi_vector": [list(entry) for entry in chi_vector],
        "compressed_form_count": len(forms),
        "compressed_forms": form_list(forms),
        "expected_forms": form_list(expected),
        "exact_match": True,
        "zero_kernel_when_both_new_boundaries_are_absent": not forms,
        "arbitrary_exterior_linear_forms_retained": True,
        "finite_exterior_enumeration_used": False,
    }


@lru_cache(maxsize=None)
def complete_kernel_certificate(k: int) -> dict:
    stable = stable_kernel_certificate(k)
    low = [low_depth_kernel_certificate(k, d) for d in range(1, 2 * k)]
    require(all(row["exact_match"] for row in low), k)
    return {
        "k": k,
        "depth_coverage": f"all d>=1: 1<=d<{2 * k} direct branches and d>={2 * k} symbolic branch",
        "stable_branch": stable,
        "low_depth_branches": low,
        "low_depth_branch_count": len(low),
        "zero_low_depth_branch_depths": [row["d"] for row in low if not row["compressed_forms"]],
        "two_term_low_depth_branch_depths": [row["d"] for row in low if row["compressed_forms"]],
        "kernel_formula": "K_k=x^(U_0+2*k*d-k*(k-1))*(1-x^(c(L)+c(T)))",
        "arbitrary_depth_and_arbitrary_exterior_proved": True,
        "arbitrary_k_generalization_proved": False,
    }


def natural_recursion_certificate(kernels) -> dict:
    """Kernel induction; only already proved lower natural identities are used."""
    proved = {0}  # total semilength zero is the trivial empty-configuration base
    rows = []
    for k in range(1, 6):
        require(k in kernels and kernels[k]["arbitrary_depth_and_arbitrary_exterior_proved"], k)
        splits = []
        for boundary_mass in range(k + 1):
            old_mass = k - boundary_mass
            if boundary_mass == 0:
                splits.append({
                    "new_boundary_total_semicount": 0,
                    "old_window_total_semicount": old_mass,
                    "method": "kernel formula; c(L)=c(T)=0",
                })
                continue
            require(old_mass in proved, (k, boundary_mass, old_mass, sorted(proved)))
            require(old_mass <= k - 1, (k, old_mass))
            splits.append({
                "new_boundary_total_semicount": boundary_mass,
                "old_window_total_semicount": old_mass,
                "method": "lower natural identity plus extension lemma",
                "lower_natural_window": f"Omega_{old_mass}",
                "contained_in_old_window": f"Omega_{k - 1}",
            })
        proved.add(k)
        rows.append({
            "k": k, "natural_window": f"Omega_{k}=[-{k + 1},{k}]",
            "boundary_mass_splits": splits,
            "all_splits_closed": True,
            "identity_proved_for_arbitrary_depth_and_exterior": True,
        })
    require(proved == set(range(6)), proved)
    return {
        "zero_mass_base": "Omega_0 at total semilength 0 is trivial; no one-particle identity is assumed as a base.",
        "extension_lemma": "If natural identities hold for every total semilength j<=m, then any larger window containing Omega_m also has the total-m identity: split off the mass in the natural subwindow and regard all other blocks as arbitrary fixed exterior.",
        "induction_rows": rows,
        "proved_natural_identity_orders": sorted(proved - {0}),
        "extended_window_identities_through_total_semicount": 5,
        "arbitrary_k_natural_identity_proved": False,
        "conditional_theorem": "If the kernel formula holds for every k>=1, the same induction proves every natural-window identity. The extension lemma then gives, for every positive depth and every total Dyck semilength, equality of the lowest-marked and return-marked polynomials on the full Raney window.",
        "conditional_general_marked_return_equality": True,
        "unconditional_general_marked_return_equality_proved": False,
        "equality_with_Q_m_d_plus_Q_m_d_plus_1_follows": False,
        "four_branch_recurrence_follows": False,
    }


OFFSETS235 = (-3, -2, -1, 0, 1, 2)
CONFIG235 = {
    "LC": ("10", "", "", "10", "", ""),
    "LR": ("10", "", "10", "", "", ""),
    "CT": ("", "", "", "10", "", "10"),
    "RT": ("", "", "10", "", "", "10"),
    "PC": ("", "10", "", "10", "", ""),
    "R1100": ("", "", "1100", "", "", ""),
    "CS": ("", "", "", "10", "10", ""),
    "PR": ("", "10", "10", "", "", ""),
    "C1100": ("", "", "", "1100", "", ""),
    "RS": ("", "", "10", "", "10", ""),
    "CR": ("", "", "10", "10", "", ""),
    "R1010": ("", "", "1010", "", "", ""),
    "C1010": ("", "", "", "1010", "", ""),
}
PAIR_SPECS235 = (
    ("left_boundary", "LC", "LR", 0, 1),
    ("right_boundary", "CT", "RT", 0, 1),
    ("primitive_R_to_PC", "PC", "R1100", 0, 1),
    ("P_and_S_exchange", "CS", "PR", 0, 1),
    ("primitive_C_to_RS", "C1100", "RS", 0, 1),
    ("split_R_first", "CR", "R1010", 0, 1),
    ("split_R_second", "C1010", "R1010", 0, 2),
    ("split_C_second", "C1010", "CR", 1, 2),
)
CENTRAL_CYCLE_SPECS = (
    ("left_boundary", "1010", 2, 1, "L"),
    ("right_boundary", "1010", 2, 1, "T"),
    ("primitive_C_to_RS", "110010", 2, 1, ""),
    ("split_R_first", "101010", 2, 1, ""),
    ("split_R_second", "101010", 3, 1, ""),
    ("split_C_second", "101010", 3, 2, ""),
)


def primitive_cycle(word: str, j: int) -> str:
    components = dyck_components(word)
    require(type(j) is int and 1 <= j <= len(components), (word, j))
    A = components[j - 1][1:-1]
    return "".join(components[j:]) + "0" + "".join(components[:j - 1]) + "1" + A


def cycle_state(word: str, r: int) -> tuple[str, str, str]:
    components = dyck_components(word)
    require(1 <= r <= len(components), (word, r))
    special = components[r - 1]
    require(len(special) >= 2 and special[0] == "1" and special[-1] == "0", (word, r))
    C = "".join(components[:r - 1])
    S = special[1:-1]
    R = "".join(components[r:])
    require(word == C + "1" + S + "0" + R, (word, r))
    return R, C, S


def central_configuration(word: str, r: int, common: str) -> tuple[str, ...]:
    R, C, S = cycle_state(word, r)
    config = ["", "", R, C, S, ""]
    if common == "L":
        config[0] = "10"
    elif common == "T":
        config[5] = "10"
    else:
        require(common == "", common)
    return tuple(config)


def weight235(name: str) -> Quadratic:
    return small_symbolic_U(zip(OFFSETS235, CONFIG235[name]))


def exponent235(name: str, mark: int) -> tuple[int, int, int]:
    weight = weight235(name)
    return (weight.c + mark, weight.l, weight.q)


def orbit_H(word: str, r: int, context: str = "") -> list[int]:
    config = list(central_configuration(word, r, ""))
    if context == "P":
        config[1] = "10"
    else:
        require(context == "", context)
    weight = small_symbolic_U(zip(OFFSETS235, config))
    require((weight.l, weight.q) == (4, 1), (word, r, context, weight.triple()))
    return [weight.c - r, 4, 1]


@lru_cache(maxsize=None)
def two_particle_structure_certificate() -> dict:
    pair_specs = {row[0]: row for row in PAIR_SPECS235}
    pair_rows = []
    for name, left, right, alpha, beta in PAIR_SPECS235:
        source = exponent235(left, alpha)
        target = exponent235(right, beta)
        require(source == target, (name, source, target))
        pair_rows.append({
            "pair": name, "positive_configuration": left,
            "negative_configuration": right, "alpha": alpha, "beta": beta,
            "source_exponent_c_l_q": list(source),
            "target_exponent_c_l_q": list(target),
            "exact_weight_identity": True,
        })
    cycle_rows = []
    for name, word, r, s, common in CENTRAL_CYCLE_SPECS:
        _, left, right, alpha, beta = pair_specs[name]
        require(central_configuration(word, r, common) == CONFIG235[left],
                (name, "source", word, r, common))
        require(central_configuration(word, s, common) == CONFIG235[right],
                (name, "target", word, s, common))
        require((alpha, beta) == (s - 1, r - 1), (name, alpha, beta, r, s))
        for state in (r, s):
            R, C, S = cycle_state(word, state)
            require(primitive_cycle(word, state) == R + "0" + C + "1" + S,
                    (name, word, state))
            require(statistics(primitive_cycle(word, state))["U"] ==
                    statistics(word)["U"] + state, (name, word, state))
        source = exponent235(left, alpha)
        target = exponent235(right, beta)
        require(source == target, (name, source, target))
        cycle_rows.append({
            "pair": name, "D": word, "positive_state_r": r,
            "positive_component_s": s, "negative_state": s,
            "negative_component_t": r, "common_context": common or "none",
            "positive_alpha_s_minus_1": alpha,
            "negative_beta_r_minus_1": beta,
            "embedded_cycle_exponent_c_l_q": list(source),
            "embedded_H_c_l_q": [source[0] - (r + s - 1), source[1], source[2]],
            "primitive_cycle_word_and_weight_law_checked": True,
            "exact_pair_generated": True,
        })
    cross_rows = []
    for name, natural, actual in (
            ("primitive_R_to_PC", "PR", "R1100"),
            ("P_and_S_exchange", "R1100", "PR")):
        _, left, right, alpha, beta = pair_specs[name]
        require(right == actual, (name, right, actual))
        source = exponent235(left, alpha)
        natural_target = exponent235(natural, 1)
        actual_target = exponent235(actual, beta)
        require(source != natural_target, (name, source, natural_target))
        require(source == actual_target, (name, source, actual_target))
        cross_rows.append({
            "pair": name, "positive_configuration": left,
            "natural_cycle_target": natural, "actual_cross_repair_target": actual,
            "source_exponent_c_l_q": list(source),
            "natural_target_exponent_c_l_q": list(natural_target),
            "actual_target_exponent_c_l_q": list(actual_target),
            "natural_cycle_weight_matches": False,
            "cross_repair_weight_matches": True,
        })
    require(cross_rows[0]["natural_cycle_target"] == cross_rows[1]["actual_cross_repair_target"], cross_rows)
    require(cross_rows[1]["natural_cycle_target"] == cross_rows[0]["actual_cross_repair_target"], cross_rows)
    slope_rows = []
    for word, context in (("101010", ""), ("110010", ""), ("101100", ""), ("1010", "P")):
        values = [orbit_H(word, r, context) for r in range(1, len(dyck_components(word)) + 1)]
        slope_rows.append({
            "D": word, "left_P_context": context == "P",
            "H_c_l_q_by_r": values,
            "H_is_constant": len({tuple(value) for value in values}) == 1,
            "successive_H_constant_jumps": [values[i + 1][0] - values[i][0]
                                             for i in range(len(values) - 1)],
        })
    require([row["H_is_constant"] for row in slope_rows] == [True, True, False, False], slope_rows)
    require(slope_rows[2]["successive_H_constant_jumps"] == [1], slope_rows)
    require(slope_rows[3]["successive_H_constant_jumps"] == [-1], slope_rows)
    return {
        "eight_pair_weight_rows": pair_rows,
        "central_primitive_cycle_rows": cycle_rows,
        "central_cycle_pair_count": len(cycle_rows),
        "cross_repair_rows": cross_rows,
        "cross_repair_pair_count": len(cross_rows),
        "cross_repair_targets_are_swapped": True,
        "orbit_H_definition": "H_E(D,r)=U_E(D,r)-r; a natural (r,s) positive/(s,r) negative cycle pair requires H_E(D,r)=H_E(D,s).",
        "orbit_slope_diagnostics": slope_rows,
        "simple_global_rotation_reversal_complement_rule_found": False,
        "route_negation_scope": "The inspected global word symmetries and joint-cut rotations do not generate all eight pairs. This rejects those specific explanations, not primitive-component rearrangements or generating-function proofs.",
        "arbitrary_particle_pairing_theorem_claimed": False,
    }


ROOT = Path(__file__).resolve().parents[1]
DEFAULT_WITNESS = ROOT / "见证" / "运输" / "oblomkov-raney-kernel-recursion.json"
ROUND = 236
SECTION = 242


def build_analysis() -> dict:
    kernels = {k: complete_kernel_certificate(k) for k in range(1, 6)}
    recursion = natural_recursion_certificate(kernels)
    structure = two_particle_structure_certificate()
    stable_rows = [kernels[k]["stable_branch"] for k in range(1, 6)]
    low_rows = [row for k in range(1, 6) for row in kernels[k]["low_depth_branches"]]
    return {
        "metadata": {
            "witness_kind": "oblomkov-raney-kernel-recursion-round236-v1",
            "round": ROUND, "section": SECTION, "date": "2026-12-12",
            "title": "Raney kernel defects and the five-level recursive interface",
            "construction_reads_target_coefficients": False,
            "target_file_read": False, "saved_target_compared": False,
            "solver_used": False, "external_symbolic_package_used_in_certificate": False,
            "old_formal_witnesses_modified": False,
            "github_uploaded": False, "update_package_created": False,
            "full_repository_tests_run": False, "next_round_started": False,
            "natural_area_partner_constructed": False, "original_problem_solved": False,
            "general_marginal_theorem_proved": False, "U_depth_recurrence_proved": False,
            "general_q_Raney_identities_proved": False,
            "kernel_formula_proved_through_k": 5,
            "natural_window_identities_proved_through_k": 5,
            "marked_return_polynomial_equality_proved_through_total_semicount": 5,
            "three_particle_natural_window_identity_proved": True,
            "conditional_recursive_interface_theorem_proved": True,
            "general_recursive_interface_proved": False,
            "arbitrary_k_kernel_formula_proved": False,
            "arbitrary_particle_window_law_proved": False,
            "general_marked_return_polynomial_equality_proved": False,
            "arbitrary_k_inclusion_minimality_proved": False,
            "old_position_necessity_for_arbitrary_k_proved": False,
        },
        "arbitrary_order_results_within_proved_scope": {
            "single_configuration_residual": "For a=c(C), b=c(R), the signed residual of one configuration is x^U([a]_x-x^(a+1)[b]_x): positive exponents U+j for 0<=j<a and negative exponents U+a+q for 1<=q<=b.",
            "kernel_formula": "For each 1<=k<=5, every positive depth and every fixed exterior, K_k=x^(U_0+2kd-k(k-1))*(1-x^(c(L)+c(T))). Missing boundaries contribute zero components.",
            "external_coordinate_barrier": "After writing internal and external coordinates as -d+c and -d+e, left crossings target e=c,c+1 with e>=k+2 reachable, and right crossings target e=c,c-1 with e>=k+1 reachable. The entire old-window residual compresses to the empty positive form and the negative form using only L_(k+2) and R_(k+1).",
            "geometric_delta": "delta_k=2kd-k(k-1) is the sum 2d+(2d-2)+...+(2d-2k+2), realized by successive 10 blocks at C,D_(d+1),...,D_(d+k-1), with no mutual crossings.",
            "natural_window_identities": "For every 1<=k<=5, Omega_k=[-k-1,k] is a universal identity window at internal total Dyck semilength k, for arbitrary positive depth and arbitrary fixed exterior. By the extension lemma, the two marked polynomials on the full Raney window are equal for every total semilength m<=5.",
            "extension_and_conditional_recursion": "The extension lemma and kernel induction are proved. If the kernel formula holds for all k, then all natural identities and the general lowest-marked/return-marked polynomial equality follow; this is conditional, not an arbitrary-k theorem.",
            "two_particle_structure": "Six of the eight round-235 pairs are generated by central primitive-component cycles; the other two are exact cross repairs obtained by swapping their natural targets. Orbit-H jumps diagnose the failed natural weights.",
            "proof_location": "文档/定理/OblomkovRaney核缺陷与五层递归.md, Theorems 242.1--242.5",
        },
        "kernel_certificates": [kernels[k] for k in range(1, 6)],
        "natural_recursion_certificate": recursion,
        "two_particle_structure_certificate": structure,
        "evidence_summary": {
            "stable_certificate_rows": [row["configuration_row_count"] for row in stable_rows],
            "stable_raw_signed_residuals": [row["raw_signed_residual_count"] for row in stable_rows],
            "stable_maximum_coordinate_constants": [row["maximum_internal_coordinate_constant"] for row in stable_rows],
            "stable_compressed_form_counts": [row["compressed_form_count"] for row in stable_rows],
            "low_depth_certificate_count": len(low_rows),
            "low_depth_row_counts": [[row["k"], row["d"], row["configuration_row_count"]]
                                     for row in low_rows],
            "low_depth_raw_residual_counts": [[row["k"], row["d"], row["raw_signed_residual_count"]]
                                              for row in low_rows],
            "zero_low_depth_branches": [[row["k"], row["d"]] for row in low_rows
                                        if not row["compressed_forms"]],
            "all_low_depth_branches_have_zero_or_two_forms": all(
                len(row["compressed_forms"]) in (0, 2) for row in low_rows),
            "arbitrary_exterior_enumeration_used_in_any_kernel_certificate": False,
            "central_cycle_pairs": structure["central_cycle_pair_count"],
            "cross_repair_pairs": structure["cross_repair_pair_count"],
            "arbitrary_k_kernel_remains_conjectural": True,
            "general_q_Raney_candidates_remain_unproved": True,
            "finite_computation_is_not_arbitrary_k_proof": True,
        },
        "scope_boundary": "The kernel formula and natural-window identities are proved only for 1<=k<=5. The all-k statement is conditional on the still-unproved all-k kernel formula. No inclusion-minimality or old-position necessity is claimed for arbitrary k. Even the conditional marked-polynomial equality would not by itself identify either sum with Q_(m,d)+Q_(m,d+1), prove the four-branch recurrence, construct an area partner, or solve the original problem. No package, upload, full-repository test run, or round 237 is claimed.",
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
