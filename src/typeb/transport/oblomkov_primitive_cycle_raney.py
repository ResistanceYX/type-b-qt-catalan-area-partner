"""Round 229: canonical Raney factors and the primitive-component cycle.

Arbitrary-order results are the first-descent/last-ascent Dyck factorization,
the explicit cycle between return-marked Dyck words and depth-one words, and
consequently candidate 234.A at d=0.  General-depth q-Raney identities remain
open.  All constructions are generated from balanced words; no saved target or
solver is used.
"""
from __future__ import annotations

import argparse
import collections
from functools import lru_cache
import hashlib
import json
from pathlib import Path
import sys

from .oblomkov_valley_inverse_rotation import (
    depth, heights, layer_distributions, minimum_cuts, statistics, words,
)
from .oblomkov_marked_return_raney import (
    add_poly, binomial, canonical_bytes, layer_size, q_integer,
    require, return_decomposition_certificate, shifted, sparse,
    update_digest, VerificationError, zero_cuts,
)

ROOT = Path(__file__).resolve().parents[3]
DEFAULT_WITNESS = ROOT / "见证" / "运输" / "oblomkov-primitive-cycle-raney.json"
ROUND = 229
SECTION = 235
CENSUS_ORDERS = tuple(range(1, 12))


@lru_cache(maxsize=None)
def dyck_words(n: int) -> tuple[str, ...]:
    return tuple(word for word in words(n) if depth(word) == 0)


@lru_cache(maxsize=None)
def dyck_components(word: str) -> tuple[str, ...]:
    """Primitive components, including the empty-word case."""
    require(depth(word) == 0, word)
    cuts = zero_cuts(word)
    return tuple(word[cuts[i]:cuts[i + 1]] for i in range(len(cuts) - 1))


def raney_decomposition(word: str) -> tuple[str, ...]:
    """Return D_0,...,D_(2d), using first descents and last ascents."""
    h = heights(word)
    d = -min(h)
    if d == 0:
        return (word,)
    cuts = [h.index(-k) - 1 for k in range(1, d + 1)]
    for k in range(d, 0, -1):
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
    require(len(factors) == 2 * d + 1, (word, d, cuts, factors))
    require(all(depth(factor) == 0 for factor in factors), (word, factors))
    require(raney_rebuild(factors) == word, (word, factors))
    return tuple(factors)


def raney_rebuild(factors) -> str:
    """Rebuild a balanced word from 2d+1 Dyck factors."""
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


def raney_certificate(word: str) -> dict:
    d = depth(word)
    factors = raney_decomposition(word)
    central_components = dyck_components(factors[d])
    alpha = len(minimum_cuts(word))
    require(alpha == len(central_components) + 1,
            (word, alpha, factors, central_components))
    return {
        "word": word, "depth": d, "factors": factors,
        "central_components": len(central_components), "alpha": alpha,
    }


def primitive_cycle(word: str, j: int) -> str:
    """Psi(C_1...C_c,j)=C_(j+1)...C_c 0 C_1...C_(j-1) 1 A."""
    components = dyck_components(word)
    require(type(j) is int and 1 <= j <= len(components), (word, j))
    A = components[j - 1][1:-1]
    return "".join(components[j:]) + "0" + "".join(components[:j - 1]) + "1" + A


def primitive_cycle_inverse(word: str) -> tuple[str, int]:
    """Recover (L(1A0)R,#components(L)+1) from R0L1A."""
    require(depth(word) == 1, word)
    R, L, A = raney_decomposition(word)
    j = len(dyck_components(L)) + 1
    dyck = L + "1" + A + "0" + R
    require(depth(dyck) == 0, (word, dyck))
    require(primitive_cycle(dyck, j) == word, (word, dyck, j))
    return dyck, j


def cycle_certificate(word: str, j: int) -> dict:
    image = primitive_cycle(word, j)
    source_stats = statistics(word)
    image_stats = statistics(image)
    inverse, inverse_j = primitive_cycle_inverse(image)
    require((inverse, inverse_j) == (word, j), (word, j, image, inverse, inverse_j))
    require(depth(image) == 1, (word, j, image))
    require(image_stats["dinv1"] == source_stats["dinv1"],
            (word, j, image, source_stats, image_stats))
    require(image_stats["A_minus"] == source_stats["A_minus"] + j,
            (word, j, image, source_stats, image_stats))
    require(image_stats["U"] == source_stats["U"] + j,
            (word, j, image, source_stats, image_stats))
    return {
        "dyck": word, "j": j, "image": image,
        "source_U": source_stats["U"], "image_U": image_stats["U"],
        "dinv": source_stats["dinv1"],
        "source_A_minus": source_stats["A_minus"],
        "image_A_minus": image_stats["A_minus"],
    }


def direct_central_lift(word: str, j: int = 1) -> str:
    """Rejected general-depth extension: only replace the central Dyck factor."""
    d = depth(word)
    factors = list(raney_decomposition(word))
    central = primitive_cycle(factors[d], j)
    factors[d:d + 1] = raney_decomposition(central)
    return raney_rebuild_at_depth(factors, d + 1)


def raney_rebuild_at_depth(factors, d: int) -> str:
    factors = tuple(factors)
    require(len(factors) == 2 * d + 1, (d, factors))
    require(all(depth(factor) == 0 for factor in factors), factors)
    answer = ""
    for i in range(d):
        answer += factors[i] + "0"
    answer += factors[d]
    for i in range(d):
        answer += "1" + factors[d + i + 1]
    return answer


def convolution(left: collections.Counter, right: collections.Counter) -> collections.Counter:
    answer = collections.Counter()
    for a, value_a in left.items():
        for b, value_b in right.items():
            answer[a + b] += value_a * value_b
    return +answer


def order_census(n: int, layers, previous_layers) -> dict:
    decomposition_digest = hashlib.sha256()
    cycle_digest = hashlib.sha256()
    alpha_layers = [collections.Counter() for _ in range(n + 1)]
    return_layers = [collections.Counter() for _ in range(n + 1)]
    depth_rows = []
    total_alpha = total_return = 0
    for word in words(n):
        row = raney_certificate(word)
        d = row["depth"]
        update_digest(decomposition_digest, [word, list(row["factors"])])
        U = statistics(word)["U"]
        for j in range(row["alpha"]):
            alpha_layers[d][U + j] += 1
        total_alpha += row["alpha"]
        if d >= 1:
            ret = return_decomposition_certificate(word)
            for j in range(ret["components"] + 1):
                return_layers[d][U + ret["M"] - 1 + j] += 1
            total_return += ret["components"] + 1
    for d in range(n + 1):
        expected_size = layer_size(n, d)
        require(sum(layers[d].values()) == expected_size, (n, d))
        target = collections.Counter(layers[d])
        if d < n:
            add_poly(target, layers[d + 1])
        require(alpha_layers[d] == target, (n, d, "alpha candidate"))
        if d >= 1:
            require(return_layers[d] == target, (n, d, "return candidate"))
        depth_rows.append({
            "depth": d, "words": expected_size,
            "Q": sparse(layers[d]),
            "alpha_marked_polynomial": sparse(alpha_layers[d]),
            "return_marked_polynomial": sparse(return_layers[d]),
            "target_Q_d_plus_Q_d1": sparse(target),
            "alpha_candidate_matches": alpha_layers[d] == target,
            "return_candidate_matches": d >= 1 and return_layers[d] == target,
        })

    cycle_images = {}
    base_marked = collections.Counter()
    depth1_actual = collections.Counter(layers[1]) if n >= 1 else collections.Counter()
    for dyck in dyck_words(n):
        U = statistics(dyck)["U"]
        base_marked[U] += 1  # j=0 is the unraised Dyck word itself.
        for j in range(1, len(dyck_components(dyck)) + 1):
            row = cycle_certificate(dyck, j)
            image = row["image"]
            require(image not in cycle_images, (n, dyck, j, image, cycle_images.get(image)))
            cycle_images[image] = (dyck, j)
            base_marked[U + j] += 1
            update_digest(cycle_digest, [dyck, j, image])
    expected_images = {word for word in words(n) if depth(word) == 1}
    require(set(cycle_images) == expected_images, (n, "cycle image set"))
    cycle_poly = collections.Counter()
    for image, (dyck, j) in cycle_images.items():
        cycle_poly[statistics(image)["U"]] += 1
        require(statistics(image)["U"] == statistics(dyck)["U"] + j,
                (image, dyck, j))
    require(cycle_poly == depth1_actual, (n, "cycle polynomial"))
    base_target = collections.Counter(layers[0])
    if n >= 1:
        add_poly(base_target, layers[1])
    require(base_marked == base_target, (n, "proved d=0 identity"))
    return {
        "order": n, "balanced_words": len(words(n)), "dyck_words": len(dyck_words(n)),
        "raney_decomposition_digest": decomposition_digest.hexdigest(),
        "primitive_cycle_digest": cycle_digest.hexdigest(),
        "primitive_cycle_records": len(cycle_images),
        "alpha_marked_records": total_alpha, "return_marked_records": total_return,
        "proved_d0_marked_polynomial": sparse(base_marked),
        "proved_d0_target_polynomial": sparse(base_target),
        "depth1_cycle_polynomial": sparse(cycle_poly),
        "layers": depth_rows,
    }


def build_analysis() -> dict:
    layers = {n: layer_distributions(n) for n in range(12)}
    censuses = [order_census(n, layers[n], layers[n - 1]) for n in CENSUS_ORDERS]
    plain = collections.Counter()
    for k in range(1, 3):
        plain += convolution(layers[k][0], layers[2 - k][0])
    require(plain != layers[2][1], (plain, layers[2][1]))
    central_failures = []
    for word in ("100101", "011001"):
        image = direct_central_lift(word)
        source_U = statistics(word)["U"]
        image_U = statistics(image)["U"]
        require(depth(image) == depth(word) + 1, (word, image))
        require(image_U != source_U + 1, (word, image, source_U, image_U))
        central_failures.append({
            "source": word, "image": image, "source_U": source_U,
            "image_U": image_U, "actual_U_delta": image_U - source_U,
            "required_U_delta": 1,
        })
    return {
        "metadata": {
            "witness_kind": "oblomkov-primitive-cycle-raney-round229-v1",
            "round": ROUND, "section": SECTION, "date": "2026-12-12",
            "title": "Canonical Raney factors and the return-component cycle proving the d=0 q-Raney base",
            "construction_reads_target_coefficients": False,
            "target_file_read": False, "saved_target_compared": False,
            "solver_used": False, "old_formal_witnesses_modified": False,
            "github_uploaded": False, "update_package_created": False,
            "full_repository_tests_run": False, "next_round_started": False,
            "natural_area_partner_constructed": False, "original_problem_solved": False,
            "general_marginal_theorem_proved": False, "U_depth_recurrence_proved": False,
            "canonical_Raney_factorization_proved": True,
            "primitive_component_cycle_and_weight_law_proved": True,
            "alpha_q_Raney_d0_proved": True,
            "general_q_Raney_identities_proved": False,
            "general_depth_primitive_cycle_proved": False,
        },
        "arbitrary_order_results": {
            "Raney_factorization": "Every depth-d balanced word is uniquely D_0 0 D_1 0...0 D_d 1 D_(d+1) 1...1 D_(2d), with all D_i Dyck; descents are first passages to new minima and ascents are last passages away from them.",
            "central_components": "The minimum-vertex number alpha(w) equals c(D_d)+1 for every depth d, including d=0.",
            "unweighted_generating_function": "W_d(u)=u^d C(u)^(2d+1), hence W_(d+1)=(C-1)W_d.",
            "primitive_cycle": "For D=C_1...C_c and C_j=1A0, Psi(D,j)=C_(j+1)...C_c 0 C_1...C_(j-1) 1 A; its inverse sends R0L1A to L(1A0)R with j=c(L)+1.",
            "weight_law": "Psi preserves dinv_1 and increases A^- by exactly j=c(L)+1, hence U(Psi(D,j))=U(D)+j for arbitrary order.",
            "proved_base": "sum_D x^U(D)[c(D)+1]_x=Q_(m,0)+Q_(m,1); equivalently Q_(m,1)=sum_D x^(U(D)+1)[c(D)]_x.",
            "proof_location": "文档/定理/Oblomkov本原分量循环与Raney基底.md, Theorems 235.1--235.3",
        },
        "finite_censuses": censuses,
        "plain_first_return_convolution_counterexample": {
            "m": 2, "d": 0, "actual_Q_2_1": sparse(layers[2][1]),
            "plain_convolution": sparse(plain),
            "uniform_shift_possible": False,
        },
        "direct_central_lift_counterexamples": central_failures,
        "evidence_summary": {
            "orders": list(CENSUS_ORDERS),
            "balanced_words": sum(row["balanced_words"] for row in censuses),
            "dyck_words": sum(row["dyck_words"] for row in censuses),
            "primitive_cycle_records": sum(row["primitive_cycle_records"] for row in censuses),
            "alpha_marked_records": sum(row["alpha_marked_records"] for row in censuses),
            "return_marked_records": sum(row["return_marked_records"] for row in censuses),
            "both_general_depth_candidates_hold_coefficientwise_through_order": 11,
            "finite_computation_is_not_general_proof": True,
            "target_two_step_recurrence_remains_unproved": True,
            "general_marginal_remains_unresolved": True,
        },
        "scope_boundary": "The Raney factorization, primitive-component cycle, weight law, and d=0 alpha q-Raney identity are arbitrary-order results. Both general-depth q-Raney identities are only finite checks through order 11. Direct central replacement and plain Catalan convolution are rejected constructions, not proofs of impossibility for other maps. The four-branch recursion, general U/area marginal, natural area partner, actual second statistic, saved target, complete decomposition, and original problem remain unresolved.",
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
