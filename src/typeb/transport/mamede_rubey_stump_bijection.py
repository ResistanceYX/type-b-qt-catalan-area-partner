#!/usr/bin/env python3
"""Round 182: Mamede bijectivity through Rubey--Stump uniqueness.

The proof uses Mamede's forward NC/triple lemma and Rubey--Stump's unique
noncrossing/nonnesting partition for each opener--closer configuration.  A
signed coordinate involution identifies the two literature conventions.  The
printed inverse construction g is neither called nor repaired.  No saved q,t
target, partner candidate, second exponent, or solver is consulted.
"""
from __future__ import annotations

import argparse
import hashlib
import itertools
import json
import math
import sys
from pathlib import Path

from typeb.transport import kreweras_dual_area as kd
from typeb.transport import mamede_rank_one_area as rank1
from typeb.transport import mamede_rank_three_area as previous
from typeb.transport import mamede_arbitrary_rank_area as area

ROOT = Path(__file__).resolve().parents[3]
DEFAULT_WITNESS = ROOT / "见证" / "运输" / "mamede-rubey-stump-bijection.json"
EXHAUSTIVE_MAX_ORDER = 6
FORMULA_REPLAY_ORDERS = (1, 2, 3, 6, 20)


class VerificationError(ValueError):
    """A coordinate, partition, bijection, or witness check failed."""


def require(condition: bool, message: object) -> None:
    if condition:
        return
    raise VerificationError(message)


def canonical_bytes(value: object) -> bytes:
    return (json.dumps(value, ensure_ascii=False, sort_keys=True,
                       separators=(",", ":")) + "\n").encode("utf-8")


def choose(n: int, k: int) -> int:
    return math.comb(n, k) if 0 <= k <= n else 0


def reverse_index(n: int, i: int) -> int:
    require(type(n) is int and n >= 1 and type(i) is int and 1 <= i <= n, (n, i))
    return n + 1 - i


def rho_label(n: int, x: int) -> int:
    """Signed coordinate rho: positive i maps to -R(i), and rho(0)=0."""
    require(type(x) is int and -n <= x <= n, (n, x))
    if x == 0:
        return 0
    return x - n - 1 if x > 0 else n + 1 + x


def sigma_label(n: int, x: int) -> int:
    """Index reversal Q on signed labels, without an additional sign change."""
    require(type(x) is int and -n <= x <= n, (n, x))
    if x == 0:
        return 0
    return reverse_index(n, x) if x > 0 else -reverse_index(n, -x)


def canonical_partition(blocks) -> tuple[tuple[int, ...], ...]:
    answer = []
    for block in blocks:
        require(type(block) is frozenset or type(block) is set, block)
        require(block and 0 not in block, block)
        answer.append(tuple(sorted(block)))
    require(len({frozenset(block) for block in answer}) == len(answer), answer)
    return tuple(sorted(answer))


def cycle_partition(w: tuple[int, ...]) -> tuple[tuple[int, ...], ...]:
    """Full centrally symmetric B-partition given by signed cycles."""
    n = kd.validate_signed_permutation(w)
    blocks = []
    for cycle in previous.positive_cycles(w):
        block = set(cycle)
        negative = {-x for x in block}
        if negative == block:
            blocks.append(frozenset(block))
        else:
            blocks.extend((frozenset(block), frozenset(negative)))
    partition = canonical_partition(blocks)
    require(sorted(abs(x) for block in partition for x in block)
            == sorted([i for i in range(1, n + 1) for _ in (0, 1)]), (n, w, partition))
    for block in partition:
        require(frozenset(-x for x in block) in
                {frozenset(other) for other in partition}, (w, block, partition))
    return partition


def transform_partition(n: int, partition, label_map) -> tuple[tuple[int, ...], ...]:
    return canonical_partition(frozenset(label_map(n, x) for x in block)
                               for block in partition)


def augmented_blocks(partition):
    for block in partition:
        value = set(block)
        if frozenset(-x for x in block) == frozenset(block):
            value.add(0)
        yield value


def rs_openers_closers(n: int, partition) -> tuple[frozenset[int], frozenset[int]]:
    """Rubey--Stump positive nonmaximal/nonminimal elements in nesting order."""
    order = list(range(1, n + 1)) + [0] + list(range(-n, 0))
    position = {x: i for i, x in enumerate(order)}
    openers, closers = set(), set()
    for block in augmented_blocks(partition):
        chain = sorted(block, key=position.__getitem__)
        openers.update(x for x in chain if x > 0 and x != chain[-1])
        closers.update(x for x in chain if x > 0 and x != chain[0])
    return frozenset(openers), frozenset(closers)


def reversed_set(n: int, values) -> frozenset[int]:
    return frozenset(reverse_index(n, i) for i in values)


def triple_predicted_rs_configuration(n: int, w: tuple[int, ...]):
    """Block-wise translation of Mamede's triple after the rho interface."""
    op, cl, tr = previous.opener_closer_transient(w)
    predicted_o = reversed_set(n, (cl - op) | tr)
    predicted_c = reversed_set(n, (op - cl) | tr)
    actual = rs_openers_closers(n, transform_partition(
        n, cycle_partition(w), rho_label))
    require(actual == (predicted_o, predicted_c), (n, w, actual, predicted_o, predicted_c))
    return actual


def athanasiadis_root(n: int, root) -> tuple:
    """Q-image in the convention e_i-e_j (i<j), with simple root e_n."""
    kind, i, j = root
    if kind == "short":
        return "short", reverse_index(n, i), 0
    a, b = sorted((reverse_index(n, i), reverse_index(n, j)))
    return ("difference" if kind == "difference" else "sum"), a, b


def athanasiadis_coordinates(n: int, root) -> tuple[int, ...]:
    kind, a, b = root
    if kind == "short":
        require(b == 0 and 1 <= a <= n, (n, root))
        return tuple(int(k + 1 >= a) for k in range(n))
    require(1 <= a < b <= n, (n, root))
    if kind == "difference":
        return tuple(int(a <= k + 1 < b) for k in range(n))
    require(kind == "sum", (n, root))
    return tuple(1 if a <= k + 1 < b else 2 if b <= k + 1 else 0
                 for k in range(n))


def coordinatewise_leq(left, right) -> bool:
    return all(a <= b for a, b in zip(left, right))


def geometrically_noncrossing(n: int, partition) -> bool:
    """Direct Reiner/Rubey--Stump alternating-block test in crossing order."""
    order = list(range(1, n + 1)) + list(range(-1, -n - 1, -1))
    owner = {}
    for index, block in enumerate(partition):
        for x in block:
            owner[x] = index
    for a, b, c, d in itertools.combinations(order, 4):
        if owner[a] == owner[c] and owner[b] == owner[d] and owner[a] != owner[b]:
            return False
    return True


def coordinate_formula_replay(n: int) -> dict:
    m_nn = list(range(-n, 0)) + [0] + list(range(1, n + 1))
    rs_nn = list(range(1, n + 1)) + [0] + list(range(-n, 0))
    require([rho_label(n, x) for x in m_nn] == rs_nn, n)
    m_nc = list(range(-1, -n - 1, -1)) + list(range(1, n + 1))
    rs_nc = list(range(1, n + 1)) + list(range(-1, -n - 1, -1))
    require([sigma_label(n, x) for x in m_nc] == list(reversed(rs_nc)), n)
    roots = rank1.positive_roots(n)
    images = {root: athanasiadis_root(n, root) for root in roots}
    require(len(set(images.values())) == len(roots), n)
    source_coordinates = {root: rank1.simple_coordinates(n, root) for root in roots}
    target_coordinates = {root: athanasiadis_coordinates(n, images[root]) for root in roots}
    pairs = 0
    for left in roots:
        for right in roots:
            require(coordinatewise_leq(source_coordinates[left], source_coordinates[right])
                    == coordinatewise_leq(target_coordinates[left], target_coordinates[right]),
                    (n, left, right))
            pairs += 1
    return {"order": n, "positive_roots": len(roots),
            "root_order_pairs_checked": pairs,
            "nn_order_sent_to_rs_order": True,
            "nc_order_sent_to_reversed_rs_order": True}


def verify_order(n: int) -> dict:
    require(type(n) is int and 1 <= n <= EXHAUSTIVE_MAX_ORDER, n)
    nn_by_key = {}
    pending = []
    images = set()
    naive_mismatches = 0
    rank_counts = []
    triple_checks = 0
    rho_sigma_checks = 0
    for rank in range(n + 1):
        antichains = previous.antichains_of_rank(n, rank)
        require(len(antichains) == choose(n, rank) ** 2, (n, rank, len(antichains)))
        rank_counts.append([rank, len(antichains)])
        for alpha in antichains:
            u = previous.product_roots(n, alpha)
            image = area.mamede_map(n, alpha)
            v = previous.product_roots(n, image)
            require(kd.is_noncrossing(v) and kd.reflection_length(v) == rank,
                    (n, alpha, image, v))
            require(previous.opener_closer_transient(u)
                    == previous.opener_closer_transient(v), (n, alpha, v))
            triple_checks += 1
            partition_u = cycle_partition(u)
            partition_v = cycle_partition(v)
            rho_u = transform_partition(n, partition_u, rho_label)
            rho_v = transform_partition(n, partition_v, rho_label)
            require(rho_u == transform_partition(n, partition_u, sigma_label),
                    (n, u, "rho and Q differ on a centrally symmetric partition"))
            require(rho_v == transform_partition(n, partition_v, sigma_label),
                    (n, v, "rho and Q differ on a centrally symmetric partition"))
            rho_sigma_checks += 2
            key_u = triple_predicted_rs_configuration(n, u)
            key_v = triple_predicted_rs_configuration(n, v)
            require(key_u == key_v, (n, alpha, key_u, key_v))
            transformed_roots = tuple(athanasiadis_root(n, root) for root in alpha)
            for left, right in itertools.combinations(transformed_roots, 2):
                a = athanasiadis_coordinates(n, left)
                b = athanasiadis_coordinates(n, right)
                require(not coordinatewise_leq(a, b) and not coordinatewise_leq(b, a),
                        (n, alpha, left, right))
            require(geometrically_noncrossing(n, rho_v), (n, alpha, v, rho_v))
            require(key_u not in nn_by_key, (n, "duplicate NN configuration", key_u))
            nn_by_key[key_u] = rho_u
            pending.append((alpha, key_u, rho_v, v))
            naive_mismatches += (rs_openers_closers(n, partition_u)
                                 != rs_openers_closers(n, partition_v))
            images.add(v)
    all_nc = kd.nc_elements(n)
    require(len(all_nc) == choose(2 * n, n), (n, len(all_nc)))
    nc_by_key = {}
    for w in all_nc:
        partition = cycle_partition(w)
        transformed = transform_partition(n, partition, rho_label)
        require(transformed == transform_partition(n, partition, sigma_label),
                (n, w, "rho and Q differ on an NC partition"))
        require(geometrically_noncrossing(n, transformed), (n, w, transformed))
        key = triple_predicted_rs_configuration(n, w)
        require(key not in nc_by_key, (n, "duplicate NC configuration", key))
        nc_by_key[key] = transformed
        rho_sigma_checks += 1
    require(set(nn_by_key) == set(nc_by_key),
            (n, "NN/NC configuration sets differ", set(nn_by_key) ^ set(nc_by_key)))
    for alpha, key, rho_v, v in pending:
        require(nc_by_key[key] == rho_v, (n, alpha, "RS unique NC mismatch"))
    require(images == set(all_nc), (n, "incomplete forward NC image"))
    total = len(pending)
    return {
        "order": n,
        "nn_antichains_checked": total,
        "nc_elements_checked": len(all_nc),
        "distinct_forward_nc_images": len(images),
        "full_nc_elements_matched": len(images),
        "rank_antichain_counts": rank_counts,
        "mamede_forward_triple_checks": triple_checks,
        "block_statistic_identity_checks": 2 * total + len(all_nc),
        "rho_sigma_partition_identifications": rho_sigma_checks,
        "standard_nn_root_antichain_checks": total,
        "standard_nc_geometry_checks": total + len(all_nc),
        "unique_nn_configurations": len(nn_by_key),
        "unique_nc_configurations": len(nc_by_key),
        "conjugated_rubey_stump_map_matches": total,
        "naive_untransformed_configuration_mismatches": naive_mismatches,
        "signed_permutations_scanned_for_nc": 2 ** n * math.factorial(n),
    }


def literal_coordinate_warning() -> dict:
    n = 3
    alpha = (("short", 2, 0), ("difference", 3, 1))
    u = previous.product_roots(n, alpha)
    image = area.mamede_map(n, alpha)
    v = previous.product_roots(n, image)
    naive_u = rs_openers_closers(n, cycle_partition(u))
    naive_v = rs_openers_closers(n, cycle_partition(v))
    rho_u = rs_openers_closers(n, transform_partition(n, cycle_partition(u), rho_label))
    rho_v = rs_openers_closers(n, transform_partition(n, cycle_partition(v), rho_label))
    require(u == (3, -2, 1) and v == (2, 1, -3), (u, v))
    require(naive_u == (frozenset({1, 2}), frozenset({3})), naive_u)
    require(naive_v == (frozenset({1, 3}), frozenset({2})), naive_v)
    require(rho_u == rho_v == naive_u, (rho_u, rho_v, naive_u))
    return {
        "order": 3,
        "input": [rank1.root_label(root) for root in alpha],
        "input_signed_permutation": list(u),
        "forward_output": [rank1.root_label(root) for root in image],
        "output_signed_permutation": list(v),
        "identity_labels_input_rs_configuration": [sorted(naive_u[0]), sorted(naive_u[1])],
        "identity_labels_output_rs_configuration": [sorted(naive_v[0]), sorted(naive_v[1])],
        "conjugated_input_rs_configuration": [sorted(rho_u[0]), sorted(rho_u[1])],
        "conjugated_output_rs_configuration": [sorted(rho_v[0]), sorted(rho_v[1])],
        "identity_labels_preserve_rs_configuration": False,
        "conjugated_labels_preserve_rs_configuration": True,
        "literature_coincidence_claim_refuted": False,
        "scope": (
            "This example rejects only the naive identification with identical signed-cycle labels. "
            "It is not a counterexample to the proved rho-conjugated coincidence or to Mamede's map."
        ),
    }


def metadata() -> dict:
    return {
        "round": 182,
        "section": 188,
        "date": "2026-12-07",
        "title": "Mamede bijectivity and Rubey--Stump coincidence by uniqueness",
        "literature": [
            {
                "author": "Ricardo Mamede",
                "work": "A bijection between noncrossing and nonnesting partitions of types A and B",
                "used_for": "2009 Lemma B: forward NC closure and triple preservation; Theorem 3.4 is not used for bijectivity",
                "url": "https://dmtcs.episciences.org/2686",
            },
            {
                "author": "Ricardo Mamede",
                "work": "A bijection between noncrossing and nonnesting partitions of types A, B and C",
                "used_for": "2011 Lemma 4.9 and the closing comparison with Rubey--Stump; the printed g in Theorem 4.12 is bypassed",
                "url": "https://cdm.ucalgary.ca/article/view/62092/46719",
            },
            {
                "authors": "Martin Rubey and Christian Stump",
                "work": "Crossings and nestings in set partitions of classical types",
                "used_for": "Type B Theorem 4.2 and Corollary 4.3: configuration preservation, existence, and uniqueness",
                "url": "https://arxiv.org/abs/0904.1097v2",
            },
            {
                "author": "Christos A. Athanasiadis",
                "work": "On noncrossing and nonnesting partitions for classical reflection groups",
                "used_for": "Root-poset antichains and their type B nonnesting partition model",
                "url": "https://www.combinatorics.org/ojs/index.php/eljc/article/view/v5i1r42",
            },
        ],
        "target_file_read": False,
        "saved_target_compared": False,
        "solver_used": False,
        "printed_inverse_g_called": False,
        "inverse_repair_constructed": False,
        "third_party_full_text_added_to_repository": False,
        "github_uploaded": False,
        "old_formal_witnesses_modified": False,
    }


def coordinate_interface() -> dict:
    return {
        "R": "R(i)=n+1-i",
        "rho": "rho(i)=-R(i), rho(-i)=R(i), rho(0)=0",
        "Q": "Q(e_i)=e_R(i); on signed labels Q(i)=R(i), Q(-i)=-R(i)",
        "partition_identity": "rho(pi)=Q(pi) for every centrally symmetric B-partition pi",
        "root_poset_isomorphism": (
            "Q sends Mamede's simple roots r_1=e_1 and r_i=e_i-e_(i-1) to Athanasiadis's simple "
            "roots e_n and e_R(i)-e_R(i-1)=e_R(i)-e_(R(i)+1), respectively."
        ),
        "nn_order": (
            "rho sends -n,...,-1,0,1,...,n to 1,...,n,0,-n,...,-1."
        ),
        "nc_order": (
            "Q sends -1,-2,...,-n,1,...,n to the reverse of 1,...,n,-1,-2,...,-n; reflection "
            "preserves circular noncrossing."
        ),
        "triple_to_rs_configuration": {
            "openers": "R((cl_M minus op_M) union tr_M)",
            "closers": "R((op_M minus cl_M) union tr_M)",
            "proof": (
                "For a pure positive block, reversal interchanges endpoint roles and interiors remain "
                "transient. For a nonzero mixed pair, the two excluded positive minima after rho are "
                "the two Mamede mixed closers. For a zero block, the unique excluded minimum is the "
                "largest absolute index, again its Mamede closer. Singletons lie in op_M intersect "
                "cl_M and disappear from both RS sets."
            ),
        },
    }


def arbitrary_order_theorem() -> dict:
    return {
        "statement": (
            "For every n>=1, Mamede's forward map f:NN(B_n)->NC(B_n) is bijective. After applying "
            "rho to the associated partitions on both sides, it coincides with the Rubey--Stump "
            "nonnesting-to-noncrossing bijection preserving openers and closers."
        ),
        "forward_premise": (
            "Mamede Lemma B (2009), independently Lemma 4.9 (2011), proves f(alpha) is NC and "
            "preserves (op_M,tr_M,cl_M). This premise does not invoke g."
        ),
        "configuration_preservation": (
            "The block-wise coordinate identity converts equality of Mamede triples into equality of "
            "Rubey--Stump opener-closer configurations after rho."
        ),
        "uniqueness_premise": (
            "Rubey--Stump Corollary 4.3 gives, for every legal configuration, a unique type B NC "
            "partition and a unique type B NN partition with that configuration."
        ),
        "injectivity": (
            "If f(alpha)=f(beta), triple preservation gives the inputs the same triple; hence rho(alpha) "
            "and rho(beta) are RS nonnesting partitions with one configuration, so uniqueness gives alpha=beta."
        ),
        "surjectivity": (
            "Given w in NC, choose the unique RS nonnesting partition with the configuration of rho(w), "
            "write it as rho(alpha), and apply f. Then rho(f(alpha)) and rho(w) are NC partitions with one "
            "configuration; NC uniqueness gives f(alpha)=w."
        ),
        "coincidence": (
            "The same two uniqueness statements identify rho composed with f composed with rho inverse "
            "with the restriction of the Rubey--Stump bijection to nonnesting partitions."
        ),
        "uses_printed_inverse_g": False,
        "repairs_printed_inverse_g": False,
        "proved_for_all_n_at_least": 1,
        "finite_enumeration_used_in_proof": False,
    }


def build_analysis() -> dict:
    finite = [verify_order(n) for n in range(1, EXHAUSTIVE_MAX_ORDER + 1)]
    formulas = [coordinate_formula_replay(n) for n in FORMULA_REPLAY_ORDERS]
    warning = literal_coordinate_warning()
    total = sum(row["nn_antichains_checked"] for row in finite)
    require(total == 1274, total)
    require(sum(row["conjugated_rubey_stump_map_matches"] for row in finite) == total, finite)
    require(all(row["unique_nn_configurations"] == row["nn_antichains_checked"]
                == row["unique_nc_configurations"] == row["nc_elements_checked"]
                for row in finite), finite)
    require(finite[2]["naive_untransformed_configuration_mismatches"] == 2, finite[2])
    return {
        "metadata": metadata(),
        "coordinate_interface": coordinate_interface(),
        "arbitrary_order_theorem": arbitrary_order_theorem(),
        "literal_coordinate_warning": warning,
        "finite_verification": finite,
        "coordinate_formula_replays": formulas,
        "summary": {
            "independent_arbitrary_order_bijection_proved": True,
            "rubey_stump_coincidence_proved_after_rho_conjugation": True,
            "identity_signed_label_identification_valid": False,
            "printed_inverse_g_used": False,
            "printed_inverse_g_repaired": False,
            "round_181_source_inverse_counterexample_remains_valid": True,
            "exhaustive_orders": list(range(1, EXHAUSTIVE_MAX_ORDER + 1)),
            "nn_antichains_checked": total,
            "nc_elements_checked_per_order_sum": total,
            "unique_configuration_bijections_checked": total,
            "conjugated_rubey_stump_map_matches": total,
            "naive_untransformed_configuration_mismatches": sum(
                row["naive_untransformed_configuration_mismatches"] for row in finite),
            "coordinate_formula_replay_orders": list(FORMULA_REPLAY_ORDERS),
            "root_order_pairs_checked": sum(row["root_order_pairs_checked"] for row in formulas),
            "round_178_area_formula_changed": False,
            "round_178_area_proof_needs_global_bijectivity": False,
            "saved_target_coefficients_used": False,
            "natural_area_partner_constructed": False,
            "actual_individual_second_exponent_identified": False,
            "arbitrary_order_saved_target_proved": False,
            "complete_target_decomposition_constructed": False,
            "original_problem_solved": False,
        },
        "evidence_boundary": {
            "arbitrary_order": (
                "The theorem follows from symbolic coordinate and block identities, Mamede's independent "
                "forward lemma, and Rubey--Stump existence/uniqueness. Exhaustion through order six and "
                "formula replays through order twenty are checks, not the proof."
            ),
            "inverse_gap": (
                "Round 181's legal NC input and formal nonroot 2e4 remain a counterexample to the printed "
                "inverse construction's antichain assertion. The present result proves bijectivity by a "
                "different route and neither repairs nor reinstates that printed argument."
            ),
            "area_dependency": (
                "Round 178 uses only forward NC closure and triple preservation to identify the common block "
                "functional on each input. Its per-input area equality never required global injectivity, "
                "surjectivity, or g. The new independent bijection strengthens global coverage without changing "
                "that area proof or constructing an area partner."
            ),
            "coordinate_scope": (
                "Coincidence is asserted after the explicit rho/Q identification of root and partition "
                "conventions. Untransformed signed-cycle labels are a different interface and already fail the "
                "configuration check at order three; this diagnostic does not refute either literature map."
            ),
            "literature_scope": (
                "Rubey--Stump supply an independent construction and uniqueness theorem. The project-internal "
                "contribution is the explicit coordinate conversion, its block-wise statistic identity, and the "
                "resulting dependency repair; no new priority is claimed for the original constructions."
            ),
            "original_problem_solved": False,
        },
    }


def write_new(result: dict, output: Path) -> None:
    require(not output.exists(), f"refuse to overwrite {output}")
    output.parent.mkdir(parents=True, exist_ok=True)
    output.write_bytes(canonical_bytes(result))


def verify_witness(path: Path = DEFAULT_WITNESS) -> dict:
    raw = path.read_bytes()
    saved = json.loads(raw)
    require(raw == canonical_bytes(saved), "noncanonical witness bytes")
    rebuilt = build_analysis()
    require(saved == rebuilt, "field mismatch between saved and rebuilt witness")
    require(raw == canonical_bytes(rebuilt), "byte mismatch after rebuild")
    return saved


def main() -> None:
    parser = argparse.ArgumentParser()
    parser.add_argument("--verify", action="store_true")
    parser.add_argument("--witness", type=Path, default=DEFAULT_WITNESS)
    parser.add_argument("--output", type=Path)
    args = parser.parse_args()
    if not __debug__:
        print("optimized mode is refused by the main witness entry point", file=sys.stderr)
        raise SystemExit(2)
    if args.output is not None:
        require(not args.verify, "--output and --verify are mutually exclusive")
        result = build_analysis()
        write_new(result, args.output)
        print(json.dumps({
            "status": "written", "bytes": args.output.stat().st_size,
            "sha256": hashlib.sha256(args.output.read_bytes()).hexdigest(),
            "summary": result["summary"],
        }, ensure_ascii=False, sort_keys=True, indent=2))
        return
    require(args.verify, "use --verify or an explicit new --output path")
    result = verify_witness(args.witness)
    raw = args.witness.read_bytes()
    print(json.dumps({
        "status": "ok", "round": 182, "bytes": len(raw),
        "sha256": hashlib.sha256(raw).hexdigest(), "summary": result["summary"],
    }, ensure_ascii=False, sort_keys=True, indent=2))


if __name__ == "__main__":
    main()
