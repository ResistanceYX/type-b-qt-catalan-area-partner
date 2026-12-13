#!/usr/bin/env python3
"""Round 227: inverse first-valley insertion and marked-Dyck rotation.

Section 233 proves the arbitrary-order inverse classification, the refined
A+B deletion recursion, and the marked-Dyck coordinate/U transformation.
Finite censuses and the failed direct pairing with the four target branches
are evidence only.  The simple two-step U-depth recurrence remains unproved.
No saved target, target coefficient file, or solver is used.
"""
from __future__ import annotations

import argparse
import collections
from functools import lru_cache
import hashlib
import json
from pathlib import Path
import sys

from typeb.transport import oblomkov_astb_interface as ob
from typeb.transport import oblomkov_depth_marginal as depth_transport

ROOT = Path(__file__).resolve().parents[3]
DEFAULT_WITNESS = ROOT / "见证" / "运输" / "oblomkov-valley-inverse-rotation.json"
ROUND = 227
SECTION = 233
CENSUS_ORDERS = tuple(range(1, 10))
PAIRING_ORDERS = tuple(range(2, 8))


class VerificationError(ValueError):
    """An inverse, rotation, polynomial, witness, or evidence check failed."""


def require(condition: bool, message: object) -> None:
    if not condition:
        raise VerificationError(message)


def canonical_bytes(payload: object) -> bytes:
    return (json.dumps(payload, ensure_ascii=False, sort_keys=True, indent=2) + "\n").encode()


def update_digest(digest: "hashlib._Hash", payload: object) -> None:
    digest.update(canonical_bytes(payload))


@lru_cache(maxsize=None)
def words(n: int) -> tuple[str, ...]:
    require(type(n) is int and n >= 0, n)
    return ("",) if n == 0 else tuple(depth_transport.balanced_words(n))


@lru_cache(maxsize=None)
def heights(word: str) -> tuple[int, ...]:
    if not word:
        return (0,)
    return tuple(depth_transport.heights(word))


@lru_cache(maxsize=None)
def statistics(word: str) -> dict:
    if not word:
        return {"heights_b": (), "dinv1": 0, "A_minus": 0, "U": 0}
    return ob.statistics(word)


@lru_cache(maxsize=None)
def depth(word: str) -> int:
    return 0 if not word else depth_transport.depth(word)


def b_values(word: str) -> tuple[int, ...]:
    return tuple(statistics(word)["heights_b"])


def rotate(word: str, cut: int) -> str:
    require(type(cut) is int and 0 <= cut <= len(word), (word, cut))
    return word[cut:] + word[:cut]


def shift_counter(counter: collections.Counter, amount: int) -> collections.Counter:
    return collections.Counter({key + amount: value for key, value in counter.items()})


def subtract_counter(left: collections.Counter, right: collections.Counter) -> collections.Counter:
    answer = left - right
    require(answer + right == left, (left, right, "negative polynomial subtraction"))
    return answer


def distribution_rows(counter: collections.Counter) -> list[list[int]]:
    return [[key, counter[key]] for key in sorted(counter)]


def distribution_digest(counter: collections.Counter) -> str:
    return hashlib.sha256(canonical_bytes(distribution_rows(counter))).hexdigest()


def first_valley_deletion(word: str) -> dict:
    """Delete the 01 around the first minimum and recompute its crossing data."""
    n = len(word) // 2
    require(n >= 1 and word in words(n), word)
    r = depth(word)
    require(r >= 1, word)
    h = heights(word)
    lowest = h.index(min(h))
    require(word[lowest - 1:lowest + 1] == "01", (word, lowest))
    parent = word[:lowest - 1] + word[lowest + 1:]
    cut = lowest - 1
    m = 1 - r
    before = parent[:cut].count("1")
    parent_b = b_values(parent)
    minimum_count = sum(value == m for value in parent_b)
    next_before = sum(value == m + 1 for value in parent_b[:before])
    crossings = minimum_count + next_before
    delta = statistics(word)["U"] - statistics(parent)["U"]
    require(heights(parent)[cut] == m, (word, parent, cut, m))
    require(depth(parent) in (r - 1, r), (word, parent, depth(parent)))
    require(delta == 2 * r - 1 + crossings, (word, delta, crossings))
    require((depth(parent) == r) == (minimum_count >= 1), (word, parent_b))
    return {
        "word": word, "parent": parent, "cut": cut, "depth": r,
        "parent_depth": depth(parent), "before": before,
        "minimum_count": minimum_count, "next_before": next_before,
        "crossings": crossings, "U_delta": delta,
    }


def minimum_cuts(word: str) -> tuple[int, ...]:
    h = heights(word)
    lowest = min(h)
    return tuple(i for i, value in enumerate(h) if value == lowest)


def same_depth_cuts(word: str) -> tuple[int, ...]:
    """Cuts whose 01 insertion is an inverse of first-valley deletion."""
    d = depth(word)
    if d == 0:
        return ()
    h = heights(word)
    first_old_minimum = h.index(-d)
    return tuple(i for i in range(first_old_minimum) if h[i] == 1 - d)


def inverse_insertion_certificate(parent: str, cut: int) -> dict:
    """Classify an arbitrary 01 insertion, including all non-inverse cuts."""
    require(parent in words(len(parent) // 2), parent)
    require(type(cut) is int and 0 <= cut <= len(parent), (parent, cut))
    d = depth(parent)
    h = heights(parent)
    image = parent[:cut] + "01" + parent[cut:]
    r = depth(image)
    before = parent[:cut].count("1")
    b = b_values(parent)
    new_b = h[cut]
    crossings = (sum((old - new_b) in (0, 1) for old in b[:before])
                 + sum((new_b - old) in (0, 1) for old in b[before:]))
    delta = statistics(image)["U"] - statistics(parent)["U"]
    a_minus = 1 - 2 * new_b if new_b <= 0 else 0
    require(delta == a_minus + crossings, (parent, cut, image, delta))

    kind = None
    j = None
    minimum_coordinate_count = None
    next_level_before = None
    if r == d + 1 and h[cut] == -d:
        kind = "parent_drop"
        cuts = minimum_cuts(parent)
        require(cut in cuts, (parent, cut, cuts))
        j = cuts.index(cut)
        require(crossings == j, (parent, cut, crossings, j))
        require(delta == 2 * r - 1 + j, (parent, cut, delta, j))
        minimum_coordinate_count = 0
        next_level_before = j
    elif d >= 1 and r == d and cut in same_depth_cuts(parent):
        kind = "parent_same"
        m = 1 - r
        minimum_coordinate_count = sum(value == m for value in b)
        next_level_before = sum(value == m + 1 for value in b[:before])
        require(minimum_coordinate_count >= 1, (parent, cut, b))
        require(crossings == minimum_coordinate_count + next_level_before,
                (parent, cut, crossings))
        require(delta == 2 * r + minimum_coordinate_count - 1 + next_level_before,
                (parent, cut, delta))

    inverse = False
    if r >= 1:
        deleted = first_valley_deletion(image)
        inverse = deleted["parent"] == parent and deleted["cut"] == cut
        if inverse:
            require(deleted["crossings"] == crossings, (parent, cut, deleted))
    require(inverse == (kind is not None), (parent, cut, image, d, r, kind, inverse))
    return {
        "parent": parent, "cut": cut, "image": image,
        "parent_depth": d, "depth": r, "kind": kind,
        "inverse_of_first_valley": inverse, "j": j,
        "minimum_coordinate_count": minimum_coordinate_count,
        "next_level_before": next_level_before,
        "crossings": crossings, "U_delta": delta,
    }


def marked_dyck_certificate(word: str) -> dict:
    """Rotate at the first minimum and replay the exact coordinate/U law."""
    n = len(word) // 2
    require(n >= 1 and word in words(n), word)
    r = depth(word)
    require(r >= 1, word)
    h = heights(word)
    first_minimum = h.index(min(h))
    dyck = rotate(word, first_minimum)
    cut = 2 * n - first_minimum
    dyck_h = heights(dyck)
    require(depth(dyck) == 0, (word, dyck))
    require(dyck_h[cut] == r, (word, dyck, cut, dyck_h))
    require(all(value > 0 for value in dyck_h[cut + 1:2 * n]), (word, dyck, cut))
    require(rotate(dyck, cut) == word, (word, dyck, cut))

    b = b_values(dyck)
    k = dyck[:cut].count("1")
    expected_b = tuple(value - r for value in b[k:] + b[:k])
    require(b_values(word) == expected_b, (word, dyck, b_values(word), expected_b))
    old_cross = sum(b[p] - b[s] in (0, 1) for p in range(k) for s in range(k, n))
    new_cross = sum(b[s] - b[p] in (0, 1) for p in range(k) for s in range(k, n))
    cross_delta = new_cross - old_cross
    low = tuple(value for value in b if value <= r)
    low_count = len(low)
    low_sum = sum(1 - 2 * value for value in low)
    delta = statistics(word)["U"] - statistics(dyck)["U"]
    require(delta == cross_delta + 2 * r * low_count + low_sum,
            (word, dyck, delta, cross_delta, low_count, low_sum))

    prefix_levels = collections.Counter()
    total_levels = collections.Counter()
    for i, bit in enumerate(dyck):
        if bit == "1":
            total_levels[dyck_h[i]] += 1
            if i < cut:
                prefix_levels[dyck_h[i]] += 1
    level_cross_delta = sum(
        prefix_levels[level] * total_levels[level + 1]
        - prefix_levels[level + 1] * total_levels[level]
        for level in range(n)
    )
    require(cross_delta == level_cross_delta,
            (word, dyck, cross_delta, level_cross_delta))
    return {
        "word": word, "dyck": dyck, "cut": cut, "depth": r,
        "ones_before_cut": k, "dyck_U": statistics(dyck)["U"],
        "word_U": statistics(word)["U"], "U_delta": delta,
        "cross_delta": cross_delta, "low_count": low_count, "low_sum": low_sum,
        "level_cross_delta": level_cross_delta,
    }


def marked_cuts(dyck: str) -> tuple[int, ...]:
    """All marked vertices occurring in the positive-depth rotation bijection."""
    require(depth(dyck) == 0, dyck)
    h = heights(dyck)
    last = len(dyck)
    answer = []
    for cut in range(last):
        r = h[cut]
        if r >= 1 and all(value > 0 for value in h[cut + 1:last]):
            answer.append(cut)
    return tuple(answer)


def layer_distributions(n: int) -> tuple[collections.Counter, ...]:
    require(type(n) is int and n >= 0, n)
    layers = [collections.Counter() for _ in range(n + 1)]
    for word in words(n):
        layers[depth(word)][statistics(word)["U"]] += 1
    return tuple(layers)


def order_census(n: int) -> dict:
    """Exhaust all order-n words and all 01 cuts in every possible parent."""
    require(type(n) is int and n >= 1, n)
    objects = words(n)
    layers = [collections.Counter() for _ in range(n + 1)]
    actual_a = [collections.Counter() for _ in range(n + 1)]
    actual_b = [collections.Counter() for _ in range(n + 1)]
    inverse_a = [collections.Counter() for _ in range(n + 1)]
    inverse_b = [collections.Counter() for _ in range(n + 1)]
    f_branch = [collections.Counter() for _ in range(n + 1)]
    deletion_digest = hashlib.sha256()
    inverse_digest = hashlib.sha256()
    rotation_digest = hashlib.sha256()
    positive = deletion_drop = deletion_same = 0
    insertion_cuts = inverse_drop = inverse_same = 0

    for word in objects:
        r = depth(word)
        u = statistics(word)["U"]
        layers[r][u] += 1
        if r == 0:
            continue
        positive += 1
        row = first_valley_deletion(word)
        target = actual_a if row["parent_depth"] == r - 1 else actual_b
        target[r][u] += 1
        deletion_drop += row["parent_depth"] == r - 1
        deletion_same += row["parent_depth"] == r
        if row["parent_depth"] == r - 1 and row["crossings"] == 0:
            f_branch[r][u] += 1
        update_digest(deletion_digest, [
            word, row["parent"], row["cut"], row["parent_depth"],
            row["crossings"], row["U_delta"],
        ])
        rotated = marked_dyck_certificate(word)
        update_digest(rotation_digest, [
            word, rotated["dyck"], rotated["cut"], rotated["ones_before_cut"],
            rotated["U_delta"], rotated["cross_delta"],
            rotated["low_count"], rotated["low_sum"],
        ])

    for parent in words(n - 1):
        for cut in range(len(parent) + 1):
            insertion_cuts += 1
            row = inverse_insertion_certificate(parent, cut)
            if row["kind"] is None:
                continue
            r = row["depth"]
            u = statistics(row["image"])["U"]
            if row["kind"] == "parent_drop":
                inverse_drop += 1
                inverse_a[r][u] += 1
                j = row["j"]
                predicted = statistics(parent)["U"] + 2 * r - 1 + j
            else:
                inverse_same += 1
                inverse_b[r][u] += 1
                predicted = (statistics(parent)["U"] + 2 * r
                             + row["minimum_coordinate_count"] - 1
                             + row["next_level_before"])
            require(u == predicted, (parent, cut, u, predicted))
            update_digest(inverse_digest, [
                parent, cut, row["image"], row["kind"], r, row["j"],
                row["minimum_coordinate_count"], row["next_level_before"],
                row["crossings"], row["U_delta"],
            ])

    require(inverse_drop == deletion_drop, (n, inverse_drop, deletion_drop))
    require(inverse_same == deletion_same, (n, inverse_same, deletion_same))
    require(inverse_drop + inverse_same == positive, n)
    require(actual_a == inverse_a, (n, "A branch mismatch"))
    require(actual_b == inverse_b, (n, "B branch mismatch"))

    marked_count = 0
    marked_digest = hashlib.sha256()
    for dyck in objects:
        if depth(dyck) != 0:
            continue
        for cut in marked_cuts(dyck):
            marked_count += 1
            word = rotate(dyck, cut)
            row = marked_dyck_certificate(word)
            require((row["dyck"], row["cut"]) == (dyck, cut), (dyck, cut, word))
            update_digest(marked_digest, [dyck, cut, word, row["depth"], row["U_delta"]])
    require(marked_count == positive, (n, marked_count, positive))

    layer_rows = []
    delta_total = f_total = 0
    parent_layers = layer_distributions(n - 1)
    for r in range(1, n + 1):
        require(actual_a[r] + actual_b[r] == layers[r], (n, r))
        expected_f = shift_counter(parent_layers[r - 1], 2 * r - 1)
        require(f_branch[r] == expected_f, (n, r, f_branch[r], expected_f))
        delta_a = subtract_counter(actual_a[r], f_branch[r])
        delta_total += sum(delta_a.values())
        f_total += sum(f_branch[r].values())
        layer_rows.append({
            "depth": r, "words": sum(layers[r].values()),
            "A_words": sum(actual_a[r].values()),
            "B_words": sum(actual_b[r].values()),
            "F_words": sum(f_branch[r].values()),
            "extra_A_words": sum(delta_a.values()),
            "Q_sha256": distribution_digest(layers[r]),
            "A_sha256": distribution_digest(actual_a[r]),
            "B_sha256": distribution_digest(actual_b[r]),
            "extra_A_sha256": distribution_digest(delta_a),
        })
    return {
        "order": n, "words": len(objects), "depth_layers": n + 1,
        "positive_depth_words": positive, "first_valley_deletions": positive,
        "parent_drop_deletions": deletion_drop, "parent_same_deletions": deletion_same,
        "all_parent_insertion_cuts": insertion_cuts,
        "inverse_drop_insertions": inverse_drop, "inverse_same_insertions": inverse_same,
        "marked_dyck_vertices": marked_count, "F_branch_words": f_total,
        "extra_A_words": delta_total, "layers": layer_rows,
        "deletion_records_sha256": deletion_digest.hexdigest(),
        "inverse_records_sha256": inverse_digest.hexdigest(),
        "rotation_records_sha256": rotation_digest.hexdigest(),
        "marked_records_sha256": marked_digest.hexdigest(),
    }


def pairing_obstructions() -> dict:
    """Finite comparison only: the guessed A/B grouping of the four target terms."""
    all_layers = {n: layer_distributions(n) for n in range(0, max(PAIRING_ORDERS))}
    rows = []
    smallest = None
    for n in PAIRING_ORDERS:
        actual_a = [collections.Counter() for _ in range(n + 1)]
        actual_b = [collections.Counter() for _ in range(n + 1)]
        for word in words(n):
            r = depth(word)
            if r == 0:
                continue
            row = first_valley_deletion(word)
            target = actual_a if row["parent_depth"] == r - 1 else actual_b
            target[r][statistics(word)["U"]] += 1
        for r in range(1, n + 1):
            previous = all_layers[n - 1]
            target_a = shift_counter(previous[r - 1], 2 * r - 1)
            if r + 1 <= n - 1:
                target_a += shift_counter(previous[r + 1], 2 * r)
            target_b = collections.Counter()
            if r <= n - 1:
                target_b += shift_counter(previous[r], 2 * r - 1)
                target_b += shift_counter(previous[r], 2 * r)
            a_equal = actual_a[r] == target_a
            b_equal = actual_b[r] == target_b
            trivial_boundary = r == n
            require(a_equal == b_equal == trivial_boundary,
                    (n, r, a_equal, b_equal, trivial_boundary))
            rows.append({"order": n, "depth": r, "A_equals_down_plus_up": a_equal,
                         "B_equals_two_same_depth_terms": b_equal,
                         "trivial_full_depth_boundary": trivial_boundary})
            if (n, r) == (2, 1):
                smallest = {
                    "order": 2, "depth": 1,
                    "actual_A": distribution_rows(actual_a[r]),
                    "guessed_A": distribution_rows(target_a),
                    "actual_B": distribution_rows(actual_b[r]),
                    "guessed_B": distribution_rows(target_b),
                }
    require(smallest == {
        "order": 2, "depth": 1,
        "actual_A": [[1, 1], [2, 1]], "guessed_A": [[1, 1]],
        "actual_B": [[3, 1]], "guessed_B": [[2, 1], [3, 1]],
    }, smallest)
    return {
        "orders": list(PAIRING_ORDERS), "cells": len(rows),
        "nontrivial_cells": sum(not row["trivial_full_depth_boundary"] for row in rows),
        "failed_nontrivial_cells": sum(
            not row["trivial_full_depth_boundary"]
            and not row["A_equals_down_plus_up"]
            and not row["B_equals_two_same_depth_terms"] for row in rows),
        "trivial_full_depth_matches": sum(row["trivial_full_depth_boundary"] for row in rows),
        "smallest_example": smallest, "cells_detail": rows,
        "boundary": "This rejects only the stated direct A/B pairing through order seven; it does not reject the actual total recurrence or any other regrouping.",
    }


def exact_examples() -> dict:
    parent = "10"
    direct = [parent[:cut] + "01" + parent[cut:] for cut in range(3)]
    require(direct == ["0110", "1010", "1001"], direct)
    cuts = []
    for cut in range(3):
        row = inverse_insertion_certificate(parent, cut)
        cuts.append({"cut": cut, "image": row["image"], "kind": row["kind"],
                     "depth": row["depth"], "inverse": row["inverse_of_first_valley"],
                     "crossings": row["crossings"], "U_delta": row["U_delta"]})
    require(cuts == [
        {"cut": 0, "image": "0110", "kind": "parent_drop", "depth": 1,
         "inverse": True, "crossings": 0, "U_delta": 1},
        {"cut": 1, "image": "1010", "kind": None, "depth": 0,
         "inverse": False, "crossings": 1, "U_delta": 1},
        {"cut": 2, "image": "1001", "kind": "parent_drop", "depth": 1,
         "inverse": True, "crossings": 1, "U_delta": 2},
    ], cuts)
    rotation = marked_dyck_certificate("1001")
    require((rotation["dyck"], rotation["cut"], rotation["dyck_U"],
             rotation["word_U"], rotation["U_delta"]) == ("1100", 1, 0, 2, 2), rotation)
    return {"parent_10_all_cuts": cuts, "rotation_1001": rotation}


def build_analysis() -> dict:
    censuses = [order_census(n) for n in CENSUS_ORDERS]
    return {
        "metadata": {
            "witness_kind": "oblomkov-valley-inverse-rotation-round227-v1",
            "round": ROUND, "section": SECTION, "date": "2026-12-12",
            "title": "Oblomkov inverse first-valley classification, refined deletion recursion, and marked-Dyck rotation",
            "construction_reads_target_coefficients": False,
            "target_file_read": False, "saved_target_compared": False,
            "solver_used": False, "old_formal_witnesses_modified": False,
            "github_uploaded": False, "update_package_created": False,
            "full_repository_tests_run": False, "next_round_started": False,
            "natural_area_partner_constructed": False, "original_problem_solved": False,
            "general_marginal_theorem_proved": False, "U_depth_recurrence_proved": False,
            "inverse_first_valley_classification_proved": True,
            "refined_deletion_recurrence_proved": True,
            "marked_dyck_rotation_bijection_proved": True,
            "rotation_U_formula_proved": True,
            "all_orders_direct_branch_pairing_disproved": False,
        },
        "arbitrary_order_results": {
            "parent_drop_inverse": "For depth(z)=r-1, the inverse cuts are exactly all minimum-height cuts. At the j-th such cut, C=j and Delta U=2r-1+j.",
            "parent_same_inverse": "For depth(z)=r>=1, the inverse cuts are exactly the height 1-r cuts before the first old minimum. Delta U=2r+M(z)-1+K(z,t), where M=N_(1-r) and K=N_(2-r)^before.",
            "refined_recursion": "Q_(n,r)=A_(n,r)+B_(n,r), with A=x^(2r-1) sum_z x^U(z) (1+...+x^(alpha(z)-1)); B=x^(2r) sum_z x^U(z) sum_t x^(M(z)-1+K(z,t)).",
            "extra_A": "A_(n,r)-x^(2r-1)Q_(n-1,r-1)=x^(2r-1) sum_z x^U(z) sum_(j=1)^(alpha(z)-1) x^j.",
            "marked_dyck_bijection": "Positive-depth words are uniquely rotations of Dyck words at a height-r vertex whose strict suffix stays positive; the cut is in the last primitive Dyck component.",
            "coordinate_rotation": "If k ones precede the marked Dyck cut, b(w)=(b_(k+1)-r,...,b_n-r,b_1-r,...,b_k-r).",
            "U_rotation": "Delta U=X_j+2rN_r+sum_(b<=r)(1-2b); X_j is the new-minus-old cross dinv and also equals sum_h(a_h T_(h+1)-a_(h+1)T_h).",
            "proof_location": "文档/定理/Oblomkov最低谷逆像与标记Dyck旋转.md, Theorems 233.1--233.4",
        },
        "finite_censuses": censuses,
        "direct_branch_pairing_finite_obstruction": pairing_obstructions(),
        "exact_examples": exact_examples(),
        "evidence_summary": {
            "orders": list(CENSUS_ORDERS),
            "balanced_words": sum(row["words"] for row in censuses),
            "depth_layers": sum(row["depth_layers"] for row in censuses),
            "positive_depth_words": sum(row["positive_depth_words"] for row in censuses),
            "all_parent_insertion_cuts": sum(row["all_parent_insertion_cuts"] for row in censuses),
            "inverse_insertions": sum(row["inverse_drop_insertions"] + row["inverse_same_insertions"] for row in censuses),
            "marked_dyck_vertices": sum(row["marked_dyck_vertices"] for row in censuses),
            "F_branch_words": sum(row["F_branch_words"] for row in censuses),
            "extra_A_words": sum(row["extra_A_words"] for row in censuses),
            "finite_computation_is_not_general_proof": True,
            "target_two_step_recurrence_remains_unproved": True,
            "general_marginal_remains_unresolved": True,
        },
        "scope_boundary": "The inverse deletion classification, refined A+B recursion, and marked-Dyck U formulas are arbitrary-order results. The simple four-branch Q_(n,r) recursion, general U/area marginal, natural area partner, complete target decomposition, and original problem remain unresolved. Finite pairing failures do not disprove the actual total recursion or other regroupings.",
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
