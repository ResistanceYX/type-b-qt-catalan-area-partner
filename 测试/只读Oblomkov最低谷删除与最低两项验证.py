#!/usr/bin/env python3
"""Standard-library independent verifier for round 226.

No project module is imported.  Balanced words, b coordinates, U, heights,
valley deletion, insertion and every finite regression are recomputed directly.
The arbitrary-order proofs are in Section 232; enumeration is not a substitute.
"""
from __future__ import annotations

import argparse
import collections
import hashlib
import itertools
import json
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[1]
WITNESS = ROOT / "见证" / "运输" / "oblomkov-valley-lowest-terms.json"
CENSUS_ORDERS = tuple(range(1, 11))


class VerificationError(ValueError):
    pass


def require(condition, message):
    if not condition:
        raise VerificationError(message)


def canonical_bytes(value):
    return (json.dumps(value, ensure_ascii=False, sort_keys=True, indent=2) + "\n").encode()


def update_digest(digest, value):
    digest.update(canonical_bytes(value))


def validate(word):
    require(type(word) is str and word and len(word) % 2 == 0, word)
    require(set(word) <= {"0", "1"}, word)
    n = len(word) // 2
    require(word.count("0") == word.count("1") == n, word)
    return n


def words(n):
    answer = []
    for positions in itertools.combinations(range(2 * n), n):
        selected = frozenset(positions)
        answer.append("".join("1" if i in selected else "0" for i in range(2 * n)))
    answer.sort(key=lambda w: tuple(0 if bit == "1" else 1 for bit in w))
    return answer


def statistics(word):
    n = validate(word)
    east = 0
    e = []
    for bit in word:
        if bit == "0":
            east += 1
        else:
            e.append(east)
    b = tuple(i + 1 - e[i] for i in range(n))
    dinv = sum(b[i] - b[j] in (0, 1) for i in range(n) for j in range(i + 1, n))
    aminus = sum(1 - 2 * value for value in b if value <= 0)
    return {"b": b, "dinv1": dinv, "U": dinv + aminus}


def b_values(word):
    return statistics(word)["b"]


def heights(word):
    answer = [0]
    for bit in word:
        answer.append(answer[-1] + (1 if bit == "1" else -1))
    return tuple(answer)


def depth(word):
    if not word:
        return 0
    validate(word)
    return -min(heights(word))


def first_minimum_cut(word):
    h = heights(word)
    return h.index(min(h))


def crossing_count(b, value, before):
    return (sum((old - value) in (0, 1) for old in b[:before])
            + sum((value - old) in (0, 1) for old in b[before:]))


def pair_insertion_certificate(word, cut, pair):
    n = validate(word)
    require(type(cut) is int and 0 <= cut <= 2 * n and pair in ("01", "10"), (word, cut, pair))
    old_b = b_values(word)
    old_u = statistics(word)["U"]
    h = heights(word)
    before = word[:cut].count("1")
    value = h[cut] + (1 if pair == "10" else 0)
    image = word[:cut] + pair + word[cut:]
    new_b = b_values(image)
    new_u = statistics(image)["U"]
    crossings = crossing_count(old_b, value, before)
    expected_b = old_b[:before] + (value,) + old_b[before:]
    a_minus = 1 - 2 * value if value <= 0 else 0
    require(new_b == expected_b, (word, cut, pair, new_b, expected_b))
    require(new_u - old_u == a_minus + crossings, (word, cut, pair, new_u - old_u))
    return {"image": image, "new_b": value, "crossings": crossings,
            "U_delta": new_u - old_u, "before": before}


def first_minimum_01_certificate(word):
    d = depth(word)
    cut = first_minimum_cut(word)
    row = pair_insertion_certificate(word, cut, "01")
    image = row["image"]
    new_b = b_values(image)
    new_h = heights(image)
    require(row["new_b"] == -d and row["crossings"] == 0, row)
    require(depth(image) == d + 1 and row["U_delta"] == 2 * d + 1, row)
    require(new_b.count(-d) == 1 and min(new_b) == -d, row)
    require(new_h.count(-d - 1) == 1, row)
    lowest = new_h.index(min(new_h))
    require(image[lowest - 1:lowest + 1] == "01", row)
    require(image[:lowest - 1] + image[lowest + 1:] == word, row)
    return row


def validate_layer(n, r):
    require(type(n) is int and n >= 1, n)
    require(type(r) is int and 0 <= r <= n, (n, r))


def base_zero(m):
    require(type(m) is int and m >= 0, m)
    return "1" * m + "0" * m


def base_second(m, j):
    require(type(m) is int and m >= 2, m)
    require(type(j) is int and 1 <= j <= m - 1, (m, j))
    return "1" * (m - j) + "0" + "1" * j + "0" * (m - 1)


def minimum_word(n, r):
    validate_layer(n, r)
    return "0" * r + "1" * n + "0" * (n - r)


def exceptional_second_word(n, r):
    validate_layer(n, r)
    require(1 <= r < n, (n, r))
    return "1" * (n - r) + "0" * n + "1" * r


def ordinary_second_word(n, r, j):
    validate_layer(n, r)
    require(1 <= r < n, (n, r))
    m = n - r
    require(type(j) is int and 1 <= j <= m - 1, (n, r, j))
    return "0" * r + "1" * (r + m - j) + "0" + "1" * j + "0" * (m - 1)


def expected_second_words(n, r):
    validate_layer(n, r)
    if r == n or (n, r) == (1, 0):
        return set()
    if r == 0:
        return {base_second(n, j) for j in range(1, n)}
    answer = {exceptional_second_word(n, r)}
    answer.update(ordinary_second_word(n, r, j) for j in range(1, n - r))
    require(len(answer) == n - r, (n, r, answer))
    return answer


def first_valley_deletion_certificate(word):
    n = validate(word)
    r = depth(word)
    require(r >= 1, word)
    h = heights(word)
    t = h.index(min(h))
    require(word[t - 1:t + 1] == "01", (word, t))
    parent = word[:t - 1] + word[t + 1:]
    cut = t - 1
    m = 1 - r
    before = parent[:cut].count("1")
    parent_b = b_values(parent) if parent else ()
    parent_u = statistics(parent)["U"] if parent else 0
    parent_depth = depth(parent)
    parent_first_cut = first_minimum_cut(parent) if parent else 0
    minimum_count = sum(value == m for value in parent_b)
    next_before = sum(value == m + 1 for value in parent_b[:before])
    crossings = minimum_count + next_before
    delta = statistics(word)["U"] - parent_u
    require(heights(parent)[cut] == m, (word, parent, cut, m))
    if parent:
        reverse = pair_insertion_certificate(parent, cut, "01")
        require(reverse["image"] == word, (word, parent, cut))
        require(reverse["new_b"] == m, reverse)
        require(reverse["crossings"] == crossings, reverse)
        require(reverse["U_delta"] == delta, reverse)
    else:
        require((word, n, r, cut, crossings, delta) == ("01", 1, 1, 0, 0, 1), word)
    require(delta == 2 * r - 1 + crossings, (word, delta, crossings))
    require(parent_depth in (r - 1, r), (word, parent, parent_depth))
    require((parent_depth == r) == (minimum_count >= 1), (word, parent_b))
    if parent_depth == r:
        require(crossings >= 1 and delta >= 2 * r, (word, crossings, delta))
    f_position = parent_depth == r - 1 and parent_first_cut == cut
    require((crossings == 0) == f_position,
            (word, parent, cut, parent_first_cut, crossings, f_position))
    if crossings == 0:
        image = first_minimum_01_certificate(parent)["image"] if parent else "01"
        require(image == word, (word, parent, image))
    return {
        "word": word, "parent": parent, "cut": cut, "before": before,
        "depth": r, "parent_depth": parent_depth, "new_b": m,
        "minimum_count": minimum_count, "next_minimum_before": next_before,
        "crossings": crossings, "U_delta": delta,
        "zero_crossing_F_round_trip": crossings == 0,
    }


def dyck_low_dinv_certificate(word):
    n = validate(word)
    require(depth(word) == 0, word)
    stat = statistics(word)
    valleys = sum(word[i:i + 2] == "01" for i in range(2 * n - 1))
    require(stat["dinv1"] >= valleys, (word, stat["dinv1"], valleys))
    require(stat["U"] == stat["dinv1"], stat)
    if stat["U"] == 0:
        require(word == base_zero(n), word)
    if stat["U"] == 1:
        require(word in {base_second(n, j) for j in range(1, n)}, word)
    return {"word": word, "valleys": valleys, "U": stat["U"]}


def check_lowest_f_orbits(n, r):
    validate_layer(n, r)
    images = 0
    if r == 0:
        require(base_zero(n) == minimum_word(n, r), (n, r))
        return 0
    if n == r:
        require(minimum_word(n, r) == "0" * n + "1" * n, (n, r))
        return 0
    z = base_zero(n - r)
    for _ in range(r):
        z = first_minimum_01_certificate(z)["image"]
        images += 1
    require(z == minimum_word(n, r), (n, r, z))
    a = base_zero(n - r) + "01"
    for _ in range(r - 1):
        a = first_minimum_01_certificate(a)["image"]
        images += 1
    require(a == exceptional_second_word(n, r), (n, r, a))
    for j in range(1, n - r):
        z = base_second(n - r, j)
        for _ in range(r):
            z = first_minimum_01_certificate(z)["image"]
            images += 1
        require(z == ordinary_second_word(n, r, j), (n, r, j, z))
    return images


def order_census(n):
    require(type(n) is int and n >= 1, n)
    objects = words(n)
    layers = {r: [] for r in range(n + 1)}
    deletion_digest = hashlib.sha256()
    word_digest = hashlib.sha256()
    deletion_count = parent_same = parent_drop = zero_crossings = 0
    dyck_valley_checks = 0
    for word in objects:
        r = depth(word)
        u = statistics(word)["U"]
        layers[r].append((word, u))
        if r == 0:
            dyck = dyck_low_dinv_certificate(word)
            dyck_valley_checks += 1
            update_digest(word_digest, [word, r, u, dyck["valleys"]])
            continue
        row = first_valley_deletion_certificate(word)
        deletion_count += 1
        parent_same += row["parent_depth"] == r
        parent_drop += row["parent_depth"] == r - 1
        zero_crossings += row["crossings"] == 0
        compact = [word, row["parent"], row["cut"], row["before"], r,
                   row["parent_depth"], row["new_b"], row["minimum_count"],
                   row["next_minimum_before"], row["crossings"], row["U_delta"]]
        update_digest(deletion_digest, compact)
        update_digest(word_digest, [word, r, u, row["parent"], row["crossings"]])
    layer_rows = []
    layer_digest = hashlib.sha256()
    orbit_images = 0
    for r in range(n + 1):
        pairs = layers[r]
        require(pairs, (n, r, "empty layer"))
        distribution = collections.Counter(u for _, u in pairs)
        minimum_u = min(distribution)
        minimum_words = sorted(word for word, u in pairs if u == minimum_u)
        expected_minimum = minimum_word(n, r)
        require(minimum_u == r * r, (n, r, minimum_u))
        require(minimum_words == [expected_minimum], (n, r, minimum_words))
        second_u = r * r + 1
        second_words = sorted(word for word, u in pairs if u == second_u)
        expected_second = sorted(expected_second_words(n, r))
        require(second_words == expected_second, (n, r, second_words, expected_second))
        if r == n:
            require(len(pairs) == 1 and not second_words, (n, r, pairs))
        orbit_images += check_lowest_f_orbits(n, r)
        row = {
            "depth": r, "words": len(pairs),
            "minimum_exponent": minimum_u, "minimum_coefficient": len(minimum_words),
            "minimum_word": expected_minimum,
            "second_exponent": second_u if second_words else None,
            "second_coefficient": len(second_words), "second_words": second_words,
            "distribution_sha256": hashlib.sha256(
                canonical_bytes(sorted(distribution.items()))).hexdigest(),
        }
        update_digest(layer_digest, row)
        layer_rows.append(row)
    require(deletion_count == len(objects) - len(layers[0]), n)
    require(parent_same + parent_drop == deletion_count, n)
    return {
        "order": n, "words": len(objects), "depth_layers": len(layer_rows),
        "first_valley_deletions": deletion_count,
        "parent_depth_r": parent_same, "parent_depth_r_minus_1": parent_drop,
        "zero_crossing_F_round_trips": zero_crossings,
        "positive_crossing_deletions": deletion_count - zero_crossings,
        "dyck_valley_bound_checks": dyck_valley_checks,
        "lowest_F_orbit_images_checked": orbit_images,
        "layers": layer_rows,
        "word_records_sha256": word_digest.hexdigest(),
        "deletion_records_sha256": deletion_digest.hexdigest(),
        "layer_records_sha256": layer_digest.hexdigest(),
    }


def exact_examples():
    rows = []
    for n, r in ((4, 2), (3, 1)):
        expected = [minimum_word(n, r)] + sorted(expected_second_words(n, r))
        objects = []
        for word in expected:
            require(depth(word) == r, (n, r, word))
            objects.append({"word": word, "U": statistics(word)["U"]})
        require([row["U"] for row in objects] == [r * r] + [r * r + 1] * (n - r),
                (n, r, objects))
        rows.append({"order": n, "depth": r, "words": objects,
                     "lowest_two_coefficients": [1, n - r]})
    require([[row["word"] for row in rows[0]["words"]]] ==
            [["00111100", "00111010", "11000011"]], rows)
    require([[row["word"] for row in rows[1]["words"]]] ==
            [["011100", "011010", "110001"]], rows)
    return rows


def build_analysis():
    censuses = [order_census(n) for n in CENSUS_ORDERS]
    return {
        "metadata": {
            "witness_kind": "oblomkov-valley-lowest-terms-round226-v1",
            "round": 226, "section": 232, "date": "2026-12-11",
            "title": "Oblomkov first-valley deletion and the lowest two terms of every depth layer",
            "construction_reads_target_coefficients": False,
            "target_file_read": False, "saved_target_compared": False,
            "solver_used": False, "old_formal_witnesses_modified": False,
            "github_uploaded": False, "update_package_created": False,
            "full_repository_tests_run": False, "next_round_started": False,
            "natural_area_partner_constructed": False, "original_problem_solved": False,
            "general_marginal_theorem_proved": False, "U_depth_recurrence_proved": False,
            "depth_layer_lowest_two_terms_proved": True,
            "area_target_individual_second_exponent_identified": False,
        },
        "arbitrary_order_results": {
            "first_valley_deletion": "For depth r>=1, delete the 01 around the first lowest vertex. The parent depth is r-1 or r, the restored 01 has new b=1-r, and Delta U=2r-1+C.",
            "crossing_formula": "C=N_m(z)+N_(m+1)^before(z), m=1-r. Parent depth r forces C>=1 and Delta U>=2r.",
            "zero_crossing_branch": "C=0 iff the parent has depth r-1 and w=F(parent), where F is the round-225 first-minimum 01 insertion.",
            "dyck_basis": "On ordinary Dyck words, U=0 has the unique word 1^m0^m; U=1 has exactly E_(m,j)=1^(m-j)0 1^j 0^(m-1), 1<=j<=m-1.",
            "layer_minimum": "Every depth-r word has U>=r^2. Equality holds uniquely at 0^r1^n0^(n-r)=F^r(1^(n-r)0^(n-r)).",
            "positive_depth_second": "For 1<=r<n, the U=r^2+1 words are exactly A_(n,r)=1^(n-r)0^n1^r and B_(n,r,j)=0^r1^(n-j)0 1^j 0^(n-r-1), 1<=j<=n-r-1.",
            "generating_function_prefix": "For 1<=r<n, Q_(n,r)=x^(r^2)(1+(n-r)x+x^2 Qtilde_(n,r)); Q_(n,n)=x^(n^2). The Dyck prefix is 1+(n-1)x for n>=2.",
            "proof_location": "文档/定理/Oblomkov最低谷删除与深度层最低两项.md, Theorems 232.1--232.4",
        },
        "finite_censuses": censuses,
        "exact_examples": exact_examples(),
        "evidence_summary": {
            "orders": list(CENSUS_ORDERS),
            "balanced_words": sum(row["words"] for row in censuses),
            "depth_layers": sum(row["depth_layers"] for row in censuses),
            "first_valley_deletions": sum(row["first_valley_deletions"] for row in censuses),
            "zero_crossing_F_round_trips": sum(row["zero_crossing_F_round_trips"] for row in censuses),
            "lowest_F_orbit_images_checked": sum(row["lowest_F_orbit_images_checked"] for row in censuses),
            "all_65_layer_minima_and_second_sets_pass": True,
            "finite_computation_is_not_general_proof": True,
            "general_U_depth_recurrence_remains_unproved": True,
            "general_marginal_remains_unresolved": True,
        },
        "scope_boundary": "Only the lowest two exponents and their explicit words are classified. No complete Q_(n,r) recurrence, general U/area marginal, natural area partner, area-target individual second exponent, complete target decomposition, or original-problem solution is claimed.",
    }


def verify_witness():
    raw = WITNESS.read_bytes()
    value = json.loads(raw)
    require(raw == canonical_bytes(value), "noncanonical bytes")
    require(value == build_analysis(), "content mismatch")


def main(argv=None):
    parser = argparse.ArgumentParser()
    parser.add_argument("--verify", action="store_true")
    args = parser.parse_args(argv)
    if args.verify:
        verify_witness()
        print(f"verified {WITNESS}", file=sys.stderr)
        return
    sys.stdout.buffer.write(canonical_bytes(build_analysis()))


if __name__ == "__main__":
    main()
