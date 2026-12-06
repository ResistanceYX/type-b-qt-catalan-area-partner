#!/usr/bin/env python3
"""Round-171 standard-library-only independent replay.

No project module, solver, or saved target is imported or read.  Central Dyck
diagrams, strict root-filter coordinates, successor images, dinv, actual inverse
paths, all formulas, and the complete canonical witness are rebuilt independently.
"""
from __future__ import annotations

import hashlib
import json
import math
from pathlib import Path


ROOT = Path(__file__).resolve().parents[1]
WITNESS = ROOT / "见证" / "运输" / "self-conjugate-successor.json"
EXHAUSTIVE_MAX_ORDER = 7
FORMULA_MAX_FAMILY = 50
ENDPOINT_MAX_ORDER = 50


def require(condition, message):
    if not condition:
        raise ValueError(message)


def canonical_bytes(value):
    return (json.dumps(value, ensure_ascii=False, sort_keys=True,
                       separators=(",", ":")) + "\n").encode("utf-8")


def partition(values, strict=False):
    values = tuple(values)
    require(all(type(x) is int and x > 0 for x in values), values)
    if strict:
        require(all(values[i] > values[i + 1] for i in range(len(values) - 1)), values)
    else:
        require(all(values[i] >= values[i + 1] for i in range(len(values) - 1)), values)
    return values


def conjugate(gamma):
    gamma = partition(gamma)
    return tuple(sum(row >= column for row in gamma)
                 for column in range(1, (gamma[0] if gamma else 0) + 1))


def is_self_conjugate(gamma):
    return conjugate(gamma) == partition(gamma)


def strict_upper(gamma):
    gamma = partition(gamma)
    require(is_self_conjugate(gamma), gamma)
    upper = tuple(row - i for i, row in enumerate(gamma) if row > i)
    require(partition(upper, strict=True) == upper, (gamma, upper))
    return upper


def doubled(mu):
    mu = partition(mu, strict=True)
    cells = set()
    for i, part in enumerate(mu):
        for j in range(i, i + part):
            cells.add((i, j))
            cells.add((j, i))
    height = max([len(mu), mu[0] if mu else 0])
    gamma = partition(sum(r == i for r, _ in cells) for i in range(height))
    require(is_self_conjugate(gamma), (mu, gamma))
    require(strict_upper(gamma) == mu, (mu, gamma))
    return gamma


def paths(n):
    require(type(n) is int and n >= 1, n)
    answer = []

    def visit(x, y, prefix):
        if len(prefix) == 2 * n:
            answer.append(prefix)
            return
        visit(x, y + 1, prefix + "N")
        if x < y:
            visit(x + 1, y, prefix + "E")

    visit(0, 0, "")
    return answer


def area(word):
    n = len(word) // 2
    x = y = 0
    result = 0
    for step in word:
        if step == "N":
            result += min(y, 2 * n - y) - x
            y += 1
        else:
            x += 1
    return result


def root_filter_partition(n, word):
    require(len(word) == 2 * n, (n, word))
    ideal = set()
    x = y = 0
    for step in word:
        if step == "N":
            for i in range(x, min(y, 2 * n - y)):
                ideal.add((i, y))
            y += 1
        else:
            require(x < y, (n, word))
            x += 1
    roots = {(i, j) for i in range(2 * n) for j in range(2 * n)
             if i < j and i + j <= 2 * n - 1}
    transformed = {(i, 2 * n - 1 - j) for i, j in roots - ideal}
    lengths = []
    row = 0
    while any(i == row for i, _ in transformed):
        entries = sorted(j for i, j in transformed if i == row)
        require(entries == list(range(row, row + len(entries))), (n, word, row))
        lengths.append(len(entries))
        row += 1
    mu = partition(lengths, strict=True)
    shifted = {(i, j) for i, part in enumerate(mu) for j in range(i, i + part)}
    require(shifted == transformed, (n, word, mu))
    require(sum(mu) == n * n - area(word), (n, word, mu))
    return mu


def central_diagram_and_dinv(word):
    mirror = "".join("E" if step == "N" else "N" for step in reversed(word))
    closure = word + mirror
    x = y = 0
    vector = []
    for step in closure:
        if step == "N":
            vector.append(y - x)
            y += 1
        else:
            x += 1
    require(x == y == len(word), (word, closure))
    padded = [0] * len(vector)
    for i, value in enumerate(vector):
        require(0 <= value <= i, (i, value))
        padded[-1 - i] = i - value
    while padded and padded[-1] == 0:
        padded.pop()
    gamma = partition(padded)
    raw_dinv = sum(vector[i] - vector[j] in (0, 1)
                   for i in range(len(vector)) for j in range(i + 1, len(vector)))
    return gamma, raw_dinv


def local(word):
    n = len(word) // 2
    gamma, raw_dinv = central_diagram_and_dinv(word)
    mu = root_filter_partition(n, word)
    require(doubled(mu) == gamma, (word, mu, gamma))
    return {
        "word": word,
        "area": area(word),
        "gamma": list(gamma),
        "mu": list(mu),
        "raw_dinv": raw_dinv,
    }


def path_from_partition(n, mu):
    """Invert one strict root filter by scanning the successive path rows."""
    mu = partition(mu, strict=True)
    shifted = {(i, j) for i, part in enumerate(mu) for j in range(i, i + part)}
    triangle = {(i, j) for i in range(n) for j in range(i, 2 * n - 1 - i)}
    require(shifted <= triangle, (n, mu))
    roots = {(i, j) for i in range(2 * n) for j in range(2 * n)
             if i < j and i + j <= 2 * n - 1}
    root_filter = {(i, 2 * n - 1 - j) for i, j in shifted}
    ideal = roots - root_filter
    word = []
    x = y = previous = 0
    while len(word) < 2 * n:
        capacity = min(y, 2 * n - y)
        entries = [i for i, j in ideal if j == y]
        new_x = min(entries) if entries else capacity
        if new_x < previous:
            while len(word) < 2 * n:
                require(x < y, (n, mu, "terminal E"))
                word.append("E")
                x += 1
            break
        while previous < new_x:
            require(x < y, (n, mu, "E"))
            word.append("E")
            x += 1
            previous += 1
        if len(word) < 2 * n:
            word.append("N")
            y += 1
    result = "".join(word)
    require(root_filter_partition(n, result) == mu, (n, mu, result))
    require(area(result) == n * n - sum(mu), (n, mu, result))
    return result


def in_domain(gamma):
    gamma = partition(gamma)
    return not gamma or gamma[0] <= len(gamma) + 2


def successor(gamma):
    gamma = partition(gamma)
    require(in_domain(gamma), gamma)
    raw = (len(gamma) + 1,) + tuple(row - 1 for row in gamma)
    return partition(x for x in raw if x > 0)


def fits(gamma, triangle_order):
    gamma = partition(gamma)
    return all(row <= triangle_order - 1 - i for i, row in enumerate(gamma))


def dinv(gamma):
    """Independent cell computation using the conjugate for every leg."""
    gamma = partition(gamma)
    transpose = conjugate(gamma)
    count = 0
    for i, row in enumerate(gamma, 1):
        for j in range(1, row + 1):
            arm = row - j
            leg = transpose[j - 1] - i
            count += arm - leg in (0, 1)
    return count


def deficit(gamma):
    return sum(gamma) - dinv(gamma)


def even_staircase(m):
    return tuple(x for x in range(2 * m, 0, -2) for _ in range(2))


def odd_staircase(m):
    return (2 * m + 1,) + tuple(x for x in range(2 * m - 1, 0, -2) for _ in range(2))


def source_size(m):
    return m * (m + 1) + (m + 1) // 2


def target_size(m):
    return m * (m + 1) + 1 + m // 2


def source_word(m):
    return ("NNEE" * (m + 1))[:2 * m + 2]


def empty_certificate(n):
    source = local("N" * (2 * n))
    target_word = path_from_partition(n, (1,))
    target = local(target_word)
    image = successor(())
    second = successor(image)
    require(source["gamma"] == [] and image == (1,), n)
    require(target["gamma"] == [1], n)
    require((source["area"], target["area"]) == (n * n, n * n - 1), n)
    require((source["raw_dinv"], target["raw_dinv"]) == (0, 1), n)
    require(second == (2,) and not is_self_conjugate(second), second)
    return {
        "order": n,
        "source_word": "N" * (2 * n),
        "target_word": target_word,
        "gamma": [],
        "successor_gamma": [1],
        "mu": [],
        "rho": [1],
        "area": n * n,
        "successor_area": n * n - 1,
        "area_drop": 1,
        "dinv": 0,
        "successor_dinv": 1,
        "deficit": 0,
        "successor_deficit": 0,
        "second_successor_gamma": [2],
        "second_image_self_conjugate": False,
    }


def family_certificate(m):
    n = m + 1
    gamma = even_staircase(m)
    image = successor(gamma)
    require(image == odd_staircase(m), (m, image))
    require(is_self_conjugate(gamma) and is_self_conjugate(image), m)
    require(fits(gamma, 2 * n) and fits(image, 2 * n), m)
    require(not fits(gamma, 2 * n - 1), m)
    mu = strict_upper(gamma)
    rho = strict_upper(image)
    require(doubled(mu) == gamma and doubled(rho) == image, m)
    require(sum(gamma) == 2 * m * (m + 1), m)
    require(sum(image) == sum(gamma) + 1, m)
    require(sum(mu) == source_size(m) and sum(rho) == target_size(m), m)
    require(len(mu) == 2 * ((m + 1) // 2), m)
    require(len(rho) == 1 + 2 * (m // 2), m)
    word = source_word(m)
    require(path_from_partition(n, mu) == word, m)
    target_word = path_from_partition(n, rho)
    source = local(word)
    target = local(target_word)
    require(source["gamma"] == list(gamma) and source["mu"] == list(mu), m)
    require(target["gamma"] == list(image) and target["mu"] == list(rho), m)
    vector = (0, 1) * (m + 1)
    pair_dinv = sum(vector[i] - vector[j] in (0, 1)
                    for i in range(len(vector)) for j in range(i + 1, len(vector)))
    expected = 3 * m * (m + 1) // 2
    require(pair_dinv == expected == dinv(gamma) == source["raw_dinv"], m)
    require(dinv(image) == expected + 1 == target["raw_dinv"], m)
    expected_deficit = m * (m + 1) // 2
    require(deficit(gamma) == deficit(image) == expected_deficit, m)
    drop = source["area"] - target["area"]
    require(drop == int(m % 2 == 0), (m, drop))
    second = successor(image)
    require(not is_self_conjugate(second), (m, second))
    return {
        "m": m,
        "minimal_type_b_order": n,
        "gamma": list(gamma),
        "successor_gamma": list(image),
        "mu": list(mu),
        "rho": list(rho),
        "gamma_size": sum(gamma),
        "successor_gamma_size": sum(image),
        "mu_size": sum(mu),
        "rho_size": sum(rho),
        "mu_length": len(mu),
        "rho_length": len(rho),
        "strict_size_delta": sum(rho) - sum(mu),
        "dinv": expected,
        "successor_dinv": expected + 1,
        "deficit": expected_deficit,
        "successor_deficit": expected_deficit,
        "source_word": word,
        "target_word": target_word,
        "area": source["area"],
        "successor_area": target["area"],
        "area_drop": drop,
        "area_compatible": drop == 1,
        "second_successor_gamma": list(second),
        "second_image_self_conjugate": False,
    }


def path_record(n, word):
    source = local(word)
    gamma = tuple(source["gamma"])
    mu = tuple(source["mu"])
    require(is_self_conjugate(gamma) and fits(gamma, 2 * n), (n, word))
    image = successor(gamma)
    image_dinv = dinv(image)
    require(sum(image) == sum(gamma) + 1, (n, word))
    require(image_dinv == source["raw_dinv"] + 1, (n, word))
    require(deficit(image) == deficit(gamma), (n, word))
    row = {
        "order": n,
        "source_word": word,
        "area": source["area"],
        "gamma": list(gamma),
        "mu": list(mu),
        "successor_gamma": list(image),
        "successor_size_delta": 1,
        "dinv": source["raw_dinv"],
        "successor_dinv": image_dinv,
        "deficit": deficit(gamma),
        "successor_deficit": deficit(image),
        "successor_fits_same_triangle": fits(image, 2 * n),
        "successor_self_conjugate": is_self_conjugate(image),
        "transported_arrow": False,
        "area_compatible": False,
    }
    if not row["successor_self_conjugate"]:
        return row
    require(row["successor_fits_same_triangle"], (n, word, gamma, image))
    rho = strict_upper(image)
    target_word = path_from_partition(n, rho)
    target = local(target_word)
    require(target["gamma"] == list(image), (n, word))
    drop = source["area"] - target["area"]
    second = successor(image)
    require(not is_self_conjugate(second), (n, word, second))
    if not gamma:
        family = "empty"
        m = 0
        require(drop == 1, (n, word, drop))
    else:
        m = len(gamma) // 2
        family = "even_pair_staircase"
        require(1 <= m <= n - 1, (n, word, m))
        require(gamma == even_staircase(m) and image == odd_staircase(m), (n, word, m))
        require(mu == strict_upper(gamma) and rho == strict_upper(image), (n, word, m))
        require(drop == int(m % 2 == 0), (n, word, drop))
    row.update({
        "transported_arrow": True,
        "family": family,
        "m": m,
        "rho": list(rho),
        "target_word": target_word,
        "successor_area": target["area"],
        "area_drop": drop,
        "area_compatible": drop == 1,
        "strict_size_delta": sum(rho) - sum(mu),
        "second_successor_gamma": list(second),
        "second_image_self_conjugate": False,
    })
    return row


def order_certificate(n):
    records = [path_record(n, word) for word in paths(n)]
    transported = [row for row in records if row["transported_arrow"]]
    decreasing = [row for row in transported if row["area_compatible"]]
    stationary = [row for row in transported if not row["area_compatible"]]
    require(len(records) == math.comb(2 * n, n), n)
    require(len(transported) == n, n)
    require(len(decreasing) == (n + 1) // 2, n)
    require(len(stationary) == n // 2, n)
    require({row["m"] for row in transported} == set(range(n)), n)
    require(all(not row["second_image_self_conjugate"] for row in transported), n)
    return {
        "order": n,
        "paths_checked": len(records),
        "successor_size_dinv_deficit_checks": len(records),
        "successor_images_in_same_triangle": sum(
            row["successor_fits_same_triangle"] for row in records),
        "self_conjugate_successor_arrows": len(transported),
        "area_decreasing_arrows": len(decreasing),
        "area_stationary_arrows": len(stationary),
        "two_step_self_conjugate_chains": 0,
        "transported_records": transported,
    }


def rebuild():
    endpoints = [empty_certificate(n) for n in range(1, ENDPOINT_MAX_ORDER + 1)]
    families = [family_certificate(m) for m in range(1, FORMULA_MAX_FAMILY + 1)]
    orders = [order_certificate(n) for n in range(1, EXHAUSTIVE_MAX_ORDER + 1)]
    order_two = [path_record(2, word) for word in paths(2)]
    return {
        "metadata": {
            "round": 171,
            "section": 177,
            "title": "Self-conjugate HLLL successor transport and the no-two-step-chain obstruction",
            "target_file_read": False,
            "saved_target_compared": False,
            "solver_used": False,
            "central_closure_and_doubled_coordinate_used": True,
            "successor_dinv_proposed_as_partner": False,
            "natural_area_partner_constructed": False,
            "individual_second_exponent_identified": False,
            "original_problem_solved": False,
            "literature_boundary": (
                "The successor definition and its size/dinv/deficit properties explicitly "
                "reproduce Han--Lee--Li--Loehr, arXiv:2003.03896, section 2.3. Their "
                "general global-chain decomposition remains a conjecture; their deficit "
                "at most 11 theorem is not a complete Type-A or Type-B partner theorem."
            ),
            "novelty_search": (
                "Public searches for the successor restricted to self-conjugate partitions "
                "did not detect the paired-staircase classification. This is 'not detected "
                "in public searches', not an external-priority claim."
            ),
        },
        "definitions": {
            "successor_domain": "gamma_1 <= ell(gamma)+2",
            "successor": "nu(gamma)=(ell(gamma)+1,gamma_1-1,...,gamma_ell-1), deleting zero parts",
            "dinv": "number of cells with arm-leg in {0,1}",
            "deficit": "|gamma|-dinv(gamma)",
            "type_b_coordinate": "gamma(D)=double(mu(D)); area(D)=n^2-|mu(D)|",
            "E_m": "(2m,2m,2m-2,2m-2,...,2,2)",
            "O_m": "nu(E_m)=(2m+1,2m-1,2m-1,...,1,1)",
            "transported_arrow": (
                "D and the unique path of strict_upper(nu(gamma(D))) both exist at the "
                "same order, and nu(gamma(D)) is self-conjugate"
            ),
            "area_compatible": "the transported arrow lowers the original Type-B area by exactly one",
            "two_step_chain": "two consecutive transported arrows, equivalently three actual paths",
        },
        "empty_arrow_certificates": endpoints,
        "paired_staircase_certificates": families,
        "exhaustive_orders": orders,
        "order_two_explicit_records": order_two,
        "summary": {
            "exhaustive_order_range": [1, EXHAUSTIVE_MAX_ORDER],
            "paths_checked": sum(row["paths_checked"] for row in orders),
            "successor_size_dinv_deficit_checks": sum(
                row["successor_size_dinv_deficit_checks"] for row in orders),
            "successor_images_in_same_triangle": sum(
                row["successor_images_in_same_triangle"] for row in orders),
            "self_conjugate_successor_arrows": sum(
                row["self_conjugate_successor_arrows"] for row in orders),
            "area_decreasing_arrows": sum(row["area_decreasing_arrows"] for row in orders),
            "area_stationary_arrows": sum(row["area_stationary_arrows"] for row in orders),
            "two_step_self_conjugate_chains": 0,
            "empty_arrow_formula_orders": len(endpoints),
            "paired_staircase_formula_families": len(families),
            "area_compatible_formula_families": sum(row["area_compatible"] for row in families),
            "partner_candidates_constructed": 0,
        },
        "evidence_boundary": {
            "arbitrary_order_results": [
                "on self-conjugate gamma, nu(gamma) is self-conjugate exactly for gamma=empty or E_m",
                "nu(empty)=(1) and nu(E_m)=O_m; neither image has a self-conjugate successor",
                "E_m and O_m occur on actual Type-B paths at order n exactly when n>=m+1",
                "with mu_m=strict_upper(E_m), |mu_m|=m(m+1)+ceil(m/2)",
                "with rho_m=strict_upper(O_m), |rho_m|=m(m+1)+1+floor(m/2)",
                "the E_m arrow lowers Type-B area by one exactly when m is even; odd m preserves area",
                "at fixed order n there are n transported arrows, (n+1)//2 lower area by one, and n//2 preserve area",
                "no two transported arrows compose, so direct successor transport gives no three-path chain",
                "dinv(E_m)=3m(m+1)/2 and dinv(O_m)=dinv(E_m)+1",
            ],
            "finite_computation": (
                "All 4706 actual paths through order 7 check successor size, dinv and deficit; "
                "28 transported arrows and their next images are enumerated. Empty-arrow formulas "
                "are replayed through order 50 and paired staircases through m=50 at minimal order. "
                "These computations do not replace the section-177 proofs."
            ),
            "saved_target_audit": (
                "Not run: no new individual second exponent or partner statistic is proposed. "
                "Saved target coefficients are not an input to this witness or its tests."
            ),
            "does_not_exclude": [
                "other HLLL local-chain operations or non-successor links",
                "a modified map not equal to the fixed successor studied here",
                "nonlocal Type-B chain constructions or a natural area partner",
                "the general Type-A global-chain conjecture",
            ],
            "natural_area_partner_constructed": False,
            "actual_individual_second_exponent_identified": False,
            "arbitrary_order_saved_target_proved": False,
            "complete_target_decomposition_constructed": False,
            "original_problem_solved": False,
        },
    }


def verify(path=WITNESS):
    raw = Path(path).read_bytes()
    saved = json.loads(raw)
    require(raw == canonical_bytes(saved), "noncanonical bytes")
    rebuilt = rebuild()
    require(saved == rebuilt, "field mismatch")
    require(raw == canonical_bytes(rebuilt), "canonical rebuild mismatch")
    return raw, saved


def main():
    raw, saved = verify()
    print(json.dumps({
        "status": "ok",
        "round": 171,
        "bytes": len(raw),
        "sha256": hashlib.sha256(raw).hexdigest(),
        "summary": saved["summary"],
    }, ensure_ascii=False, sort_keys=True, indent=2))


if __name__ == "__main__":
    main()
