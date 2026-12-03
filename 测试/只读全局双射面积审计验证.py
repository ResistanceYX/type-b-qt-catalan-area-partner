#!/usr/bin/env python3
"""Independent standard-library verifier for the round-93 global-map witness.

No project module is imported and no file is written.  Stored targets are read
only after all target-independent maps have been rebuilt.  General formulas and
finite target comparisons are checked separately.
"""

import argparse
import collections
import hashlib
import itertools
import json
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
WITNESS = ROOT / "见证/运输/global-bijection-area-audit.json"
TARGETS = ROOT / "data/polynomials.json"
SHA256 = "6be31de72bac2a4d0c69046db1dfa68a2e089cdebe2ca6ab0fe830ce687303c9"
BYTES = 852750


class VerificationError(ValueError):
    pass


def require(condition, message):
    if not condition:
        raise VerificationError(message)


def paths(n):
    result = []
    for letters in itertools.product("NE", repeat=2 * n):
        word = "".join(letters)
        height = 0
        legal = True
        for step in word:
            height += 1 if step == "N" else -1
            if height < 0:
                legal = False
                break
        if legal:
            result.append(word)
    return result


def cells(word):
    n = len(word) // 2
    x = y = 0
    result = set()
    for step in word:
        if step == "N":
            capacity = min(y, 2 * n - y)
            result.update((i, y) for i in range(x, capacity))
            y += 1
        else:
            x += 1
    return frozenset(result)


def area(word):
    return len(cells(word))


def poset(n):
    return frozenset((i, j) for i in range(2 * n) for j in range(2 * n)
                     if i < j and i + j <= 2 * n - 1)


def rowmotion(ideal, root_poset):
    below = {p: frozenset(q for q in root_poset
                          if q[0] >= p[0] and q[1] <= p[1] and q != p)
             for p in root_poset}
    outside = root_poset - ideal
    generators = {p for p in outside if not (below[p] & outside)}
    return frozenset(q for p in generators for q in below[p] | {p})


def promotion(word):
    height = 0
    first_return = None
    for position, step in enumerate(word, 1):
        height += 1 if step == "N" else -1
        if height == 0:
            first_return = position // 2
            break
    core = list(word[1:])
    if first_return is None:
        return "".join(core) + "N"
    position = 2 * first_return - 1
    require(core[position - 1] == "E", word)
    core[position - 1] = "N"
    return "".join(core) + "E"


def evacuation(word):
    rows = [[i + 1 for i, step in enumerate(word) if step == letter]
            for letter in "NE"]
    lengths = [len(row) for row in rows]
    result = [[None] * lengths[0], [None] * lengths[1]]
    for label in range(len(word), 0, -1):
        row = column = 0
        rows[0][0] = None
        while True:
            choices = []
            if column + 1 < len(rows[row]):
                choices.append((rows[row][column + 1], row, column + 1))
            other = row + 1
            if other < 2 and column < len(rows[other]):
                choices.append((rows[other][column], other, column))
            choices = [choice for choice in choices if choice[0] is not None]
            if not choices:
                break
            _, next_row, next_column = min(choices)
            rows[row][column] = rows[next_row][next_column]
            rows[next_row][next_column] = None
            row, column = next_row, next_column
        require(column == len(rows[row]) - 1 and rows[row][column] is None,
                (word, label, rows))
        rows[row].pop()
        result[row][column] = label
    output = ["?"] * len(word)
    for row, letter in zip(result, "NE"):
        for value in row:
            output[value - 1] = letter
    return "".join(output)


def closure(word):
    return word + "".join("E" if step == "N" else "N" for step in reversed(word))


def e_before(word):
    east = 0
    result = []
    for step in word:
        if step == "E":
            east += 1
        else:
            result.append(east)
    return result


def zeta_c(word):
    vector = [i - east for i, east in enumerate(e_before(word), 1)]
    output = []
    for i in range(len(vector), -1, -1):
        for value in vector:
            if value == -i - 1:
                output.append("E")
            elif value == -i:
                output.append("N")
        for value in reversed(vector):
            if value == i + 1:
                output.append("E")
            elif value == i:
                output.append("N")
    return "".join(output)


def zeta_b(word):
    lam = e_before(word)
    n = len(lam)
    if n % 4 in (0, 3):
        mu = [lam[i] - i - 1 for i in range(n)]
    else:
        mu = [lam[i] - i - 1 for i in range(n - 1)] + [n + 1 - lam[-1]]

    def plus(j, reverse=False):
        sequence = reversed(mu) if reverse else mu
        return "".join("N" if x == j else "E" if x == j + 1 else "" for x in sequence)

    def minus(j, reverse=False):
        sequence = reversed(mu) if reverse else mu
        return "".join("N" if x == -j else "E" if x == -j - 1 else "" for x in sequence)

    segments = []
    for j in range(2 * n, 0, -1):
        segments.extend([minus(j, True), plus(j)])
    segments.extend([minus(0, True), ("N" + plus(0))[:-1]])
    return "".join(segments)


def folded(word, kind):
    image = (zeta_b if kind == "B" else zeta_c)(closure(word))
    return {"input": word, "closure": closure(word), "zeta_image": image,
            "first_half": image[:len(word)],
            "zeta_image_is_central": image == closure(image[:len(word)])}


def terms(counter):
    return [[a, s, counter[a, s]] for a, s in sorted(counter)]


def marginal_terms(counter):
    return [[a, counter[a]] for a in sorted(counter)]


def power(mapping, exponent):
    result = {word: word for word in mapping}
    for _ in range(exponent):
        result = {word: mapping[result[word]] for word in mapping}
    return result


def collision_certificate(n, kind):
    require(n >= 2, n)
    if n == 2:
        left, right, expected = "NNEE", "NENN", "NNEN"
    elif n == 3:
        left, right, expected = "NNNNEE", "NNNEEE", "NNENEN"
    else:
        left, right, expected = "N" * (2 * n), "NE" + "N" * (2 * n - 2), "NE" * n
    left_record, right_record = folded(left, kind), folded(right, kind)
    require(left_record["first_half"] == right_record["first_half"] == expected,
            (n, kind, left_record, right_record))
    return {"n": n, "kind": kind, "left": left, "right": right,
            "common_first_half": expected,
            "left_zeta_image": left_record["zeta_image"],
            "right_zeta_image": right_record["zeta_image"],
            "distinct_inputs": True, "not_injective": True}


def closed_form(n, kind):
    word = "N" * (2 * n - 1) + "E"
    record = folded(word, kind)
    expected = "NNEE" + "NE" * (2 * n - 2)
    expected_half = "NN" if n == 1 else "NNEE" + "NE" * (n - 2)
    require(record["zeta_image"] == expected and record["first_half"] == expected_half,
            (n, kind, record))
    if n >= 2:
        require(not record["zeta_image_is_central"], (n, kind))
    record.update({"n": n, "kind": kind, "expected_zeta_image": expected,
                   "general_noncentral_for_n_at_least_2": n >= 2})
    return record


def verify(path=WITNESS, target_path=TARGETS):
    raw = Path(path).read_bytes()
    require(len(raw) == BYTES, len(raw))
    require(hashlib.sha256(raw).hexdigest() == SHA256, "witness hash")
    saved = json.loads(raw)
    metadata = saved["metadata"]
    require(metadata["witness_kind"] == "global-bijection-area-audit", metadata)
    require(metadata["round"] == 93 and metadata["max_n"] == 5, metadata)
    require(metadata["formula_max_n"] == 30, metadata)
    require(metadata["construction_reads_target_coefficients"] is False, metadata)
    require(metadata["natural_area_partner_constructed"] is False, metadata)
    require(metadata["original_problem_solved"] is False, metadata)

    # This entire loop reconstructs candidates before the target file is read.
    independent_orders = []
    for n in range(1, 6):
        words = paths(n)
        legal = set(words)
        zero, full = "NE" * n, "N" * (2 * n)
        promo = {word: promotion(word) for word in words}
        evac = {word: evacuation(word) for word in words}
        require(set(promo.values()) == legal and set(evac.values()) == legal, n)
        inverse = {image: word for word, image in promo.items()}
        lookup = {cells(word): word for word in words}
        root_poset = poset(n)
        row = {word: lookup[rowmotion(cells(word), root_poset)] for word in words}
        require(set(row.values()) == legal, n)
        candidates = [("identity", {word: word for word in words}),
                      ("promotion", promo), ("inverse_promotion", inverse),
                      ("evacuation", evac)]
        candidates += [("rowmotion_identity" if k == 0 else f"rowmotion_power_{k}",
                        power(row, k)) for k in range(2 * n)]
        independent_orders.append((n, words, candidates))

    target_document = json.loads(Path(target_path).read_text())
    targets = {case["n"]: collections.Counter(
        {(a, s): multiplicity for a, s, multiplicity in case["terms"]})
        for case in target_document["cases"]}

    candidate_count = 0
    exact_matches = []
    for order, (n, words, candidates) in zip(saved["candidate_audit"]["orders"],
                                              independent_orders):
        require(order["n"] == n and order["path_count"] == len(words), n)
        require(order["candidate_count"] == len(candidates), n)
        zero, full = "NE" * n, "N" * (2 * n)
        for record, (name, mapping) in zip(order["candidates"], candidates):
            candidate_count += 1
            require(record["name"] == name and record["n"] == n, (n, name))
            joint = collections.Counter((area(word), area(mapping[word])) for word in words)
            require(record["joint_terms"] == terms(joint), (n, name, "joint"))
            compact = json.dumps(terms(joint), separators=(",", ":")).encode()
            require(record["joint_sha256"] == hashlib.sha256(compact).hexdigest(),
                    (n, name, "digest"))
            area_marginal = collections.Counter()
            partner_marginal = collections.Counter()
            for (a, s), multiplicity in joint.items():
                area_marginal[a] += multiplicity
                partner_marginal[s] += multiplicity
            require(area_marginal == partner_marginal, (n, name, "marginal"))
            require(record["area_marginal_terms"] == marginal_terms(area_marginal), (n, name))
            endpoints = {"zero_image": mapping[zero],
                         "zero_image_area": area(mapping[zero]),
                         "full_image": mapping[full],
                         "full_image_area": area(mapping[full]),
                         "endpoint_compatible": mapping[zero] == full and mapping[full] == zero}
            require(record["endpoints"] == endpoints, (n, name, "endpoints"))
            target = targets[n]
            missing, extra = target - joint, joint - target
            target_audit = {"exact_match": not missing and not extra,
                            "missing_terms": terms(missing), "extra_terms": terms(extra),
                            "target_status": ("published_or_cyclic_record" if n <= 4 else
                                              "reported_direct_computation_not_independently_recomputed"),
                            "comparison_is_finite_not_general_proof": True}
            require(record["target_audit"] == target_audit, (n, name, "target audit"))
            if not missing and not extra:
                exact_matches.append({"n": n, "name": name})
    require(candidate_count == 50, candidate_count)
    require(exact_matches == [{"n": 1, "name": "rowmotion_power_1"}], exact_matches)

    expected_distinct = {1: 2, 2: 5, 3: 15, 4: 42, 5: 117}
    for order in saved["folded_zeta"]["orders"]:
        n = order["n"]
        words = paths(n)
        for record in order["types"]:
            kind = record["kind"]
            images = {word: folded(word, kind) for word in words}
            fibers = collections.defaultdict(list)
            for word in words:
                fibers[images[word]["first_half"]].append(word)
            collisions = [{"output": output, "inputs": sorted(inputs)}
                          for output, inputs in sorted(fibers.items()) if len(inputs) > 1]
            require(record["path_count"] == len(words), (n, kind))
            require(record["distinct_first_half_count"] == len(fibers) == expected_distinct[n],
                    (n, kind, len(fibers)))
            require(record["is_global_bijection"] == (n == 1), (n, kind))
            require(record["central_zeta_image_count"] == sum(
                image["zeta_image_is_central"] for image in images.values()), (n, kind))
            require(record["collision_count"] == len(collisions), (n, kind))
            require(record["collision_examples"] == collisions[:8], (n, kind))
            require(record["uniform_collision"] == (collision_certificate(n, kind)
                                                     if n >= 2 else None), (n, kind))
            require(record["noncentral_family"] == closed_form(n, kind), (n, kind))
    require(saved["folded_zeta"]["closed_form_regression"] == [
        closed_form(n, kind) for n in range(1, 31) for kind in ("B", "C")
    ], "closed-form regression")

    for certificate in saved["endpoint_obstructions"]:
        n = certificate["n"]
        zero, full = "NE" * n, "N" * (2 * n)
        require(certificate["zero"] == zero and certificate["full"] == full, n)
        require(area(zero) == 0 and area(full) == n * n, n)
        require(promotion(full) == full and evacuation(full) == full, n)
        require(certificate["necessary_partner_values"] == {"zero": n * n, "full": 0}, n)
        require(certificate["necessary_bijection_images"] == {"zero": full, "full": zero}, n)
        require(certificate["promotion"]["zero_shape"] == [n, 0], n)
        require(certificate["promotion"]["full_shape"] == [n, n], n)
        require(certificate["promotion"]["all_integer_powers_excluded"] is True, n)
        require(certificate["evacuation"]["all_integer_powers_excluded"] is True, n)
        r = 2 * n - 2
        principal = "N" * (r + 1) + "".join(
            "E" if index % 2 == 0 else "N" for index in range(2 * n - r - 1))
        band_area = r * n - (r * r) // 4
        require(band_area == n * n - 1, n)
        row = certificate["rowmotion"]
        require(row["order"] == 2 * n, n)
        require(row["zero_to_full_exponents_mod_order"] == [2 * n - 1], n)
        require(row["full_image_at_forced_exponent"] == principal, n)
        require(row["full_image_area_at_forced_exponent"] == band_area, n)
        require(row["all_integer_powers_excluded"] == (n >= 2), n)
        require(row["sole_exception"] == (n == 1), n)

    summary = saved["summary"]
    require(summary["candidate_count"] == 50, summary)
    require(summary["exact_target_matches"] == exact_matches, summary)
    require(summary["promotion_and_evacuation_pure_powers_excluded_for_all_n"] is True, summary)
    require(summary["rowmotion_pure_powers_excluded_for_all_n_at_least_2"] is True, summary)
    require(summary["uniform_folded_zeta_nonbijection_for_all_n_at_least_2"] is True, summary)
    require(summary["direct_area_pullback_subroute_closed"] is True, summary)
    require(summary["all_bijections_or_conjugates_excluded"] is False, summary)
    require(summary["all_nonarea_statistics_excluded"] is False, summary)
    return {"status": "ok", "round": 93, "candidates_checked": candidate_count,
            "folded_zeta_orders_checked": 5, "closed_form_cases_checked": 60,
            "endpoint_certificates_checked": 30, "bytes": len(raw), "sha256": SHA256}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("witness", nargs="?", type=Path, default=WITNESS)
    parser.add_argument("--targets", type=Path, default=TARGETS)
    args = parser.parse_args()
    print(json.dumps(verify(args.witness, args.targets), ensure_ascii=False, sort_keys=True))


if __name__ == "__main__":
    main()
