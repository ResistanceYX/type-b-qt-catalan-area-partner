#!/usr/bin/env python3
"""Independent standard-library checker for 见证/坐标/two-row.json.

Reads only the supplied witness, imports no project module, opens no target file
and writes nothing.  All public checks use require(), including under python -O.
"""

from __future__ import annotations

import argparse
import collections
import hashlib
import json
import math
from pathlib import Path


class VerificationError(ValueError):
    pass


def require(condition, message):
    if not condition:
        raise VerificationError(message)


def paths(n):
    result = []
    def visit(x, y, prefix):
        if len(prefix) == 2 * n:
            result.append(prefix)
            return
        visit(x, y + 1, prefix + "N")
        if x < y:
            visit(x + 1, y, prefix + "E")
    require(type(n) is int and n >= 1, n)
    visit(0, 0, "")
    return result


def area(word):
    n = len(word) // 2
    x = y = value = 0
    for step in word:
        if step == "N":
            value += (y if y < n else 2 * n - y) - x
            y += 1
        else:
            x += 1
    return value


def valid(n, word):
    require(type(n) is int and n >= 1 and type(word) is str, (n, word))
    require(len(word) == 2 * n and set(word) <= {"N", "E"}, (n, word))
    north = east = 0
    for step in word:
        north += step == "N"
        east += step == "E"
        require(north >= east, (n, word))
    return word


def nk(word):
    n = len(word) // 2
    valid(n, word)
    return n, word.count("N") - n


def shape(n, k):
    require(type(n) is int and type(k) is int and n >= 1 and 0 <= k <= n, (n, k))
    return n + k, n - k


def tableau(word):
    nk(word)
    return (tuple(i + 1 for i, c in enumerate(word) if c == "N"),
            tuple(i + 1 for i, c in enumerate(word) if c == "E"))


def from_tableau(rows):
    require(isinstance(rows, (tuple, list)) and len(rows) == 2, rows)
    a, b = tuple(rows[0]), tuple(rows[1])
    require(len(a) >= len(b) and (len(a) - len(b)) % 2 == 0, rows)
    total = len(a) + len(b)
    require(total >= 2 and total % 2 == 0, rows)
    require(all(type(x) is int for x in a + b), rows)
    require(sorted(a + b) == list(range(1, total + 1)), rows)
    require(all(a[i] < a[i + 1] for i in range(len(a) - 1)), rows)
    require(all(b[i] < b[i + 1] for i in range(len(b) - 1)), rows)
    require(all(a[i] < b[i] for i in range(len(b))), rows)
    word = ["?"] * total
    for x in a:
        word[x - 1] = "N"
    for x in b:
        word[x - 1] = "E"
    return valid(total // 2, "".join(word))


def inv(word):
    nk(word)
    north = value = 0
    for step in word:
        if step == "N":
            north += 1
        else:
            value += north
    return value


def capsum(n, k):
    shape(n, k)
    numerator = n * (n - 1) + k * (2 * n - k + 1)
    require(numerator % 2 == 0, (n, k))
    return numerator // 2


def shift(n, k):
    p, q = shape(n, k)
    return p * q - capsum(n, k)


def extremes(n, k):
    p, q = shape(n, k)
    return valid(n, "NE" * q + "N" * (p - q)), valid(n, "N" * p + "E" * q)


def descents(word):
    nk(word)
    return tuple(i + 1 for i in range(len(word) - 1) if word[i:i + 2] == "NE")


def covers(word):
    result = []
    for i in range(len(word) - 1):
        if word[i:i + 2] == "EN":
            result.append(word[:i] + "NE" + word[i + 2:])
    if word.endswith("E"):
        result.append(word[:-1] + "N")
    return result


def evacuate(rows):
    from_tableau(rows)
    current = [list(rows[0]), list(rows[1])]
    result = [[None] * len(current[0]), [None] * len(current[1])]
    total = sum(map(len, current))
    for label in range(total, 0, -1):
        require(current[0] and current[0][0] == min(sum(current, [])), (rows, label))
        r = c = 0
        current[0][0] = None
        while True:
            choices = []
            if c + 1 < len(current[r]):
                choices.append((current[r][c + 1], r, c + 1))
            if r + 1 < 2 and c < len(current[r + 1]):
                choices.append((current[r + 1][c], r + 1, c))
            choices = [choice for choice in choices if choice[0] is not None]
            if not choices:
                break
            _, nr, nc = min(choices)
            current[r][c] = current[nr][nc]
            current[nr][nc] = None
            r, c = nr, nc
        require(c == len(current[r]) - 1 and current[r][c] is None, (rows, label, current))
        current[r].pop()
        result[r][c] = label
    answer = (tuple(result[0]), tuple(result[1]))
    from_tableau(answer)
    return answer


def evacuated(word):
    return from_tableau(evacuate(tableau(word)))


def closure(prefix):
    nk(prefix)
    answer = prefix + "".join("E" if c == "N" else "N" for c in reversed(prefix))
    height = 0
    for step in answer:
        height += 1 if step == "N" else -1
        require(height >= 0, (prefix, answer))
    require(height == 0 and answer.count("N") == answer.count("E") == len(prefix), answer)
    return answer


def opener(word):
    require(type(word) is str and len(word) >= 4 and len(word) % 4 == 0, word)
    prefix = word[:len(word) // 2]
    require(closure(prefix) == word, word)
    return prefix


def area_vector(word):
    x = y = 0
    result = []
    for step in word:
        if step == "N":
            result.append(y - x)
            y += 1
        else:
            x += 1
    return tuple(result)


def dinv(a):
    a = tuple(a)
    require(all(type(x) is int and x >= 0 for x in a), a)
    return sum(a[i] - a[j] in (0, 1) for i in range(len(a)) for j in range(i + 1, len(a)))


def terms(counter):
    return [[a, s, int(c)] for (a, s), c in sorted(counter.items())]


TARGET2 = collections.Counter({(0, 4): 1, (1, 1): 1, (1, 3): 1,
                               (2, 2): 1, (3, 1): 1, (4, 0): 1})


def regression(max_n):
    require(type(max_n) is int and 1 <= max_n <= 9, max_n)
    reports = []
    for n in range(1, max_n + 1):
        words = paths(n)
        cd, fd = hashlib.sha256(), hashlib.sha256()
        counts = {k: 0 for k in range(n + 1)}
        areas = {k: set() for k in range(n + 1)}
        extrema_counts = {k: collections.Counter() for k in range(n + 1)}
        all_covers = terminal = preserving = 0
        for word in words:
            _, k = nk(word)
            p, q = shape(n, k)
            rows = tableau(word)
            require(from_tableau(rows) == word, (n, word, rows))
            I, d, a = inv(word), shift(n, k), area(word)
            require(a == I - d, (n, word, k, I, d, a))
            S = capsum(n, k)
            require(k * k <= a <= S, (n, word, k, a, S))
            low, high = extremes(n, k)
            require(area(low) == k * k and area(high) == S, (n, k, low, high))
            require(inv(low) == q * (q + 1) // 2 and inv(high) == p * q, (n, k))
            require(descents(word) == descents(from_tableau(rows)), (n, word))
            counts[k] += 1
            areas[k].add(a)
            extrema_counts[k][a] += 1
            for new in covers(word):
                _, new_k = nk(new)
                require(area(new) == a + 1, (word, new))
                all_covers += 1
                if new[:-1] == word[:-1] and word.endswith("E") and new.endswith("N"):
                    require(new_k == k + 1 and inv(new) == I - (n + k), (word, new))
                    require(shift(n, k + 1) == d - (n + k) - 1, (n, k))
                    terminal += 1
                else:
                    require(new_k == k and new != word, (word, new))
                    preserving += 1
            folded = closure(word)
            require(opener(folded) == word and len(folded) == 4 * n, (n, word))
            vector = area_vector(folded)
            require(len(vector) == 2 * n and all(x >= 0 for x in vector), (n, word, vector))
            cd.update(json.dumps([word, k, I, d, a, list(rows[0]), list(rows[1]),
                                  sum(descents(word)), sum(2 * n - i for i in descents(word))],
                                 separators=(",", ":")).encode("ascii"))
            cd.update(b"\0")
            fd.update(folded.encode("ascii"))
            fd.update(b"\0")
        for k in range(n + 1):
            q = n - k
            expected = math.comb(2 * n, q) - (math.comb(2 * n, q - 1) if q else 0)
            require(counts[k] == expected, (n, k, counts[k], expected))
            require(areas[k] == set(range(k * k, capsum(n, k) + 1)), (n, k))
            require(extrema_counts[k][k * k] == extrema_counts[k][capsum(n, k)] == 1, (n, k))
        require(sum(counts.values()) == math.comb(2 * n, n), n)
        reports.append({
            "n": n, "paths_checked": len(words), "two_row_roundtrips_checked": len(words),
            "central_closures_checked": len(words),
            "counts_by_k": [counts[k] for k in range(n + 1)],
            "area_intervals_by_k": [[k * k, capsum(n, k)] for k in range(n + 1)],
            "fixed_shape_intervals_filled": True, "unique_area_extrema_in_every_shape": True,
            "covers_checked": all_covers, "shape_preserving_covers_checked": preserving,
            "terminal_shape_raising_covers_checked": terminal,
            "coordinate_rows_sha256": cd.hexdigest(), "central_closures_sha256": fd.hexdigest(),
            "finite_regression_not_general_proof": True,
        })
    if max_n == 9:
        require(sum(row["paths_checked"] for row in reports) == 66196, reports)
    return reports


def evacuation_regression(max_n):
    require(type(max_n) is int and 1 <= max_n <= 6, max_n)
    reports = []
    for n in range(1, max_n + 1):
        digest = hashlib.sha256()
        words = paths(n)
        for word in words:
            rows = tableau(word)
            image_rows = evacuate(rows)
            image = from_tableau(image_rows)
            require(evacuate(image_rows) == rows, (n, word))
            require(tuple(map(len, rows)) == tuple(map(len, image_rows)), (n, word))
            digest.update(json.dumps([word, image], separators=(",", ":")).encode("ascii"))
            digest.update(b"\0")
        reports.append({"n": n, "paths_checked": len(words),
                        "standard_two_row_output_checked": len(words),
                        "involution_checked": len(words),
                        "word_and_evacuation_sha256": digest.hexdigest(),
                        "finite_regression_not_general_proof": True})
    if max_n == 6:
        require(sum(row["paths_checked"] for row in reports) == 1274, reports)
    return reports


def orbit_regression(max_n):
    require(type(max_n) is int and 1 <= max_n <= 100, max_n)
    reports = []
    for n in range(1, max_n + 1):
        pair_list = [(i, j) for i in range(1, 2 * n + 1) for j in range(i + 1, 2 * n + 1)]
        pair_set, unseen = set(pair_list), set(pair_list)
        fixed = orbits = 0
        for pair in pair_list:
            i, j = pair
            image = (2 * n + 1 - j, 2 * n + 1 - i)
            require(image in pair_set, (n, pair, image))
            fixed += image == pair
            if pair in unseen:
                unseen.remove(pair)
                if image != pair:
                    unseen.remove(image)
                orbits += 1
        vector = area_vector(closure("NE" * n))
        require(vector == (0,) * (2 * n), n)
        require(dinv(vector) == len(pair_list) == n * (2 * n - 1), n)
        require(fixed == n and orbits == n * n and not unseen, (n, fixed, orbits))
        reports.append({"n": n, "unlabelled_pairs": len(pair_list),
                        "fixed_pairs_under_reversal": fixed, "reversal_orbits": orbits,
                        "zero_area_type_A_dinv": dinv(vector)})
    return reports


def counterexamples():
    records = []
    candidates = {name: collections.Counter() for name in
                  ("major", "comajor_cocharge", "evacuated_major", "evacuated_comajor")}
    for word in paths(2):
        rows = tableau(word)
        new = from_tableau(evacuate(rows))
        a, k = area(word), nk(word)[1]
        values = {"major": sum(descents(word)),
                  "comajor_cocharge": sum(4 - i for i in descents(word)),
                  "evacuated_major": sum(descents(new)),
                  "evacuated_comajor": sum(4 - i for i in descents(new))}
        for name, value in values.items():
            candidates[name][a, value] += 1
        records.append({"word": word, "k": k, "area": a, "inversion_NE": inv(word),
                        "inversion_shift": shift(2, k),
                        "tableau": [list(rows[0]), list(rows[1])], "evacuated_word": new,
                        **values})
    comparison = {}
    for name, candidate in candidates.items():
        require(candidate != TARGET2, name)
        comparison[name] = {"matches_order_two_reference": False,
                            "candidate_terms": terms(candidate),
                            "extra_terms": terms(candidate - TARGET2),
                            "missing_terms": terms(TARGET2 - candidate)}
    prefix = "NNEN"
    folded = closure(prefix)
    vector = area_vector(folded)
    reverse = tuple(reversed(vector))
    require(folded == "NNENENEE" and vector == (0, 1, 1, 1), (folded, vector))
    require(dinv(vector) == 3 and dinv(reverse) == 6, vector)
    return {"order_two_reference_terms": terms(TARGET2),
            "reference_used_only_for_falsification": True, "rows": records,
            "direct_statistic_candidates": comparison,
            "central_reversal_dinv_counterexample": {
                "prefix": prefix, "closure": folded, "area_vector": list(vector),
                "dinv": dinv(vector), "reversed_area_vector": list(reverse),
                "reversed_dinv": dinv(reverse), "reversal_preserves_dinv": False}}


def examples():
    records = []
    for n, k in ((3, 0), (3, 1), (4, 2), (6, 0)):
        low, high = extremes(n, k)
        records.append({"n": n, "k": k, "minimum_word": low,
                        "minimum_tableau": [list(row) for row in tableau(low)],
                        "minimum_area": area(low), "minimum_inversion": inv(low),
                        "maximum_word": high,
                        "maximum_tableau": [list(row) for row in tableau(high)],
                        "maximum_area": area(high), "maximum_inversion": inv(high),
                        "inversion_shift": shift(n, k)})
    require(area(extremes(3, 0)[0]) == 0 and area(extremes(3, 0)[1]) == 3, records)
    return {"extreme_shape_examples": records}


def expected_witness(max_n, evacuation_max_n, orbit_max_n):
    require(type(max_n) is int and 2 <= max_n <= 9
            and type(evacuation_max_n) is int and 2 <= evacuation_max_n <= 6
            and type(orbit_max_n) is int and 2 <= orbit_max_n <= 100,
            (max_n, evacuation_max_n, orbit_max_n))
    return {
        "metadata": {
            "witness_kind": "two_row_SYT_and_central_closure", "round": 30,
            "updated_on": "2026-11-29", "construction_reads_target_coefficients": False,
            "fixed_order_two_reference_used_only_for_candidate_falsification": True,
            "solver_used": False,
            "general_results": [
                "Ballot prefixes of order n and shape k biject to standard Young tableaux of shape (n+k,n-k).",
                "area(D)=I_NE(D)-d_{n,k}, where d_{n,k}=(n+k)(n-k)-S_{n,k}.",
                "Fixed-shape areas fill [k^2,S_{n,k}] and have unique explicit minimum and maximum words.",
                "Valley covers preserve k; a terminal cover raises k by one and lowers I_NE by n+k.",
                "Central closure bijects ballot prefixes to centrally symmetric Dyck paths of semilength 2n.",
                "At zero area, reversal of unlabelled Type-A dinv pairs has n fixed pairs and n^2 orbits.",
                "Naive area-vector reversal does not preserve Type-A dinv; NNENENEE gives 3 versus 6.",
            ],
            "ranges": {"two_row_max_n": max_n, "evacuation_max_n": evacuation_max_n,
                       "zero_area_orbit_max_n": orbit_max_n},
            "finite_regressions_are_not_general_proofs": True,
            "new_chains_added_to_official_family": 0, "chain_count_or_coverage_changed": False,
            "natural_area_partner_found": False, "complete_stable_zone": False,
            "complete_path_decomposition": False,
            "evidence_boundary": (
                "General statements follow from the tableau bijection, explicit inversion and area "
                "calculations, cover moves and pair involution. Exhaustive checks only test transcription. "
                "Major, comajor/cocharge and their evacuated versions fail at order two. Simple central "
                "reversal is not dinv-preserving. No target-fitted statistic, matroid claim, complete "
                "decomposition or new official chain is asserted."
            ),
        },
        "two_row_regression": regression(max_n),
        "evacuation_regression": evacuation_regression(evacuation_max_n),
        "zero_area_orbit_regression": orbit_regression(orbit_max_n),
        "candidate_counterexamples": counterexamples(),
        "representative_examples": examples(),
    }


def verify(path):
    path = Path(path)
    raw = json.loads(path.read_text(encoding="utf-8"))
    require(isinstance(raw, dict) and isinstance(raw.get("metadata"), dict), path)
    require(raw["metadata"].get("witness_kind") == "two_row_SYT_and_central_closure", path)
    ranges = raw["metadata"].get("ranges", {})
    expected = expected_witness(ranges.get("two_row_max_n"), ranges.get("evacuation_max_n"),
                                ranges.get("zero_area_orbit_max_n"))
    require(raw == expected, "Witness differs from independent standard-library recomputation")
    return {
        "paths_checked": sum(row["paths_checked"] for row in raw["two_row_regression"]),
        "two_row_roundtrips_checked": sum(row["two_row_roundtrips_checked"]
                                          for row in raw["two_row_regression"]),
        "central_closures_checked": sum(row["central_closures_checked"]
                                        for row in raw["two_row_regression"]),
        "covers_checked": sum(row["covers_checked"] for row in raw["two_row_regression"]),
        "evacuation_involutions_checked": sum(row["involution_checked"]
                                              for row in raw["evacuation_regression"]),
        "zero_area_orbit_records_checked": len(raw["zero_area_orbit_regression"]),
        "all_top_level_fields_recomputed": sorted(raw),
        "target_file_read": False, "project_module_imported": False,
        "natural_area_partner_claimed": False, "new_chains_added_to_official_family": 0,
    }


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("witness", type=Path)
    parser.add_argument("--sha256")
    args = parser.parse_args()
    if args.sha256:
        actual = hashlib.sha256(args.witness.read_bytes()).hexdigest()
        require(actual == args.sha256, (actual, args.sha256))
    print(json.dumps(verify(args.witness), ensure_ascii=False, indent=2))


if __name__ == "__main__":
    main()
