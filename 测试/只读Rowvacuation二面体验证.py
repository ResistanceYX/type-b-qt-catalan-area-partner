#!/usr/bin/env python3
"""标准库只读重建第97轮见证；不导入项目模块，不读取目标，不写文件。"""
import hashlib
import json
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
DEFAULT = ROOT / "见证/运输/rowvacuation-dihedral-obstruction.json"


def require(condition, message):
    if not condition:
        raise ValueError(message)


def digest_update(digest, value):
    digest.update(json.dumps(value, sort_keys=True, separators=(",", ":")).encode())
    digest.update(b"\n")


def paths(n):
    out = []
    def visit(x, y, prefix):
        if len(prefix) == 2 * n:
            out.append(prefix)
            return
        visit(x, y + 1, prefix + "N")
        if x < y:
            visit(x + 1, y, prefix + "E")
    visit(0, 0, "")
    return out


def root_poset(n):
    return frozenset((i, j) for i in range(2 * n) for j in range(2 * n)
                     if i < j and i + j <= 2 * n - 1)


def path_cells(word):
    n = len(word) // 2
    x = y = 0
    cells = set()
    for step in word:
        if step == "N":
            capacity = y if y < n else 2 * n - y
            cells.update((i, y) for i in range(x, capacity))
            y += 1
        else:
            x += 1
    return frozenset(cells)


def area(word):
    return len(path_cells(word))


def central_closure(word):
    return word + "".join("E" if step == "N" else "N" for step in reversed(word))


def lifted_antichain(word):
    x = y = 0
    cells = set()
    for step in central_closure(word):
        if step == "N":
            cells.update((i, y) for i in range(x, y))
            y += 1
        else:
            x += 1
    maximal = frozenset(
        (i, j) for i, j in cells
        if not any(a <= i and j <= b and (a, b) != (i, j) for a, b in cells)
    )
    return frozenset((i + 1, j) for i, j in maximal)


def reflection(n, antichain):
    return frozenset((2 * n - j, 2 * n - i) for i, j in antichain)


def folded_rank(n, antichain):
    require(reflection(n, antichain) == antichain, (n, antichain))
    fixed = sum(i + j == 2 * n for i, j in antichain)
    return (len(antichain) + fixed) // 2


def rvac_antichain(size, antichain):
    starts = {i for i, _ in antichain}
    ends = {j for _, j in antichain}
    new_starts = sorted(set(range(1, size)) - ends)
    new_ends = sorted(set(range(1, size)) - starts)
    require(len(new_starts) == len(new_ends) == size - 1 - len(antichain), size)
    return frozenset(zip(new_starts, new_ends))


def direct_ideal(size, antichain):
    return frozenset(
        (a, b) for a in range(1, size) for b in range(a, size)
        if any(a >= i and b <= j for i, j in antichain)
    )


def rvac_word(word, lookup):
    n = len(word) // 2
    image_antichain = rvac_antichain(2 * n, lifted_antichain(word))
    lifted = direct_ideal(2 * n, image_antichain)
    triangular = root_poset(n)
    ideal = frozenset((i - 1, j) for i, j in lifted if (i - 1, j) in triangular)
    require(ideal in lookup, (n, word, ideal))
    return lookup[ideal]


def relation_data(poset):
    below = {}
    for i, j in poset:
        below[i, j] = frozenset((a, b) for a, b in poset
                                if a >= i and b <= j and (a, b) != (i, j))
    return below


def rowmotion(ideal, poset, below):
    outside = poset - ideal
    generators = {p for p in outside if not (below[p] & outside)}
    return frozenset(q for p in generators for q in below[p] | {p})


def rowmotion_map(n):
    poset = root_poset(n)
    below = relation_data(poset)
    lookup = {path_cells(word): word for word in paths(n)}
    return {word: lookup[rowmotion(path_cells(word), poset, below)] for word in paths(n)}


def principal_word(n, r):
    return "N" * (r + 1) + "".join(
        "E" if index % 2 == 0 else "N" for index in range(2 * n - r - 1))


def band_ideal(n, r):
    return frozenset((i, j) for i, j in root_poset(n) if j - i <= r)


def band_area(n, r):
    return r * n - (r * r) // 4


def comparable(first, second):
    return ((first[0] <= second[0] and first[1] >= second[1])
            or (second[0] <= first[0] and second[1] >= first[1]))


def toggle_antichain(size, antichain):
    poset = frozenset((i, j) for i in range(1, size) for j in range(i, size))
    current = set(antichain)
    for cutoff in range(size - 2, -1, -1):
        for rank in range(size - 2, cutoff - 1, -1):
            for point in sorted(poset):
                if point[1] - point[0] != rank:
                    continue
                if point in current:
                    current.remove(point)
                elif not any(comparable(point, other) for other in current):
                    current.add(point)
    return frozenset(current)


def maximal_type_b(word):
    ideal = path_cells(word)
    return frozenset(point for point in ideal
                     if not any(other != point and comparable(other, point)
                                and other[0] <= point[0] and other[1] >= point[1]
                                for other in ideal))


def toggle_type_b(word, lookup):
    n = len(word) // 2
    poset = root_poset(n)
    current = set(maximal_type_b(word))
    for cutoff in range(2 * n - 2, -1, -1):
        for rank in range(2 * n - 2, cutoff - 1, -1):
            for point in sorted(poset):
                if point[1] - point[0] - 1 != rank:
                    continue
                if point in current:
                    current.remove(point)
                elif not any(comparable(point, other) for other in current):
                    current.add(point)
    image = frozenset(point for point in poset
                      if any(generator[0] <= point[0] and generator[1] >= point[1]
                             for generator in current))
    require(image in lookup, (n, word, image))
    return lookup[image]


def endpoint_audit(n, rowmotion_map_value, rvac):
    all_paths = paths(n)
    zero, full, high = principal_word(n, 0), principal_word(n, 2 * n - 1), principal_word(n, 2 * n - 2)
    powers = []
    current = {word: word for word in all_paths}
    for _ in range(2 * n):
        powers.append(current)
        current = {word: rowmotion_map_value[current[word]] for word in all_paths}
    require(current == {word: word for word in all_paths}, n)
    pure_survivors = []
    survivors = []
    candidate = []
    for a in range(2 * n):
        if powers[a][zero] == full and powers[a][full] == zero:
            pure_survivors.append(a)
        composite = {word: powers[a][rvac[word]] for word in all_paths}
        if composite[zero] == full and composite[full] == zero:
            survivors.append(a)
            candidate.append({"exponent": a, "image_of_H": composite[high],
                              "area_at_H": area(composite[high])})
    if n >= 2:
        require(not pure_survivors and survivors == [2 * n - 2], (n, survivors))
        require(candidate == [{"exponent": 2 * n - 2, "image_of_H": principal_word(n, 1),
                               "area_at_H": n}], (n, candidate))
    return {
        "pure_rotation_endpoint_survivors": pure_survivors,
        "rowvacuation_coset_endpoint_survivors": survivors,
        "unique_endpoint_swapping_exponent": 2 * n - 2 if n >= 2 else None,
        "candidate_at_high": candidate,
        "required_area_at_H_for_original_partner": 1 if n >= 2 else None,
        "all_dihedral_area_composites_fail_for_n_at_least_2": n >= 2,
    }


def verify_order(n):
    all_paths = paths(n)
    lookup = {path_cells(word): word for word in all_paths}
    require(len(lookup) == len(all_paths), n)
    rowmotion_value = rowmotion_map(n)
    inverse = {image: word for word, image in rowmotion_value.items()}
    rvac = {}
    row_digest = hashlib.sha256()
    toggle_checks = 0
    for word in all_paths:
        antichain = lifted_antichain(word)
        require(reflection(n, antichain) == antichain, (n, word))
        image_antichain = rvac_antichain(2 * n, antichain)
        require(reflection(n, image_antichain) == image_antichain, (n, word))
        image = rvac_word(word, lookup)
        rvac[word] = image
        rank = folded_rank(n, antichain)
        image_rank = folded_rank(n, image_antichain)
        require(rank + image_rank == n, (n, word))
        if n <= 4:
            require(toggle_antichain(2 * n, antichain) == image_antichain, (n, word))
            require(toggle_type_b(word, lookup) == image, (n, word))
            toggle_checks += 1
        digest_update(row_digest, {
            "word": word,
            "area": area(word),
            "antichain": sorted(antichain),
            "folded_rank": rank,
            "rowvacuation_antichain": sorted(image_antichain),
            "rowvacuation_word": image,
            "rowvacuation_area": area(image),
            "rowvacuation_folded_rank": image_rank,
        })
    for word in all_paths:
        require(rvac[rvac[word]] == word, (n, word, "involution"))
        require(rvac[rowmotion_value[word]] == inverse[rvac[word]], (n, word, "dihedral"))
    for r in range(2 * n):
        word = principal_word(n, r)
        require(path_cells(word) == band_ideal(n, r), (n, r))
        require(area(word) == band_area(n, r), (n, r))
        expected_r = 1 if r == 0 else (2 * n - r + 1) % (2 * n)
        require(rvac[word] == principal_word(n, expected_r), (n, r))
    powers = []
    current = {word: word for word in all_paths}
    for _ in range(2 * n):
        powers.append(current)
        current = {word: rowmotion_value[current[word]] for word in all_paths}
    signatures = set()
    for a in range(2 * n):
        signatures.add(tuple(powers[a][word] for word in all_paths))
        signatures.add(tuple(powers[a][rvac[word]] for word in all_paths))
    expected_group_size = 2 if n == 1 else 4 * n
    require(len(signatures) == expected_group_size, (n, len(signatures)))
    return {
        "n": n,
        "paths_checked": len(all_paths),
        "central_symmetry_checks": len(all_paths),
        "rowvacuation_involution_checks": len(all_paths),
        "dihedral_relation_checks": len(all_paths),
        "folded_narayana_symmetry_checks": len(all_paths),
        "independent_type_a_toggle_checks": toggle_checks,
        "independent_type_b_toggle_checks": toggle_checks,
        "band_action_checks": 2 * n,
        "distinct_group_elements": len(signatures),
        "group_area_composites_audited": len(signatures),
        "endpoint_audit": endpoint_audit(n, rowmotion_value, rvac),
        "rows_sha256": row_digest.hexdigest(),
    }


def second_order_records():
    n = 2
    all_paths = paths(n)
    lookup = {path_cells(word): word for word in all_paths}
    rowmotion_value = rowmotion_map(n)
    rvac = {word: rvac_word(word, lookup) for word in all_paths}
    records = []
    for word in all_paths:
        antichain = lifted_antichain(word)
        image_antichain = rvac_antichain(2 * n, antichain)
        image = rvac[word]
        candidate = rowmotion_value[rowmotion_value[image]]
        records.append({
            "word": word,
            "area": area(word),
            "lifted_antichain": [list(interval) for interval in sorted(antichain)],
            "folded_antichain_cardinality": folded_rank(n, antichain),
            "rowvacuation_antichain": [list(interval) for interval in sorted(image_antichain)],
            "rowvacuation_word": image,
            "rowvacuation_area": area(image),
            "endpoint_candidate_R2V_word": candidate,
            "endpoint_candidate_R2V_area": area(candidate),
        })
    return records


def build(max_n):
    rows = [verify_order(n) for n in range(1, max_n + 1)]
    return {
        "metadata": {
            "witness_kind": "rowvacuation-dihedral-obstruction-round97-v1",
            "round": 97,
            "date": "2026-12-02",
            "max_n": max_n,
            "general_theorem_reference": "文档/定理/Rowvacuation二面体面积复合障碍.md 第103节",
            "published_rowvacuation_reproduced_not_claimed_new": True,
            "published_folded_narayana_symmetry_reproduced_not_claimed_new": True,
            "new_result_is_only_dihedral_area_composite_obstruction": True,
            "construction_reads_target_coefficients": False,
            "target_file_read": False,
            "solver_used": False,
            "non_area_global_coordinate_constructed": False,
            "natural_area_partner_constructed": False,
            "new_chain_constructed": False,
            "original_problem_solved": False,
        },
        "order_regression": rows,
        "second_order_complete_records": second_order_records(),
        "summary": {
            "paths_checked": sum(row["paths_checked"] for row in rows),
            "rowvacuation_involution_checks": sum(row["rowvacuation_involution_checks"] for row in rows),
            "dihedral_relation_checks": sum(row["dihedral_relation_checks"] for row in rows),
            "folded_narayana_symmetry_checks": sum(row["folded_narayana_symmetry_checks"] for row in rows),
            "independent_type_a_toggle_checks": sum(row["independent_type_a_toggle_checks"] for row in rows),
            "independent_type_b_toggle_checks": sum(row["independent_type_b_toggle_checks"] for row in rows),
            "band_action_checks": sum(row["band_action_checks"] for row in rows),
            "group_area_composites_audited": sum(row["group_area_composites_audited"] for row in rows),
            "unique_endpoint_survivor_still_fails_at_H_for_every_n_at_least_2": True,
            "non_area_global_coordinate_constructed": False,
            "natural_area_partner_constructed": False,
            "original_problem_solved": False,
        },
    }


def main():
    if not __debug__:
        raise ValueError("optimized Python disables checks")
    path = Path(sys.argv[1]) if len(sys.argv) > 1 else DEFAULT
    raw = path.read_bytes()
    saved = json.loads(raw)
    require(saved.get("metadata", {}).get("witness_kind")
            == "rowvacuation-dihedral-obstruction-round97-v1", "wrong witness kind")
    expected = build(saved["metadata"]["max_n"])
    require(saved == expected, "saved witness differs from independent reconstruction")
    print(json.dumps({
        "status": "ok",
        "round": 97,
        "orders_checked": saved["metadata"]["max_n"],
        "paths_checked": saved["summary"]["paths_checked"],
        "rowvacuation_involution_checks": saved["summary"]["rowvacuation_involution_checks"],
        "dihedral_relation_checks": saved["summary"]["dihedral_relation_checks"],
        "folded_narayana_symmetry_checks": saved["summary"]["folded_narayana_symmetry_checks"],
        "independent_type_a_toggle_checks": saved["summary"]["independent_type_a_toggle_checks"],
        "independent_type_b_toggle_checks": saved["summary"]["independent_type_b_toggle_checks"],
        "band_action_checks": saved["summary"]["band_action_checks"],
        "group_area_composites_audited": saved["summary"]["group_area_composites_audited"],
        "target_file_read": False,
        "natural_area_partner_claimed": False,
        "bytes": len(raw),
        "sha256": hashlib.sha256(raw).hexdigest(),
    }, ensure_ascii=False, sort_keys=True))


if __name__ == "__main__":
    main()
