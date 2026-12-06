#!/usr/bin/env python3
"""第173轮独立只读端：不导入 typeb，不读文件，不写文件。

独立重签排列、轨道块型、NC 条件和 Stump 面积；另从 ballot 字重算面积
边际。所有 assert 禁用，统一用 require，故 python -O 下仍完整检查。
"""
from __future__ import annotations

import itertools
import json
import math
from collections import Counter, defaultdict


class VerificationError(ValueError):
    pass


def require(condition: bool, message: object) -> None:
    if not condition:
        raise VerificationError(message)


def validate(w: tuple[int, ...]) -> int:
    require(type(w) is tuple and len(w) >= 1, w)
    require(all(type(x) is int and x != 0 for x in w), w)
    require(sorted(map(abs, w)) == list(range(1, len(w) + 1)), w)
    return len(w)


def apply_signed(w: tuple[int, ...], point: int) -> int:
    n = validate(w)
    require(type(point) is int and 1 <= abs(point) <= n, (w, point))
    return w[point - 1] if point > 0 else -w[-point - 1]


def compose(left: tuple[int, ...], right: tuple[int, ...]) -> tuple[int, ...]:
    require(validate(left) == validate(right), (left, right))
    return tuple(apply_signed(left, apply_signed(right, i))
                 for i in range(1, len(left) + 1))


def inverse(w: tuple[int, ...]) -> tuple[int, ...]:
    n = validate(w)
    result = []
    for i in range(1, n + 1):
        j = next(j for j in range(1, n + 1) if abs(apply_signed(w, j)) == i)
        result.append(j if apply_signed(w, j) == i else -j)
    return tuple(result)


def coxeter(n: int) -> tuple[int, ...]:
    require(type(n) is int and n >= 1, n)
    return tuple(range(2, n + 1)) + (-1,)


def signed_permutations(n: int):
    require(type(n) is int and n >= 1, n)
    for values in itertools.permutations(range(1, n + 1)):
        for signs in itertools.product((1, -1), repeat=n):
            yield tuple(value * sign for value, sign in zip(values, signs))


def reflection_length(w: tuple[int, ...]) -> int:
    n = validate(w)
    visited = set()
    paired_cycles = 0
    for start in range(1, n + 1):
        if start in visited:
            continue
        point = start
        while point not in visited:
            visited.add(point)
            visited.add(-point)
            point = apply_signed(w, point)
        require(point in (start, -start), (w, start, point))
        paired_cycles += int(point == start)
    return n - paired_cycles


def kreweras(w: tuple[int, ...]) -> tuple[int, ...]:
    return compose(coxeter(validate(w)), inverse(w))


def is_nc(w: tuple[int, ...]) -> bool:
    n = validate(w)
    return reflection_length(w) + reflection_length(kreweras(w)) == n


def rev(w: tuple[int, ...]) -> tuple[int, ...]:
    validate(w)
    negatives = iter([x for x in w if x < 0][::-1])
    return tuple(next(negatives) if x < 0 else x for x in w)


def area(w: tuple[int, ...]) -> int:
    image = rev(w)
    inversions = sum(image[i] > image[j]
                     for i in range(len(image)) for j in range(i + 1, len(image)))
    return inversions - sum(x for x in image if x < 0)


def orbit(w: tuple[int, ...], start: int) -> tuple[int, ...]:
    validate(w)
    result = []
    point = start
    while point not in result:
        result.append(point)
        point = apply_signed(w, point)
    require(point == start, (w, start, point))
    return tuple(result)


def block_type(w: tuple[int, ...]) -> tuple[int, tuple[int, ...]]:
    n = validate(w)
    require(is_nc(w), w)
    unseen = set(range(1, n + 1)) | set(range(-n, 0))
    supports = []
    while unseen:
        start = min(unseen, key=lambda x: (abs(x), x))
        current = orbit(w, start)
        supports.append(frozenset(current))
        unseen.difference_update(current)
    zero = 0
    pairs = []
    accounted = set()
    for support in supports:
        if support in accounted:
            continue
        negative = frozenset(-x for x in support)
        accounted.add(support)
        accounted.add(negative)
        if support == negative:
            require(zero == 0, (w, "more than one zero block"))
            zero = len(support)
        else:
            pairs.append(len(support))
    require(zero + 2 * sum(pairs) == 2 * n, (w, zero, pairs))
    return zero, tuple(sorted(pairs))


def family(n: int, j: int) -> tuple[int, ...]:
    require(type(n) is int and n >= 1 and type(j) is int and 1 <= j <= n, (n, j))
    return tuple(-i if i == j else i for i in range(1, n + 1))


def expected_dual(n: int, j: int) -> tuple[int, ...]:
    values = list(range(2, n + 1)) + [-1]
    values[j - 1] *= -1
    return tuple(values)


def expected_orbit(n: int, j: int) -> tuple[int, ...]:
    return tuple(range(1, j + 1)) + tuple(range(-(j + 1), -n - 1, -1))


def published_type_count(n: int, pairs: tuple[int, ...]) -> int:
    require(sum(pairs) <= n, (n, pairs))
    multiplicities = Counter(pairs)
    symmetry = math.prod(math.factorial(v) for v in multiplicities.values())
    return math.factorial(n) // (symmetry * math.factorial(n - len(pairs)))


def ballot_words(n: int) -> list[str]:
    require(type(n) is int and n >= 1, n)
    output = []

    def visit(x: int, y: int, prefix: str) -> None:
        if len(prefix) == 2 * n:
            output.append(prefix)
            return
        visit(x, y + 1, prefix + "N")
        if x < y:
            visit(x + 1, y, prefix + "E")

    visit(0, 0, "")
    return output


def word_area(word: str) -> int:
    n = len(word) // 2
    x = y = total = 0
    for step in word:
        if step == "N":
            capacity = y if y < n else 2 * n - y
            total += capacity - x
            y += 1
        else:
            x += 1
    return total


def run() -> dict:
    formula_members = 0
    for n in range(1, 51):
        for j in range(1, n + 1):
            w = family(n, j)
            require(inverse(w) == w, (n, j, "not an involution"))
            dual = kreweras(w)
            require(dual == expected_dual(n, j), (n, j, dual))
            current = orbit(dual, 1)
            require(current == expected_orbit(n, j), (n, j, current))
            require(len(current) == n, (n, j, current))
            require(apply_signed(dual, current[-1]) == 1, (n, j, current))
            require(reflection_length(w) == 1, (n, j))
            require(reflection_length(dual) == n - 1, (n, j))
            require(is_nc(w), (n, j, w))
            require(area(w) == 2 * j - 1, (n, j, area(w)))
            require(block_type(w) == (2, (1,) * (n - 1)), (n, j, block_type(w)))
            require(published_type_count(n, (1,) * (n - 1)) == n, (n, j))
            formula_members += 1

    exhaustive = []
    total_scanned = total_nc = total_types = total_collisions = 0
    for n in range(1, 7):
        scanned = list(signed_permutations(n))
        nc = [w for w in scanned if is_nc(w)]
        require(len(nc) == math.comb(2 * n, n), (n, len(nc)))
        by_type = defaultdict(list)
        nc_area_histogram = Counter()
        for w in nc:
            by_type[block_type(w)].append(w)
            nc_area_histogram[area(w)] += 1
        path_area_histogram = Counter(word_area(word) for word in ballot_words(n))
        require(nc_area_histogram == path_area_histogram, (n, nc_area_histogram, path_area_histogram))
        for key, fiber in by_type.items():
            require(len(fiber) == published_type_count(n, key[1]), (n, key, len(fiber)))
        key = (2, (1,) * (n - 1))
        distinguished = by_type[key]
        require(set(distinguished) == {family(n, j) for j in range(1, n + 1)}, n)
        require(sorted(area(w) for w in distinguished) == list(range(1, 2 * n, 2)), n)
        collisions = sum(len({area(w) for w in fiber}) > 1 for fiber in by_type.values())
        exhaustive.append({
            "order": n,
            "signed_permutations": len(scanned),
            "nc_elements": len(nc),
            "block_types": len(by_type),
            "collision_block_types": collisions,
            "distinguished_areas": sorted(area(w) for w in distinguished),
            "nc_area_marginal_matches_independent_paths": True,
        })
        total_scanned += len(scanned)
        total_nc += len(nc)
        total_types += len(by_type)
        total_collisions += collisions

    require(formula_members == 1275, formula_members)
    require(total_scanned == 50362 and total_nc == 1274, (total_scanned, total_nc))
    require(total_types == 74 and total_collisions == 62, (total_types, total_collisions))
    return {
        "status": "ok",
        "round": 173,
        "independent_of_typeb": True,
        "files_read_or_written": False,
        "formula_order_range": [1, 50],
        "formula_members_checked": formula_members,
        "exhaustive": exhaustive,
        "signed_permutations_scanned": total_scanned,
        "nc_elements_checked": total_nc,
        "block_type_fibers_checked": total_types,
        "collision_block_types_found": total_collisions,
        "area_nonrecoverability_proved_for": "every n>=2 by the written orbit proof",
        "area_partner_exclusion_claimed": False,
        "saved_target_used": False,
    }


def main() -> None:
    print(json.dumps(run(), ensure_ascii=False, sort_keys=True, indent=2))


if __name__ == "__main__":
    main()
