#!/usr/bin/env python3
"""Standard-library-only, read-only verification of the round 94 witness."""

import hashlib
import itertools
import json
import math
from pathlib import Path


ROOT = Path(__file__).resolve().parents[1]
WITNESS = ROOT / "见证/运输/astb-balanced-area.json"


def paths(n):
    answer = []
    for letters in itertools.product("NE", repeat=2 * n):
        word = "".join(letters)
        height = 0
        legal = True
        for step in word:
            height += 1 if step == "N" else -1
            legal &= height >= 0
        if legal:
            answer.append(word)
    return answer


def cells(word):
    n = len(word) // 2
    x = y = 0
    result = set()
    for step in word:
        if step == "N":
            result.update((i, y) for i in range(x, min(y, 2 * n - y)))
            y += 1
        else:
            x += 1
    return frozenset(result)


def closure(word):
    return word + "".join("E" if step == "N" else "N" for step in reversed(word))


def type_a_cells(word):
    x = y = 0
    result = set()
    for step in word:
        if step == "N":
            result.update((i, y) for i in range(x, y))
            y += 1
        else:
            assert y > x
            x += 1
    assert x == y
    return frozenset(result)


def lifted_ideal(word):
    return type_a_cells(closure(word))


def antichain(word):
    ideal = lifted_ideal(word)
    return frozenset(
        (i + 1, j) for i, j in ideal
        if not any(a <= i and j <= b and (a, b) != (i, j) for a, b in ideal)
    )


def permutation(word):
    n = len(word)
    exc = {i: j + 1 for i, j in antichain(word)}
    positions = [i for i in range(1, n + 1) if i not in exc]
    values = [i for i in range(1, n + 1) if i not in set(exc.values())]
    data = dict(zip(positions, values)) | exc
    pi = tuple(data[i] for i in range(1, n + 1))
    assert not any(pi[i] > pi[j] > pi[k]
                   for i in range(n) for j in range(i + 1, n) for k in range(j + 1, n))
    reflected = tuple(n + 1 - pi[n - i] for i in range(1, n + 1))
    inverse = tuple(pi.index(i) + 1 for i in range(1, n + 1))
    assert inverse == reflected
    return pi


def rsk(pi):
    P, Q = [], []
    for label, incoming in enumerate(pi, 1):
        row = 0
        while True:
            if row == len(P):
                P.append([])
                Q.append([])
            position = next((j for j, value in enumerate(P[row]) if value > incoming), None)
            if position is None:
                P[row].append(incoming)
                Q[row].append(label)
                break
            P[row][position], incoming = incoming, P[row][position]
            row += 1
    return P, Q


def dyck_word(pi):
    P, Q = rsk(pi)
    n = len(pi)
    return ("".join("N" if i in P[0] else "E" for i in range(1, n + 1))
            + "".join("E" if i in Q[0] else "N" for i in range(n, 0, -1)))


def matching(word):
    stack, edges = [], []
    for i, step in enumerate(word, 1):
        if step == "N":
            stack.append(i)
        else:
            edges.append((stack.pop(), i))
    assert not stack
    return frozenset(edges)


def rotate_matching(value, size, amount=1):
    return frozenset(
        tuple(sorted(((a - 1 + amount) % size + 1, (b - 1 + amount) % size + 1)))
        for a, b in value
    )


def circular(value, size):
    partner = {x: y for a, b in value for x, y in ((a, b), (b, a))}
    result = "".join("1" if 0 < (partner[i] - i) % size < size // 2 else "0"
                     for i in range(1, size + 1))
    assert result[:size // 2] == result[size // 2:]
    assert result[:size // 2].count("1") == size // 4
    return result


def prefix_maxima(pi):
    answer, current = [], 0
    for value in pi:
        current = max(current, value)
        answer.append(current)
    return answer


def area_a(pi):
    return sum(max(0, maximum - k) for k, maximum in enumerate(prefix_maxima(pi), 1))


def area_b(pi):
    n = len(pi) // 2
    return sum(max(0, min(2 * n - 2 * a + 1, maximum - a))
               for a, maximum in enumerate(prefix_maxima(pi[:n]), 1))


def record(word):
    n = len(word) // 2
    A = antichain(word)
    pi = permutation(word)
    P, Q = rsk(pi)
    dyck = dyck_word(pi)
    M = matching(dyck)
    C = circular(M, 4 * n)
    balanced = C[:2 * n]
    area = len(cells(word))
    axis = word.count("N") - n
    assert area_b(pi) == area
    assert area_a(pi) == len(lifted_ideal(word)) == 2 * area - axis
    assert sum(maximum + a >= 2 * n + 1
               for a, maximum in enumerate(prefix_maxima(pi[:n]), 1)) == axis
    return {
        "word": word,
        "area": area,
        "axis_count": axis,
        "lifted_antichain": [list(x) for x in sorted(A)],
        "permutation": list(pi),
        "rsk_P": P,
        "rsk_Q": Q,
        "dyck_word": dyck,
        "matching": [list(x) for x in sorted(M)],
        "circular_opener_word": C,
        "balanced_word": balanced,
    }


def poset(n):
    return frozenset((i, j) for i in range(2 * n) for j in range(2 * n)
                     if i < j and i + j <= 2 * n - 1)


def rowmotion(value, P):
    below = {p: frozenset(q for q in P if q[0] >= p[0] and q[1] <= p[1] and q != p)
             for p in P}
    outside = P - value
    generators = {p for p in outside if not (below[p] & outside)}
    return frozenset(q for p in generators for q in below[p] | {p})


def order_record(n):
    words = paths(n)
    P = poset(n)
    lookup = {cells(word): word for word in words}
    images, matchings = {}, {}
    digest = hashlib.sha256()
    for word in words:
        row = record(word)
        images[word] = row["balanced_word"]
        matchings[word] = frozenset(tuple(edge) for edge in row["matching"])
        digest.update(json.dumps(row, sort_keys=True, separators=(",", ":")).encode())
        digest.update(b"\n")
    expected = {"".join(bits) for bits in itertools.product("01", repeat=2 * n)
                if bits.count("1") == n}
    assert set(images.values()) == expected
    for word in words:
        image = lookup[rowmotion(cells(word), P)]
        assert images[image] == images[word][-1] + images[word][:-1]
        assert matchings[image] == rotate_matching(matchings[word], 4 * n)
    zero = "NE" * n
    current = zero
    normalized = "0" * n + "1" * n
    for _ in range(2 * n):
        assert images[current] == normalized
        current = lookup[rowmotion(cells(current), P)]
        normalized = normalized[-1] + normalized[:-1]
    assert current == zero
    full = "N" * (2 * n)
    assert images[full] == "0" * (n - 1) + "1" * n + "0"
    return {
        "n": n,
        "paths_checked": len(words),
        "special_permutations_checked": len(words),
        "rsk_dyck_matchings_checked": len(words),
        "centrally_symmetric_matchings_checked": len(words),
        "distinct_balanced_words": len(set(images.values())),
        "balanced_word_set_exact": True,
        "rotation_equivariance_checks": len(words),
        "rowmotion_rotation_checks": len(words),
        "area_prefix_maximum_checks": len(words),
        "lifted_area_identity_checks": len(words),
        "axis_count_checks": len(words),
        "principal_orbit_normalized": True,
        "zero_balanced_word": "0" * n + "1" * n,
        "full_balanced_word": images[full],
        "rows_sha256": digest.hexdigest(),
    }


def check_type_a(max_n):
    checked = 0
    for n in range(1, max_n + 1):
        catalan = 0
        for pi in itertools.permutations(range(1, n + 1)):
            if any(pi[i] > pi[j] > pi[k]
                   for i in range(n) for j in range(i + 1, n) for k in range(j + 1, n)):
                continue
            catalan += 1
            A = frozenset((i + 1, value - 1) for i, value in enumerate(pi) if value > i + 1)
            ideal = frozenset((a, b) for a in range(1, n) for b in range(a, n)
                              if any(a >= i and b <= j for i, j in A))
            assert area_a(pi) == len(ideal)
        assert catalan == math.comb(2 * n, n) // (n + 1)
        checked += catalan
    return checked


def main():
    raw = WITNESS.read_bytes()
    saved = json.loads(raw)
    metadata = saved["metadata"]
    assert metadata["witness_kind"] == "astb-balanced-area-round94-v1"
    assert metadata["round"] == 94
    assert metadata["published_astb_reproduced_not_claimed_new"] is True
    assert metadata["construction_reads_target_coefficients"] is False
    assert metadata["target_file_read"] is False
    assert metadata["area_formula_is_only_coordinate_transport"] is True
    assert metadata["natural_area_partner_constructed"] is False
    assert metadata["original_problem_solved"] is False
    rows = [order_record(n) for n in range(1, metadata["max_n"] + 1)]
    assert rows == saved["order_regression"]
    representatives = {
        "order_two_complete_records": [record(word) for word in paths(2)],
        "order_three_zero_and_full": [record("NENENE"), record("NNNNNN")],
    }
    assert representatives == saved["representative_examples"]
    type_a_checked = check_type_a(metadata["type_a_area_formula_max_n"])
    assert type_a_checked == saved["summary"]["type_a_permutations_checked"] == 625
    assert saved["summary"]["paths_checked"] == sum(row["paths_checked"] for row in rows) == 4706
    assert saved["summary"]["balanced_rotation_checks"] == 4706
    assert saved["summary"]["area_transport_checks"] == 4706
    print(json.dumps({
        "status": "ok",
        "round": 94,
        "orders_checked": len(rows),
        "paths_checked": 4706,
        "balanced_rotation_checks": 4706,
        "area_transport_checks": 4706,
        "type_a_permutations_checked": type_a_checked,
        "representative_records_checked": 8,
        "bytes": len(raw),
        "sha256": hashlib.sha256(raw).hexdigest(),
    }, ensure_ascii=False, indent=2))


if __name__ == "__main__":
    main()
