#!/usr/bin/env python3
"""Read-only independent stdlib verifier for Branch 01 Round 007.

No project module is imported and no repository file is read during normal
execution.  All paths, signatures, model groups, extrema and the complete
order-fourteen residual inverse are rebuilt from the definitions.
"""
from __future__ import annotations
import argparse
import collections
import functools
import hashlib
import itertools
import json
import math
from pathlib import Path
import sys
from types import SimpleNamespace


class VerificationError(Exception):
    pass


def require(condition, message):
    if not condition:
        raise VerificationError(message)


def canonical_bytes(value):
    return (json.dumps(value, ensure_ascii=False, sort_keys=True,
                       separators=(",", ":")) + "\n").encode()


def validate_order(n, minimum=1):
    require(type(n) is int and n >= minimum, (n, minimum))


def ballot_words(n):
    validate_order(n)
    def visit(x, y, prefix):
        if len(prefix) == 2 * n:
            yield prefix
            return
        yield from visit(x, y + 1, prefix + "N")
        if x < y:
            yield from visit(x + 1, y, prefix + "E")
    yield from visit(0, 0, "")


def descent_signature(word):
    require(type(word) is str and len(word) % 2 == 0 and set(word) <= {"N", "E"}, word)
    return tuple(index + 1 for index in range(len(word) - 1)
                 if word[index:index + 2] == "NE")


def even_rows_from_signature(n, signature):
    validate_order(n)
    signature = tuple(signature)
    require(list(signature) == sorted(set(signature)) and
            all(type(position) is int and 1 <= position <= 2 * n - 1
                for position in signature), (n, signature))
    rows = tuple(position // 2 - 1 for position in signature if position % 2 == 0)
    require(all(0 <= row <= n - 2 for row in rows), (n, signature, rows))
    return rows


def zero_rows_from_signature(n, signature):
    signature = tuple(signature)
    even_rows_from_signature(n, signature)
    return {row for row in range(n) if 2 * row + 1 not in signature}


def signature_from_zero_even(n, zero, even_rows):
    validate_order(n)
    rows = tuple(even_rows)
    require(list(rows) == sorted(set(rows)) and
            all(type(row) is int and 0 <= row <= n - 2 for row in rows), rows)
    require(all(type(row) is int and 0 <= row < n for row in zero), zero)
    even = {2 * row + 2 for row in rows}
    odd = set(range(1, 2 * n, 2)) - {2 * row + 1 for row in zero}
    return tuple(sorted(even | odd))


def fitted_partition_from_beta(n, beta):
    validate_order(n)
    beta = tuple(beta)
    require(len(beta) == n and all(type(value) is int and value >= 0 for value in beta),
            (n, beta))
    partition = [2 * n - 1 - 2 * row - beta[row] for row in range(n)]
    while partition and partition[-1] == 0:
        partition.pop()
    if any(value <= 0 for value in partition):
        return None
    if any(partition[row] <= partition[row + 1]
           for row in range(len(partition) - 1)):
        return None
    return tuple(partition)


def word_from_losses(n, beta):
    beta = tuple(beta)
    partition = fitted_partition_from_beta(n, beta)
    require(partition is not None, (n, beta))
    word = []
    x = y = previous_x = 0
    while len(word) < 2 * n:
        capacity = min(y, 2 * n - y)
        new_x = next((row for row in range(min(capacity, n))
                      if row + beta[row] >= y), capacity)
        if new_x < previous_x:
            while len(word) < 2 * n:
                require(x < y, (n, beta, "invalid terminal E run"))
                word.append("E")
                x += 1
            break
        while previous_x < new_x:
            require(x < y, (n, beta, "invalid E step"))
            word.append("E")
            x += 1
            previous_x += 1
        if len(word) == 2 * n:
            break
        word.append("N")
        y += 1
    result = "".join(word)
    require(len(result) == 2 * n, (n, beta, result))
    return result


def losses_from_word(word):
    n = len(word) // 2
    validate_order(n)
    require(set(word) <= {"N", "E"}, word)
    difference = [0] * (n + 1)
    x = y = 0
    for step in word:
        if step == "N":
            capacity = min(y, 2 * n - y)
            require(0 <= x <= capacity <= n, (word, x, y, capacity))
            difference[x] += 1
            difference[capacity] -= 1
            y += 1
        else:
            x += 1
    beta = []
    value = 0
    for row in range(n):
        value += difference[row]
        beta.append(value)
    require(all(loss >= 0 for loss in beta), (word, beta))
    return tuple(beta)


def ordinary_closure(n, even_rows):
    rows = tuple(even_rows)
    even_rows_from_signature(n, [2 * row + 2 for row in rows])
    return set(rows) | {row + 1 for row in rows if row + 1 < n}


def h_token(n, heavy):
    require(type(heavy) is int and 0 <= heavy <= n - 2, (n, heavy))
    return {heavy} | ({heavy + 2} if heavy + 2 < n else set())


def contact_parameters(n, heavy_starts, even_rows):
    validate_order(n, 4)
    heavy = tuple(heavy_starts)
    rows = even_rows_from_signature(n, [2 * row + 2 for row in even_rows])
    require(len(heavy) == 2 and list(heavy) == sorted(set(heavy)) and
            all(type(row) is int and 0 <= row <= n - 2 for row in heavy) and
            heavy[1] - heavy[0] >= 2, (n, heavy))
    forbidden = {row for heavy_row in heavy for row in (heavy_row, heavy_row + 1)}
    require(not set(rows) & forbidden, (n, heavy, rows))
    return heavy, rows


def contact_losses(n, heavy_starts, even_rows):
    heavy, rows = contact_parameters(n, heavy_starts, even_rows)
    losses = {row: 1 for row in rows}
    for heavy_row in heavy:
        losses.update({heavy_row: 2, heavy_row + 1: 1})
    beta = tuple(losses.get(row, 0) for row in range(n))
    require(fitted_partition_from_beta(n, beta) is not None, (n, heavy, rows, beta))
    return losses


def contact_record(n, heavy_starts, even_rows):
    heavy, rows = contact_parameters(n, heavy_starts, even_rows)
    closure = ordinary_closure(n, rows)
    tokens = [h_token(n, heavy_row) for heavy_row in heavy]
    zero = closure | tokens[0] | tokens[1]
    signature = signature_from_zero_even(n, zero, rows)
    return {"order": n, "heavy_starts": list(heavy), "even_rows": list(rows),
            "ordinary_closure": sorted(closure),
            "core_tokens": [sorted(token) for token in tokens],
            "zero_rows": sorted(zero), "area": len(rows) + 6,
            "even_descent_count": len(rows), "gap": 6, "signature": list(signature)}


def contact_member(n, heavy_starts, even_rows, check_legacy_root=False, check_skeleton=True):
    heavy, rows = contact_parameters(n, heavy_starts, even_rows)
    expected = contact_record(n, heavy, rows)
    losses = contact_losses(n, heavy, rows)
    beta = tuple(losses.get(row, 0) for row in range(n))
    word = word_from_losses(n, beta)
    signature = descent_signature(word)
    require(signature == tuple(expected["signature"]) and losses_from_word(word) == beta,
            (n, heavy, rows, word, signature, expected))
    return {"order": n, "heavy_starts": list(heavy), "even_rows": list(rows),
            "word": word, "area": expected["area"], "zero_rows": expected["zero_rows"],
            "signature": list(signature), "loss_vector": list(beta)}


def contact_readings(n):
    validate_order(n, 4)
    for heavy in itertools.combinations(range(n - 1), 2):
        if heavy[1] - heavy[0] < 2:
            continue
        forbidden = {row for heavy_row in heavy for row in (heavy_row, heavy_row + 1)}
        allowed = [row for row in range(n - 1) if row not in forbidden]
        for size in range(len(allowed) + 1):
            for rows in itertools.combinations(allowed, size):
                yield heavy, rows


def contact_candidate_starts(n, even_rows, zero):
    rows = tuple(even_rows)
    closure = ordinary_closure(n, rows)
    require(closure <= zero, (n, rows, closure - zero))
    row_set = set(rows)
    return tuple(heavy for heavy in range(n - 1)
                 if not {heavy, heavy + 1} & row_set and h_token(n, heavy) <= zero)


def contact_fiber_from_key(n, area, signature, check_legacy_root=False, include_words=True):
    validate_order(n, 4)
    rows = even_rows_from_signature(n, signature)
    rank = len(rows)
    require(area == rank + 6, (n, area, signature))
    zero = zero_rows_from_signature(n, signature)
    closure = ordinary_closure(n, rows)
    candidates = contact_candidate_starts(n, rows, zero)
    internal = tuple(row for row in candidates if h_token(n, row) <= closure)
    external_rows = sorted(zero - closure)
    require(external_rows and len(external_rows) <= 4 or not external_rows,
            (n, external_rows))
    members = []
    for first, second in itertools.combinations(candidates, 2):
        if second - first < 2:
            continue
        try:
            contact_parameters(n, (first, second), rows)
        except VerificationError:
            continue
        expected = contact_record(n, (first, second), rows)
        if set(expected["zero_rows"]) != zero:
            continue
        member = (contact_member(n, (first, second), rows, False, False)
                  if include_words else expected)
        members.append(member)
    return {"order": n, "area": area, "signature": list(signature),
            "even_rows": list(rows), "rank": rank, "ordinary_closure": sorted(closure),
            "zero_rows": sorted(zero), "external_zero_rows": external_rows,
            "external_size": len(external_rows),
            "class_kind": "internal" if not external_rows else f"external_d{len(external_rows)}",
            "candidate_starts": list(candidates), "internal_candidates": list(internal),
            "internal_charge_rows": [row - 1 for row in internal],
            "complete_contact_subfamily_fiber_size": len(members),
            "proved_size_bound": len(members), "eventual_sharp_bound": None,
            "heavy_start_pairs": [member["heavy_starts"] for member in members],
            "members": members}


def periodic_contact_parameters(rank):
    require(type(rank) is int and rank >= 3, rank)
    n = 3 * rank
    rows = tuple(3 * index for index in range(rank))
    candidates = tuple(3 * index + 1 for index in range(rank))
    return n, rows, candidates


def histogram_rows(counter):
    return [[key, counter[key]] for key in sorted(counter)]


@functools.lru_cache(None)
def residual_vectors(n, gap):
    validate_order(n)
    require(type(gap) is int and gap >= 0, gap)
    if n == 1:
        return ((gap,),)
    return tuple((first,) + rest for first in range(gap + 1)
                 for rest in residual_vectors(n - 1, gap - first))


def fixed_gap_fiber_from_key(n, gap, area, signature, check_legacy_root=False, include_words=True):
    rows = even_rows_from_signature(n, signature)
    members = []
    for gamma in residual_vectors(n, gap):
        beta = tuple(int(row in rows) + gamma[row] for row in range(n))
        if sum(beta) != area or fitted_partition_from_beta(n, beta) is None:
            continue
        word = word_from_losses(n, beta)
        if descent_signature(word) == tuple(signature):
            members.append({"word": word})
    return {"members": members}


def gap5_losses(n, heavy, even_rows):
    rows = tuple(even_rows)
    split_c = 3 if heavy + 1 in rows else 2
    ordinary = set(rows)
    if split_c == 3:
        ordinary.remove(heavy + 1)
    losses = {row: 1 for row in ordinary}
    losses.update({heavy: split_c, heavy + 1: 2, heavy + 2: 1})
    return losses


def unused_fast_skeleton(word):
    raise VerificationError(("skeleton check was not requested", word))


residual = SimpleNamespace(
    validate_order=validate_order, ballot_words=ballot_words,
    descent_signature=descent_signature, even_rows_from_signature=even_rows_from_signature,
    zero_rows_from_signature=zero_rows_from_signature,
    signature_from_zero_even=signature_from_zero_even,
    fitted_partition_from_beta=fitted_partition_from_beta,
    word_from_losses=word_from_losses, losses_from_word=losses_from_word,
    ordinary_closure=ordinary_closure, h_token=h_token,
    contact_parameters=contact_parameters, contact_losses=contact_losses,
    contact_record=contact_record, contact_member=contact_member,
    contact_readings=contact_readings, contact_candidate_starts=contact_candidate_starts,
    contact_fiber_from_key=contact_fiber_from_key,
    periodic_contact_parameters=periodic_contact_parameters,
    histogram_rows=histogram_rows, residual_vectors=residual_vectors,
    fixed_gap_fiber_from_key=fixed_gap_fiber_from_key,
    fast_skeleton=unused_fast_skeleton,
    previous=SimpleNamespace(),
)
gap5 = SimpleNamespace(gap5_losses=gap5_losses)
previous = SimpleNamespace(PUBLIC_BASE_COMMIT="eee958eed7ef3f7eaac50a209b41e2283861bed5",
                           VerificationError=VerificationError, require=require,
                           canonical_bytes=canonical_bytes)

ROOT = Path(__file__).resolve().parents[1]
DEFAULT_WITNESS = ROOT / "见证" / "运输" / "branch01-gap-six-global-multiplicity.json"
BRANCH = "01"
ROUND = 7
DATE = "2026-12-11"
PUBLIC_BASE_COMMIT = previous.PUBLIC_BASE_COMMIT
PREVIOUS_ROUND_COMMIT = "92a48d5b101529efd716a084daa253e56b1442fb"
MODEL_ORDERS = tuple(range(3, 17))
ACTUAL_CROSSCHECK_ORDERS = tuple(range(1, 11))
FORMULA_REPLAY_RANKS = (3, 4, 5, 6, 7, 8, 10, 25, 100, 1000)
NONCONTACT_LABELS = frozenset({
    "N(2,2,1)+tau", "N(3,2,1)+tau", "T(2,2,1,1)", "T(3,2,1,1)",
    "T(2,3,1)", "T(3,3,1)",
})


def global_maximum(rank: int) -> int:
    require(type(rank) is int and rank >= 0, rank)
    return max(rank + 2, 2 * rank - 1, math.comb(rank, 2))


def old_conjectured_maximum(rank: int) -> int:
    require(type(rank) is int and rank >= 0, rank)
    return max(rank + 2, math.comb(rank, 2))


def noncontact_maximum(rank: int) -> int:
    require(type(rank) is int and rank >= 0, rank)
    return 1 if rank == 0 else 2 if rank == 1 else rank


def external_bound(rank: int, external_size: int) -> int:
    require(type(rank) is int and rank >= 0 and
            type(external_size) is int and 1 <= external_size <= 4,
            (rank, external_size))
    if external_size == 1:
        return max(rank + 2, 2 * rank - 1)
    if external_size == 2:
        return rank + 2
    if external_size == 3:
        return 2 if rank == 0 else 3
    return 1


def noncontact_parameters(n: int, heavy: int, even_rows):
    """The legal gap-five parameters also parameterize non-contact gap six."""
    residual.validate_order(n, 3)
    rows = residual.even_rows_from_signature(
        n, [2 * row + 2 for row in even_rows])
    require(type(heavy) is int and 0 <= heavy <= n - 3 and
            not {heavy, heavy + 2} & set(rows),
            (n, heavy, rows, "illegal gap-five heavy start"))
    return heavy, rows


def noncontact_losses(n: int, heavy: int, even_rows) -> tuple[str, int, dict[int, int]]:
    heavy, rows = noncontact_parameters(n, heavy, even_rows)
    losses5 = gap5.gap5_losses(n, heavy, rows)
    split_c = 3 if heavy + 1 in rows else 2
    losses = dict(losses5)
    if heavy < n - 3:
        kind = "A"
        require(n - 1 not in losses, (n, heavy, rows, losses))
        losses[n - 1] = 1
    else:
        kind = "B"
        require(losses[heavy + 1] == 2, (n, heavy, rows, losses))
        losses[heavy + 1] = 3
    beta = tuple(losses.get(row, 0) for row in range(n))
    require(sum(beta) == len(rows) + 6 and
            residual.fitted_partition_from_beta(n, beta) is not None,
            (n, heavy, rows, beta))
    return kind, split_c, losses


def noncontact_record(n: int, heavy: int, even_rows) -> dict:
    heavy, rows = noncontact_parameters(n, heavy, even_rows)
    kind, split_c, losses = noncontact_losses(n, heavy, rows)
    closure = residual.ordinary_closure(n, rows)
    token = {heavy, heavy + 3} & set(range(n))
    zero5 = closure | token
    zero = zero5 | {n - 1}
    signature = residual.signature_from_zero_even(n, zero, rows)
    return {
        "order": n, "heavy_start": heavy, "kind": kind, "split_c": split_c,
        "even_rows": list(rows), "ordinary_closure": sorted(closure),
        "gap_five_zero_rows": sorted(zero5), "zero_rows": sorted(zero),
        "area": len(rows) + 6, "even_descent_count": len(rows), "gap": 6,
        "signature": list(signature),
        "loss_vector": [losses.get(row, 0) for row in range(n)],
    }


def noncontact_member(n: int, heavy: int, even_rows,
                      check_gap5: bool = False,
                      check_legacy_root: bool = False,
                      check_skeleton: bool = True) -> dict:
    expected = noncontact_record(n, heavy, even_rows)
    rows = tuple(expected["even_rows"])
    beta = tuple(expected["loss_vector"])
    partition = residual.fitted_partition_from_beta(n, beta)
    word = residual.word_from_losses(n, beta)
    signature = residual.descent_signature(word)
    skeleton = residual.fast_skeleton(word) if check_skeleton else None
    require(signature == tuple(expected["signature"]) and
            residual.losses_from_word(word) == beta and
            (not check_skeleton or
             (skeleton["label"] in NONCONTACT_LABELS and skeleton["actual_gap"] == 6)),
            (n, heavy, rows, word, signature, skeleton, expected))
    if check_gap5:
        member5 = gap5.gap5_member(n, heavy, rows, check_legacy_root)
        beta5 = tuple(member5["loss_vector"])
        differences = {row: beta[row] - beta5[row] for row in range(n)
                       if beta[row] != beta5[row]}
        expected_difference = ({n - 1: 1} if expected["kind"] == "A"
                               else {heavy + 1: 1})
        require(differences == expected_difference and
                member5["even_rows"] == expected["even_rows"] and
                set(member5["zero_rows"]) == set(expected["gap_five_zero_rows"]) and
                set(expected["zero_rows"]) == set(member5["zero_rows"]) | {n - 1} and
                member5["area"] + 1 == expected["area"],
                (n, heavy, rows, differences, member5, expected))
    if check_legacy_root:
        require(residual.previous.root_filter_partition(n, word) == partition and
                residual.previous.path_from_partition(n, partition) == word,
                (n, heavy, rows, word, partition))
    result = dict(expected)
    result.update({
        "word": word, "skeleton": skeleton["label"] if check_skeleton else None,
        "strict_partition": list(partition),
        "gap_five_preimage_checked": check_gap5,
        "legacy_root_checked": check_legacy_root,
    })
    return result


def noncontact_readings(n: int):
    residual.validate_order(n, 3)
    for heavy in range(n - 2):
        allowed = [row for row in range(n - 1) if row not in (heavy, heavy + 2)]
        for size in range(len(allowed) + 1):
            for rows in itertools.combinations(allowed, size):
                yield heavy, rows


def noncontact_total_count(n: int) -> int:
    residual.validate_order(n, 3)
    return (n - 1) * 2 ** (n - 3)


def noncontact_fiber_from_key(n: int, area: int, signature,
                              include_words: bool = True,
                              check_gap5: bool = False,
                              check_skeleton: bool = True) -> dict:
    residual.validate_order(n, 3)
    signature = tuple(signature)
    rows = residual.even_rows_from_signature(n, signature)
    rank = len(rows)
    require(area == rank + 6, (n, area, signature))
    zero = residual.zero_rows_from_signature(n, signature)
    closure = residual.ordinary_closure(n, rows)
    members = []
    if n - 1 in zero and closure <= zero:
        for heavy in range(n - 2):
            if {heavy, heavy + 2} & set(rows):
                continue
            expected = noncontact_record(n, heavy, rows)
            if set(expected["zero_rows"]) != zero:
                continue
            if include_words:
                member = noncontact_member(n, heavy, rows, check_gap5, False, check_skeleton)
                require(tuple(member["signature"]) == signature and member["area"] == area,
                        (n, area, signature, member))
            else:
                member = expected
            members.append(member)
    size = len(members)
    require(size <= noncontact_maximum(rank), (n, area, signature, size, rank))
    preimage_groups = collections.defaultdict(list)
    for member in members:
        zero5 = tuple(member["gap_five_zero_rows"])
        preimage_groups[zero5].append(member["heavy_start"])
    require(len(preimage_groups) <= 2, (n, area, signature, preimage_groups))
    preimages = []
    for zero5, heavy_starts in sorted(preimage_groups.items()):
        signature5 = residual.signature_from_zero_even(n, set(zero5), rows)
        preimages.append({"area": rank + 5, "signature": list(signature5),
                          "zero_rows": list(zero5), "heavy_starts": heavy_starts,
                          "size": len(heavy_starts)})
    require(sum(row["size"] for row in preimages) == size,
            (n, area, signature, preimages, size))
    external = sorted(zero - closure)
    return {
        "order": n, "area": area, "signature": list(signature),
        "even_rows": list(rows), "rank": rank, "ordinary_closure": sorted(closure),
        "zero_rows": sorted(zero), "external_zero_rows": external,
        "external_size": len(external), "complete_noncontact_fiber_size": size,
        "sharp_noncontact_bound": noncontact_maximum(rank),
        "heavy_starts": [member["heavy_start"] for member in members],
        "gap_five_preimages": preimages, "at_most_two_gap_five_preimages": True,
        "members": members,
    }


def _empty_contact_fiber(n: int, area: int, signature, rows, zero) -> dict:
    return {"order": n, "area": area, "signature": list(signature),
            "even_rows": list(rows), "rank": len(rows),
            "ordinary_closure": sorted(residual.ordinary_closure(n, rows)),
            "zero_rows": sorted(zero), "external_zero_rows": [],
            "external_size": 0, "class_kind": "unrealized",
            "candidate_starts": [], "internal_candidates": [],
            "internal_charge_rows": [], "complete_contact_subfamily_fiber_size": 0,
            "proved_size_bound": 0, "eventual_sharp_bound": None,
            "heavy_start_pairs": [], "members": []}


def global_fiber_from_key(n: int, area: int, signature,
                          include_words: bool = True,
                          check_residual: bool = False) -> dict:
    """Complete unrestricted gap-six inverse: contact edges or non-contact vertices."""
    residual.validate_order(n, 3)
    signature = tuple(signature)
    rows = residual.even_rows_from_signature(n, signature)
    rank = len(rows)
    require(area == rank + 6, (n, area, signature))
    zero = residual.zero_rows_from_signature(n, signature)
    closure = residual.ordinary_closure(n, rows)
    external = sorted(zero - closure)
    if n >= 4 and closure <= zero and len(external) <= 4:
        contact = residual.contact_fiber_from_key(
            n, area, signature, False, include_words)
    else:
        contact = _empty_contact_fiber(n, area, signature, rows, zero)
    noncontact = noncontact_fiber_from_key(
        n, area, signature, include_words, False)
    contact_size = contact["complete_contact_subfamily_fiber_size"]
    noncontact_size = noncontact["complete_noncontact_fiber_size"]
    size = contact_size + noncontact_size
    if include_words:
        contact_words = {member["word"] for member in contact["members"]}
        noncontact_words = {member["word"] for member in noncontact["members"]}
        require(not contact_words & noncontact_words and
                len(contact_words) == contact_size and
                len(noncontact_words) == noncontact_size,
                (n, area, signature, "family overlap or duplicate word"))
    require(size <= global_maximum(rank),
            (n, area, signature, rank, size, global_maximum(rank)))
    if external:
        require(size <= external_bound(rank, len(external)),
                (n, area, signature, rank, external, size))
    if check_residual:
        exact = residual.fixed_gap_fiber_from_key(
            n, 6, area, signature, False, True)
        require(len(exact["members"]) == size and
                {member["word"] for member in exact["members"]} ==
                {member["word"] for member in contact["members"]} |
                {member["word"] for member in noncontact["members"]},
                (n, area, signature, "residual and two-family inverses differ"))
    return {
        "order": n, "area": area, "signature": list(signature),
        "even_rows": list(rows), "rank": rank, "ordinary_closure": sorted(closure),
        "zero_rows": sorted(zero), "external_zero_rows": external,
        "external_size": len(external),
        "class_kind": "internal" if not external else f"external_d{len(external)}",
        "complete_unrestricted_fiber_size": size,
        "contact_size": contact_size, "noncontact_size": noncontact_size,
        "sharp_global_bound": global_maximum(rank),
        "proved_external_bound": external_bound(rank, len(external)) if external else None,
        "contact": contact, "noncontact": noncontact,
    }


def _model_groups(n: int, include_words: bool = False):
    residual.validate_order(n, 3)
    groups = {}
    reading_count = 0
    if n >= 4:
        for heavy, rows in residual.contact_readings(n):
            if include_words:
                member = residual.contact_member(n, heavy, rows, False, False)
                record = member
            else:
                record = residual.contact_record(n, heavy, rows)
            key = (record["area"], tuple(record["signature"]))
            cell = groups.setdefault(key, [0, 0, []])
            cell[0] += 1
            if include_words:
                cell[2].append(record["word"])
            reading_count += 1
    for heavy, rows in noncontact_readings(n):
        if include_words:
            record = noncontact_member(n, heavy, rows, False, False, False)
        else:
            record = noncontact_record(n, heavy, rows)
        key = (record["area"], tuple(record["signature"]))
        cell = groups.setdefault(key, [0, 0, []])
        cell[1] += 1
        if include_words:
            cell[2].append(record["word"])
        reading_count += 1
    require(sum(cell[0] + cell[1] for cell in groups.values()) == reading_count,
            (n, "reading count mismatch"))
    if include_words:
        all_words = [word for cell in groups.values() for word in cell[2]]
        require(len(all_words) == len(set(all_words)) == reading_count,
                (n, "model word duplication"))
    return groups, reading_count


def model_census(n: int) -> dict:
    groups, reading_count = _model_groups(n, False)
    rank_maximum = collections.defaultdict(int)
    external_maximum = collections.defaultdict(int)
    multiplicity = collections.Counter()
    old_violations = []
    cross_family_keys = 0
    for (area, signature), (contact_size, noncontact_size, _) in groups.items():
        rows = residual.even_rows_from_signature(n, signature)
        rank = len(rows)
        zero = residual.zero_rows_from_signature(n, signature)
        external_size = len(zero - residual.ordinary_closure(n, rows))
        size = contact_size + noncontact_size
        rank_maximum[rank] = max(rank_maximum[rank], size)
        external_maximum[(external_size, rank)] = max(
            external_maximum[(external_size, rank)], size)
        multiplicity[size] += 1
        cross_family_keys += int(contact_size > 0 and noncontact_size > 0)
        require(size <= global_maximum(rank),
                (n, rank, size, global_maximum(rank)))
        if external_size:
            require(size <= external_bound(rank, external_size),
                    (n, rank, external_size, size))
        if size > old_conjectured_maximum(rank):
            old_violations.append({
                "rank": rank, "fiber_size": size,
                "old_conjectured_bound": old_conjectured_maximum(rank),
                "contact_size": contact_size, "noncontact_size": noncontact_size,
                "even_rows": list(rows), "signature": list(signature),
                "external_zero_rows": sorted(zero - residual.ordinary_closure(n, rows)),
            })
    return {
        "order": n, "model_word_count": reading_count,
        "contact_reading_count": sum(cell[0] for cell in groups.values()),
        "noncontact_reading_count": sum(cell[1] for cell in groups.values()),
        "distinct_key_count": len(groups),
        "rank_maximum_multiplicity": [[rank, rank_maximum[rank]]
                                      for rank in sorted(rank_maximum)],
        "external_rank_maximum_multiplicity": [
            [external_size, rank, external_maximum[(external_size, rank)]]
            for external_size, rank in sorted(external_maximum)],
        "fiber_multiplicity_histogram": residual.histogram_rows(multiplicity),
        "cross_family_key_count": cross_family_keys,
        "global_bound_violations": 0, "external_bound_violations": 0,
        "old_conjecture_violations": old_violations,
    }


def actual_model_crosscheck(n: int) -> dict:
    """Compare actual ballot words and both model families as sets, key by key."""
    residual.validate_order(n)
    if n >= 3:
        model, model_reading_count = _model_groups(n, True)
    else:
        model, model_reading_count = {}, 0
    actual = {}
    path_count = 0
    for word in residual.ballot_words(n):
        path_count += 1
        beta = residual.losses_from_word(word)
        signature = residual.descent_signature(word)
        rows = residual.even_rows_from_signature(n, signature)
        area = sum(beta)
        if area - len(rows) != 6:
            continue
        key = (area, signature)
        actual.setdefault(key, []).append(word)
    require(path_count == math.comb(2 * n, n), (n, path_count))
    missing_words = unexpected_words = 0
    for key in set(model) | set(actual):
        model_words = set(model.get(key, [0, 0, []])[2])
        actual_words = set(actual.get(key, []))
        missing_words += len(actual_words - model_words)
        unexpected_words += len(model_words - actual_words)
    require(set(model) == set(actual) and missing_words == unexpected_words == 0,
            (n, "actual/model key or word mismatch", missing_words, unexpected_words))
    rank_maximum = collections.defaultdict(int)
    for (area, signature), words in actual.items():
        rank = len(residual.even_rows_from_signature(n, signature))
        rank_maximum[rank] = max(rank_maximum[rank], len(words))
    actual_words = sorted(word for words in actual.values() for word in words)
    return {
        "order": n, "actual_path_count": path_count,
        "actual_gap_six_path_count": len(actual_words),
        "actual_gap_six_key_count": len(actual),
        "model_gap_six_path_count": model_reading_count,
        "model_gap_six_key_count": len(model),
        "rank_maximum_multiplicity": [[rank, rank_maximum[rank]]
                                      for rank in sorted(rank_maximum)],
        "missing_actual_words": missing_words, "unexpected_model_words": unexpected_words,
        "missing_or_unexpected_keys": 0,
        "actual_gap_six_sorted_words_sha256": hashlib.sha256(
            json.dumps(actual_words, separators=(",", ":")).encode()).hexdigest(),
        "complete_word_sets_matched_key_by_key": True,
    }


def external_family_parameters(rank: int):
    """Two external hubs and rank-1 internal candidates give exactly 2r-1 words."""
    require(type(rank) is int and rank >= 3, rank)
    n = 3 * rank + 2
    rows = (0,) + tuple(5 + 3 * index for index in range(rank - 1))
    zero = residual.ordinary_closure(n, rows) | {3}
    signature = residual.signature_from_zero_even(n, zero, rows)
    return n, rows, signature


def external_family(rank: int, include_words: bool = True,
                    check_residual: bool = False) -> dict:
    n, rows, signature = external_family_parameters(rank)
    fiber = global_fiber_from_key(n, rank + 6, signature, include_words, check_residual)
    internal = tuple(6 + 3 * index for index in range(rank - 1))
    expected_pairs = [(1, 3)] + [(1, heavy) for heavy in internal] + [
        (3, heavy) for heavy in internal]
    require(fiber["complete_unrestricted_fiber_size"] == 2 * rank - 1 and
            fiber["contact_size"] == 2 * rank - 1 and
            fiber["noncontact_size"] == 0 and
            fiber["external_zero_rows"] == [3] and
            fiber["contact"]["candidate_starts"] == [1, 3, *internal] and
            fiber["contact"]["internal_candidates"] == list(internal) and
            fiber["contact"]["heavy_start_pairs"] == [list(pair) for pair in expected_pairs],
            (rank, fiber))
    return fiber


def periodic_family(rank: int, include_words: bool = True) -> dict:
    require(type(rank) is int and rank >= 3, rank)
    n, rows, _ = residual.periodic_contact_parameters(rank)
    zero = residual.ordinary_closure(n, rows)
    signature = residual.signature_from_zero_even(n, zero, rows)
    fiber = global_fiber_from_key(n, rank + 6, signature, include_words, False)
    require(fiber["complete_unrestricted_fiber_size"] == math.comb(rank, 2) and
            fiber["contact_size"] == math.comb(rank, 2) and
            fiber["noncontact_size"] == 0 and fiber["external_size"] == 0,
            (rank, fiber))
    return fiber


def noncontact_sharp_parameters(rank: int):
    require(type(rank) is int and rank >= 0, rank)
    if rank == 0:
        n, rows, heavy = 3, (), 0
    elif rank == 1:
        n, rows, heavy = 7, (0,), 1
    else:
        n = 4 * rank + 2
        rows = tuple(1 + 4 * index for index in range(rank))
        heavy = 2
    record = noncontact_record(n, heavy, rows)
    return n, rows, tuple(record["signature"])


def noncontact_sharp_family(rank: int, include_words: bool = True) -> dict:
    n, rows, signature = noncontact_sharp_parameters(rank)
    fiber = noncontact_fiber_from_key(n, rank + 6, signature, include_words, False, False)
    expected = noncontact_maximum(rank)
    require(fiber["complete_noncontact_fiber_size"] == expected, (rank, fiber))
    if rank >= 2:
        expected_starts = [2 + 4 * index for index in range(rank)]
        require(fiber["heavy_starts"] == expected_starts and
                fiber["external_zero_rows"] == [n - 1], (rank, fiber))
    elif rank == 1:
        require(fiber["heavy_starts"] == [1, 4], fiber)
    else:
        require(fiber["heavy_starts"] == [0], fiber)
    return fiber


def summarize_global_fiber(fiber: dict, include_words: bool = True) -> dict:
    result = {
        "order": fiber["order"], "area": fiber["area"],
        "rank": fiber["rank"], "even_rows": fiber["even_rows"],
        "zero_rows": fiber["zero_rows"], "signature": fiber["signature"],
        "external_zero_rows": fiber["external_zero_rows"],
        "external_size": fiber["external_size"],
        "complete_unrestricted_fiber_size": fiber["complete_unrestricted_fiber_size"],
        "contact_size": fiber["contact_size"], "noncontact_size": fiber["noncontact_size"],
        "sharp_global_bound": fiber["sharp_global_bound"],
        "contact_heavy_start_pairs": fiber["contact"]["heavy_start_pairs"],
        "noncontact_heavy_starts": fiber["noncontact"]["heavy_starts"],
    }
    if include_words:
        words = ([member["word"] for member in fiber["contact"]["members"]] +
                 [member["word"] for member in fiber["noncontact"]["members"]])
        result["words"] = words
        result["sorted_words_sha256"] = hashlib.sha256(
            json.dumps(sorted(words), separators=(",", ":")).encode()).hexdigest()
    return result


def summarize_noncontact_fiber(fiber: dict, include_words: bool = True) -> dict:
    result = {
        "order": fiber["order"], "area": fiber["area"], "rank": fiber["rank"],
        "even_rows": fiber["even_rows"], "zero_rows": fiber["zero_rows"],
        "signature": fiber["signature"],
        "external_zero_rows": fiber["external_zero_rows"],
        "complete_noncontact_fiber_size": fiber["complete_noncontact_fiber_size"],
        "sharp_noncontact_bound": fiber["sharp_noncontact_bound"],
        "heavy_starts": fiber["heavy_starts"],
        "gap_five_preimages": fiber["gap_five_preimages"],
    }
    if include_words:
        words = [member["word"] for member in fiber["members"]]
        result["words"] = words
        result["sorted_words_sha256"] = hashlib.sha256(
            json.dumps(sorted(words), separators=(",", ":")).encode()).hexdigest()
    return result


def low_rank_extrema(include_words: bool = True) -> list[dict]:
    specifications = [
        (0, 6, (), (0, 2), [(0, 2), (0, 4)]),
        (1, 7, (0,), (1, 3), [(1, 3), (1, 5), (3, 5)]),
        (2, 10, (0, 7), (1, 3), [(1, 3), (1, 5), (3, 5), (3, 8)]),
    ]
    rows_out = []
    for rank, n, rows, heavy, expected_pairs in specifications:
        record = residual.contact_record(n, heavy, rows)
        fiber = global_fiber_from_key(n, rank + 6, record["signature"], include_words, False)
        require(fiber["complete_unrestricted_fiber_size"] == global_maximum(rank) and
                fiber["contact"]["heavy_start_pairs"] == [list(pair) for pair in expected_pairs] and
                fiber["noncontact_size"] == 0, (rank, fiber))
        summary = summarize_global_fiber(fiber, include_words)
        summary["low_rank_sharp_construction"] = True
        rows_out.append(summary)
    return rows_out


def _representative_summary(member: dict) -> dict:
    word = member["word"]
    signature = member["signature"]
    require(sum(member["loss_vector"]) == member["area"] and
            residual.descent_signature(word) == tuple(signature) and
            residual.losses_from_word(word) == tuple(member["loss_vector"]),
            (member["order"], "representative inverse mismatch"))
    return {
        "order": member["order"], "area": member["area"],
        "even_rows": member["even_rows"], "zero_rows": member["zero_rows"],
        "word_sha256": hashlib.sha256(word.encode()).hexdigest(),
        "signature_sha256": hashlib.sha256(
            json.dumps(signature, separators=(",", ":")).encode()).hexdigest(),
        "loss_word_area_signature_checked": True,
    }


def formula_replay(rank: int) -> dict:
    require(type(rank) is int and rank >= 3, rank)
    n_external, rows_external, _ = external_family_parameters(rank)
    external_member = residual.contact_member(n_external, (1, 3), rows_external, False, False)
    n_periodic, rows_periodic, _ = residual.periodic_contact_parameters(rank)
    periodic_member = residual.contact_member(n_periodic, (1, 4), rows_periodic, False, False)
    n_noncontact, rows_noncontact, _ = noncontact_sharp_parameters(rank)
    noncontact_member_record = noncontact_member(
        n_noncontact, 2, rows_noncontact, False, False, False)
    external_term = 2 * rank - 1
    periodic_term = math.comb(rank, 2)
    maximum = global_maximum(rank)
    require(maximum == max(external_term, periodic_term, rank + 2), rank)
    return {
        "rank": rank, "global_maximum": maximum,
        "rank_plus_two_term": rank + 2,
        "double_hub_external_term": external_term,
        "periodic_contact_term": periodic_term,
        "noncontact_sharp_term": noncontact_maximum(rank),
        "dominant_family": "periodic_contact" if periodic_term >= external_term else "double_hub_external",
        "old_conjecture_value": old_conjectured_maximum(rank),
        "old_conjecture_is_wrong_at_this_rank": maximum != old_conjectured_maximum(rank),
        "external_representative": _representative_summary(external_member),
        "periodic_representative": _representative_summary(periodic_member),
        "noncontact_representative": _representative_summary(noncontact_member_record),
        "complete_extremal_fibers_enumerated": False,
        "arbitrary_rank_loss_constructions_checked": True,
    }


def selected_examples() -> dict:
    counterexample = summarize_global_fiber(external_family(4, True, True), True)
    counterexample.update({
        "old_conjectured_maximum": 6, "actual_maximum": 7,
        "prior_model_orders_with_no_old_conjecture_violation": list(range(3, 14)),
        "first_old_conjecture_violation_order": 14,
        "minimal_counterexample_to_old_conjecture": True,
        "all_seven_members_are_contact": True,
    })
    return {
        "low_rank_extrema": low_rank_extrema(True),
        "minimal_counterexample": counterexample,
        "periodic_rank_five_unrestricted_extremum": summarize_global_fiber(
            periodic_family(5, True), True),
        "noncontact_rank_four_sharp_fiber": summarize_noncontact_fiber(
            noncontact_sharp_family(4, True), True),
    }


def arbitrary_order_theorems() -> list[dict]:
    return [
        {"id": "B01-T038", "name": "gap-five to non-contact gap-six bijection",
         "statement": "For every n>=3, the gap-five (h,R) readings map bijectively to all six non-contact gap-six skeletons: A adds terminal loss one when h<n-3, and B increases the terminal second heavy loss from two to three when h=n-3. The map preserves R, adds one to area, and satisfies Z_6=Z_5 union {n-1}. Its complete key inverse has at most the two gap-five preimage signatures with zero rows Z and Z minus {n-1}."},
        {"id": "B01-T039", "name": "sharp non-contact multiplicity law",
         "statement": "Across all orders, a complete non-contact gap-six key fiber has maximum size 1 at rank zero, 2 at rank one, and r at every rank r>=2. The rank-r construction uses n=4r+2, R={1,5,...,4r-3}, and h={2,6,...,4r-2}; it has exactly r members."},
        {"id": "B01-T040", "name": "unified internal charging and external token bounds",
         "statement": "For any gap-six key, write B=B(R), D=Z minus B, and d=|D|. Internal contact candidates and internal non-contact candidates have distinct left charges in R. For d=1 the whole fiber has at most max(r+2,2r-1) members; for d=2 at most r+2; for d=3 at most 2 when r=0 and at most 3 otherwise; for d=4 at most one. Two d=1 hubs force a vacant left charge and exclude every non-contact preimage; d=2 external edges force corresponding rank deficits, and a non-contact preimage reduces external-external contact edges to at most one (zero when there are two preimages)."},
        {"id": "B01-T041", "name": "sharp unrestricted all-gap-six cross-order maximum",
         "statement": "For every r>=0, M_6(r)=max(r+2,2r-1,binomial(r,2)). The values begin 2,3,4,5,7,10,15,21. The 2r-1 term is attained by n=3r+2, R={0} union {5+3j:0<=j<r-1}, D={3}, two external hubs {1,3}, and r-1 internal candidates. The binomial term is attained by the period-three contact family. Thus the old max(r+2,binomial(r,2)) conjecture fails first at order fourteen, rank four, with seven contact members; periodic contact fibers dominate precisely from rank five onward."},
    ]


def build_analysis() -> dict:
    model = [model_census(n) for n in MODEL_ORDERS]
    actual = [actual_model_crosscheck(n) for n in ACTUAL_CROSSCHECK_ORDERS]
    replays = [formula_replay(rank) for rank in FORMULA_REPLAY_RANKS]
    selected = selected_examples()
    old_violations = [(row["order"], violation) for row in model
                      for violation in row["old_conjecture_violations"]]
    require(old_violations and all(order >= 14 for order, _ in old_violations) and
            any(order == 14 and violation["rank"] == 4 and violation["fiber_size"] == 7
                for order, violation in old_violations), old_violations)
    require(all(row["missing_actual_words"] == row["unexpected_model_words"] == 0 and
                row["missing_or_unexpected_keys"] == 0 for row in actual),
            "actual/model crosscheck failure")
    require([global_maximum(rank) for rank in range(8)] == [2, 3, 4, 5, 7, 10, 15, 21],
            "initial maximum values")
    return {
        "metadata": {
            "branch": BRANCH, "round": ROUND, "date": DATE,
            "title": "sharp unrestricted all-gap-six cross-order multiplicity",
            "public_base_commit": PUBLIC_BASE_COMMIT,
            "previous_round_commit": PREVIOUS_ROUND_COMMIT,
            "target_file_read": False, "saved_target_compared": False,
            "solver_used": False, "old_formal_witnesses_modified": False,
            "root_readme_modified": False, "main_registry_modified": False,
            "full_repository_tests_run": False, "cloud_operations_performed": False,
            "next_round_started": False,
            "gap_five_to_noncontact_gap_six_bijection_classified": True,
            "noncontact_gap_six_full_fibers_classified": True,
            "noncontact_gap_six_sharp_maximum_classified": True,
            "unified_external_token_bounds_classified": True,
            "all_gap_six_cross_order_maximum_classified": True,
            "periodic_contact_dominates_from_rank_five": True,
            "old_max_conjecture_disproved": True,
            "arbitrary_gap_closed_form_multiplicities_classified": False,
            "natural_area_partner_constructed": False,
            "original_problem_solved": False,
        },
        "arbitrary_order_theorems": arbitrary_order_theorems(),
        "finite_model_census": model,
        "finite_actual_word_crosschecks": actual,
        "formula_replays": replays,
        "selected_examples": selected,
        "evidence_summary": {
            "model_orders": list(MODEL_ORDERS),
            "model_word_count": sum(row["model_word_count"] for row in model),
            "model_distinct_key_count": sum(row["distinct_key_count"] for row in model),
            "model_global_bound_violations": sum(row["global_bound_violations"] for row in model),
            "model_external_bound_violations": sum(row["external_bound_violations"] for row in model),
            "actual_crosscheck_orders": list(ACTUAL_CROSSCHECK_ORDERS),
            "actual_ballot_word_count": sum(row["actual_path_count"] for row in actual),
            "actual_gap_six_word_count": sum(row["actual_gap_six_path_count"] for row in actual),
            "actual_gap_six_key_count": sum(row["actual_gap_six_key_count"] for row in actual),
            "actual_model_missing_or_unexpected_words": sum(
                row["missing_actual_words"] + row["unexpected_model_words"] for row in actual),
            "formula_replay_ranks": list(FORMULA_REPLAY_RANKS),
            "first_old_conjecture_violation_order": min(order for order, _ in old_violations),
            "finite_audits_are_not_the_arbitrary_rank_proof": True,
        },
        "scope_boundary": "the theorem settles every unrestricted actual gap-six key fiber's cross-order maximum and gives a two-family inverse. It does not give arbitrary-gap multiplicity closed forms, classify arbitrary R-systems beyond gap six, construct a natural area partner, or solve the original problem",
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
    require(raw == canonical_bytes(build_analysis()), (str(path), "content mismatch"))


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
