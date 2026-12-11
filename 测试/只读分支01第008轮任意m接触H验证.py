#!/usr/bin/env python3
"""Read-only independent stdlib verifier for Branch 01 Round 008.

No project module is imported and no repository file is read during normal
execution.  Words, canonical labels, contact models, complete subfamily
fibers, exact counts, external bounds and periodic extrema are rebuilt
from the definitions.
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




def positive_loss_runs(beta):
    beta=tuple(beta)
    require(beta and all(type(value) is int and value>=0 for value in beta),beta)
    rows=[row for row,value in enumerate(beta) if value]
    result=[];start=0
    while start<len(rows):
        stop=start+1
        while stop<len(rows) and rows[stop]==rows[stop-1]+1:
            stop+=1
        first,last=rows[start],rows[stop-1]+1
        result.append((first,beta[first:last],last==len(beta)))
        start=stop
    return result


def reduce_run(run,terminal):
    run=tuple(run)
    require(run and all(type(value) is int and value>0 for value in run) and
            type(terminal) is bool,(run,terminal))
    if all(value==1 for value in run):
        return (1,)
    heavy=[row for row,value in enumerate(run) if value>=2]
    first,last=heavy[0],heavy[-1]
    out=[run[first]];previous_heavy=first
    for row in heavy[1:]:
        if row>previous_heavy+1:
            out.append(1)
        out.append(run[row]);previous_heavy=row
    trailing=len(run)-last-1
    require(trailing>=1,(run,terminal))
    out.extend([1]*(min(trailing,2) if terminal else 1))
    return tuple(out)


def fast_skeleton(word):
    beta=losses_from_word(word)
    signature=descent_signature(word)
    even=sum(position%2==0 for position in signature)
    pieces=[];tau=0
    for start,run,terminal in positive_loss_runs(beta):
        core=reduce_run(run,terminal)
        if core==(1,):
            if terminal:
                tau=1
            continue
        pieces.append(('T' if terminal else 'N')+'('+','.join(map(str,core))+')')
    return {'actual_gap':sum(beta)-even,'label':'+'.join(pieces)+('+tau' if tau else '')}


@functools.lru_cache(None)
def positive_compositions(total,count):
    require(type(total) is int and type(count) is int and total>=0 and count>=0,(total,count))
    if count==0:
        return ((),) if total==0 else ()
    if total<count:
        return ()
    result=[]
    for cuts in itertools.combinations(range(1,total),count-1):
        points=(0,)+cuts+(total,)
        result.append(tuple(points[index+1]-points[index] for index in range(count)))
    return tuple(result)


residual=SimpleNamespace(
    validate_order=validate_order,ballot_words=ballot_words,
    descent_signature=descent_signature,even_rows_from_signature=even_rows_from_signature,
    zero_rows_from_signature=zero_rows_from_signature,
    signature_from_zero_even=signature_from_zero_even,
    fitted_partition_from_beta=fitted_partition_from_beta,word_from_losses=word_from_losses,
    losses_from_word=losses_from_word,ordinary_closure=ordinary_closure,h_token=h_token,
    positive_compositions=positive_compositions,fast_skeleton=fast_skeleton)

ROOT=Path(__file__).resolve().parents[1]
DEFAULT_WITNESS=ROOT/'见证'/'运输'/'branch01-contact-m-h-rank-law.json'
BRANCH='01';ROUND=8;DATE='2026-12-11'
PUBLIC_BASE_COMMIT='eee958eed7ef3f7eaac50a209b41e2283861bed5'
PREVIOUS_ROUND_COMMIT='e97194a644cb7174d47819f739f853e05a62789e'
CENSUS_MAX_ORDERS={1:12,2:12,3:12,4:13,5:15}
FULL_INVERSE_MAX_ORDERS={1:12,2:12,3:12,4:13,5:14}
CENSUS_SPECS=tuple((m,n) for m,maximum in CENSUS_MAX_ORDERS.items()
                   for n in range(2*m,maximum+1))
ACTUAL_AUDIT_ORDERS=tuple(range(1,10))
ACTUAL_CORE_COUNTS=(1,2,3,4)
THRESHOLD_CORE_COUNTS=tuple(range(1,11))
FORMULA_REPLAY_SPECS=tuple((m,rank) for m in range(1,6)
    for rank in sorted({m,m+1,6*m*m+m,1000}))


def safe_binomial(n: int, k: int) -> int:
    require(type(n) is int and type(k) is int, (n, k))
    return math.comb(n, k) if n >= k >= 0 else 0


def validate_core_count(core_count: int) -> None:
    require(type(core_count) is int and core_count >= 1, core_count)


def contact_parameters(n: int, core_count: int, heavy_starts, even_rows):
    """Allow touching H blocks in one positive-loss run and free ordinary rows."""
    validate_core_count(core_count)
    residual.validate_order(n, 2 * core_count)
    heavy = tuple(heavy_starts)
    rows = residual.even_rows_from_signature(n, [2 * row + 2 for row in even_rows])
    require(len(heavy) == core_count and list(heavy) == sorted(set(heavy)) and
            all(type(row) is int and 0 <= row <= n - 2 for row in heavy) and
            all(right - left >= 2 for left, right in zip(heavy, heavy[1:])),
            (n, core_count, heavy, "not legal contact H heavy blocks"))
    forbidden = {row for heavy_row in heavy for row in (heavy_row, heavy_row + 1)}
    require(not set(rows) & forbidden, (n, core_count, heavy, rows, "core-adjacent even row"))
    return heavy, rows


def contact_losses(n: int, core_count: int, heavy_starts, even_rows) -> dict[int, int]:
    heavy, rows = contact_parameters(n, core_count, heavy_starts, even_rows)
    losses = {row: 1 for row in rows}
    for heavy_row in heavy:
        losses.update({heavy_row: 2, heavy_row + 1: 1})
    beta = tuple(losses.get(row, 0) for row in range(n))
    require(residual.fitted_partition_from_beta(n, beta) is not None,
            (n, core_count, heavy, rows, beta))
    return losses


def contact_record(n: int, core_count: int, heavy_starts, even_rows) -> dict:
    heavy, rows = contact_parameters(n, core_count, heavy_starts, even_rows)
    closure = residual.ordinary_closure(n, rows)
    tokens = [residual.h_token(n, heavy_row) for heavy_row in heavy]
    zero = closure | set().union(*tokens)
    signature = residual.signature_from_zero_even(n, zero, rows)
    return {"order": n, "core_count": core_count, "heavy_starts": list(heavy),
            "even_rows": list(rows), "ordinary_closure": sorted(closure),
            "core_tokens": [sorted(token) for token in tokens],
            "zero_rows": sorted(zero), "area": len(rows) + 3 * core_count,
            "even_descent_count": len(rows), "gap": 3 * core_count,
            "signature": list(signature)}


@functools.lru_cache(None)
def contact_labels(core_count: int) -> tuple[str, ...]:
    validate_core_count(core_count)
    labels = set()
    for run_count in range(1, core_count + 1):
        for composition in residual.positive_compositions(core_count, run_count):
            for terminal in (False, True):
                pieces = []
                for index, size in enumerate(composition):
                    is_terminal = terminal and index == run_count - 1
                    pieces.append(("T" if is_terminal else "N") +
                                  "(" + ",".join(["2", "1"] * size) + ")")
                labels.add("+".join(pieces))
    require(len(labels) == 2 ** core_count, (core_count, len(labels)))
    return tuple(sorted(labels))


def contact_rank_count(n: int, core_count: int, rank: int) -> int:
    validate_core_count(core_count)
    require(type(n) is int and type(rank) is int and n >= 1 and rank >= 0, (n, core_count, rank))
    return (safe_binomial(n - core_count - 1, core_count) *
            safe_binomial(n - 1 - 2 * core_count, rank) +
            safe_binomial(n - core_count - 1, core_count - 1) *
            safe_binomial(n - 2 * core_count, rank))


def contact_total_count(n: int, core_count: int) -> int:
    return sum(contact_rank_count(n, core_count, rank) for rank in range(n))


def contact_member(n: int, core_count: int, heavy_starts, even_rows,
                   check_skeleton: bool = True) -> dict:
    heavy, rows = contact_parameters(n, core_count, heavy_starts, even_rows)
    expected = contact_record(n, core_count, heavy, rows)
    losses = contact_losses(n, core_count, heavy, rows)
    beta = tuple(losses.get(row, 0) for row in range(n))
    partition = residual.fitted_partition_from_beta(n, beta)
    word = residual.word_from_losses(n, beta)
    signature = residual.descent_signature(word)
    require(sum(beta) == expected["area"] and signature == tuple(expected["signature"]) and
            residual.losses_from_word(word) == beta,
            (n, core_count, heavy, rows, word, signature, expected))
    label = None
    if check_skeleton:
        skeleton = residual.fast_skeleton(word)
        label = skeleton["label"]
        require(skeleton["actual_gap"] == 3 * core_count and label in contact_labels(core_count),
                (n, core_count, heavy, rows, word, skeleton["label"]))
    return {"order": n, "core_count": core_count, "heavy_starts": list(heavy),
            "even_rows": list(rows), "word": word, "area": expected["area"],
            "zero_rows": expected["zero_rows"], "signature": list(signature),
            "loss_vector": list(beta), "strict_partition": list(partition),
            "skeleton": label}


def contact_readings(n: int, core_count: int):
    validate_core_count(core_count)
    if n < 2 * core_count:
        return
    for heavy in itertools.combinations(range(n - 1), core_count):
        if any(right - left < 2 for left, right in zip(heavy, heavy[1:])):
            continue
        forbidden = {row for heavy_row in heavy for row in (heavy_row, heavy_row + 1)}
        allowed = [row for row in range(n - 1) if row not in forbidden]
        for size in range(len(allowed) + 1):
            for rows in itertools.combinations(allowed, size):
                yield heavy, rows


def decode_contact(word: str, core_count: int):
    n = len(word) // 2
    validate_core_count(core_count)
    beta = residual.losses_from_word(word)
    heavy = tuple(row for row, value in enumerate(beta) if value == 2)
    require(len(heavy) == core_count and set(beta) <= {0, 1, 2} and
            all(row + 1 < n and beta[row + 1] == 1 for row in heavy), (word, core_count, beta))
    rows = residual.even_rows_from_signature(n, residual.descent_signature(word))
    contact_parameters(n, core_count, heavy, rows)
    require(contact_losses(n, core_count, heavy, rows) ==
            {row: value for row, value in enumerate(beta) if value}, (word, core_count, heavy, rows))
    member = contact_member(n, core_count, heavy, rows, True)
    require(member["word"] == word, (word, heavy, rows))
    return heavy, rows


def contact_candidate_starts(n: int, even_rows, zero: set[int]) -> tuple[int, ...]:
    rows = tuple(even_rows)
    closure = residual.ordinary_closure(n, rows)
    require(closure <= zero, (n, rows, sorted(closure - zero), "closure not in zero rows"))
    row_set = set(rows)
    return tuple(heavy for heavy in range(n - 1)
                 if not {heavy, heavy + 1} & row_set and residual.h_token(n, heavy) <= zero)


def external_vandermonde_bound(rank: int, internal_count: int,
                               external_count: int, core_count: int) -> int:
    validate_core_count(core_count)
    require(type(rank) is int and type(internal_count) is int and
            type(external_count) is int and rank >= internal_count >= 0 and
            external_count >= 0, (rank, internal_count, external_count, core_count))
    return (safe_binomial(internal_count + external_count, core_count) -
            safe_binomial(internal_count, core_count))


def universal_rank_bound(rank: int, core_count: int) -> int:
    validate_core_count(core_count)
    require(type(rank) is int and rank >= 0, (rank, core_count))
    return max(safe_binomial(rank, core_count),
               safe_binomial(rank + 4 * core_count, core_count) -
               safe_binomial(rank, core_count))


def sharp_criterion(rank: int, core_count: int) -> bool:
    validate_core_count(core_count)
    require(type(rank) is int and rank >= 0, (rank, core_count))
    return (rank >= core_count and
            2 * safe_binomial(rank, core_count) >=
            safe_binomial(rank + 4 * core_count, core_count))


def simple_sufficient_rank(core_count: int) -> int:
    validate_core_count(core_count)
    return 6 * core_count * core_count + core_count


def first_criterion_rank(core_count: int) -> int:
    validate_core_count(core_count)
    for rank in range(core_count, simple_sufficient_rank(core_count) + 1):
        if sharp_criterion(rank, core_count):
            return rank
    raise VerificationError((core_count, "missing sharp criterion rank"))


def contact_fiber_from_key(n: int, core_count: int, area: int, signature,
                           include_words: bool = False,
                           check_skeleton: bool = False) -> dict:
    """Invert a complete key intersected with the contact m-H subfamily."""
    validate_core_count(core_count)
    residual.validate_order(n, 2 * core_count)
    signature = tuple(signature)
    rows = residual.even_rows_from_signature(n, signature)
    rank = len(rows)
    require(area == rank + 3 * core_count, (n, core_count, area, signature))
    zero = residual.zero_rows_from_signature(n, signature)
    closure = residual.ordinary_closure(n, rows)
    candidates = contact_candidate_starts(n, rows, zero)
    internal = tuple(row for row in candidates if residual.h_token(n, row) <= closure)
    external = tuple(row for row in candidates if row not in internal)
    external_rows = sorted(zero - closure)
    internal_charges = [row - 1 for row in internal]
    require(len(internal) <= rank and
            all(charge in set(rows) for charge in internal_charges) and
            len(internal_charges) == len(set(internal_charges)),
            (n, core_count, rows, internal, internal_charges))
    require(len(external) <= 2 * len(external_rows),
            (n, core_count, external, external_rows))

    members = []
    for heavy in itertools.combinations(candidates, core_count):
        if any(right - left < 2 for left, right in zip(heavy, heavy[1:])):
            continue
        expected = contact_record(n, core_count, heavy, rows)
        if set(expected["zero_rows"]) != zero:
            continue
        if include_words:
            member = contact_member(n, core_count, heavy, rows, check_skeleton)
            require(member["area"] == area and tuple(member["signature"]) == signature,
                    (n, core_count, area, signature, member))
            members.append(member)
        else:
            members.append(expected)

    tight_bound = (external_vandermonde_bound(rank, len(internal), len(external), core_count)
                   if external_rows else safe_binomial(len(internal), core_count))
    if external_rows:
        universal_bound = (safe_binomial(rank + 4 * core_count, core_count) -
                           safe_binomial(rank, core_count))
    else:
        universal_bound = safe_binomial(rank, core_count)
    require(len(members) <= tight_bound <= universal_bound <= universal_rank_bound(rank, core_count),
            (n, core_count, area, signature, len(members), tight_bound, universal_bound))
    criterion = sharp_criterion(rank, core_count)
    if criterion:
        require(len(members) <= safe_binomial(rank, core_count),
                (n, core_count, rank, len(members), "sharp criterion failure"))
    return {"order": n, "core_count": core_count, "area": area,
            "signature": list(signature), "even_rows": list(rows), "rank": rank,
            "ordinary_closure": sorted(closure), "zero_rows": sorted(zero),
            "external_zero_rows": external_rows, "external_size": len(external_rows),
            "class_kind": "internal" if not external_rows else f"external_d{len(external_rows)}",
            "candidate_starts": list(candidates), "internal_candidates": list(internal),
            "external_candidates": list(external), "internal_charge_rows": internal_charges,
            "complete_contact_subfamily_fiber_size": len(members),
            "vandermonde_tight_count_bound": tight_bound,
            "universal_external_rank_bound": universal_bound,
            "sharp_criterion_applies": criterion,
            "sharp_binomial_bound": safe_binomial(rank, core_count) if criterion else None,
            "heavy_start_tuples": [member["heavy_starts"] for member in members],
            "members": members}


def complete_contact_fiber(n: int, core_count: int, heavy_starts, even_rows,
                           include_words: bool = False,
                           check_skeleton: bool = False) -> dict:
    heavy, rows = contact_parameters(n, core_count, heavy_starts, even_rows)
    record = contact_record(n, core_count, heavy, rows)
    fiber = contact_fiber_from_key(n, core_count, record["area"], record["signature"],
                                   include_words, check_skeleton)
    require(list(heavy) in fiber["heavy_start_tuples"], (n, core_count, heavy, rows, fiber))
    return fiber


def periodic_parameters(core_count: int, rank: int):
    validate_core_count(core_count)
    require(type(rank) is int and rank >= core_count, (core_count, rank))
    n = 3 * rank
    rows = tuple(3 * index for index in range(rank))
    candidates = tuple(3 * index + 1 for index in range(rank))
    return n, rows, candidates


def periodic_contact_fiber(core_count: int, rank: int,
                           include_words: bool = False,
                           check_skeleton: bool = False) -> dict:
    n, rows, candidates = periodic_parameters(core_count, rank)
    fiber = complete_contact_fiber(n, core_count, candidates[:core_count], rows,
                                   include_words, check_skeleton)
    expected = [list(heavy) for heavy in itertools.combinations(candidates, core_count)]
    require(tuple(fiber["candidate_starts"]) == candidates and
            fiber["external_size"] == 0 and
            fiber["complete_contact_subfamily_fiber_size"] == safe_binomial(rank, core_count) and
            fiber["heavy_start_tuples"] == expected,
            (core_count, rank, fiber, safe_binomial(rank, core_count)))
    return fiber


def periodic_formula_replay(core_count: int, rank: int, enumerate_fiber: bool = False) -> dict:
    n, rows, candidates = periodic_parameters(core_count, rank)
    closure = residual.ordinary_closure(n, rows)
    for heavy in candidates:
        require(not {heavy, heavy + 1} & set(rows) and residual.h_token(n, heavy) <= closure,
                (core_count, rank, heavy))
    # Every m-subset has pairwise distances at least three and all tokens lie in B.
    # Thus the complete contact-subfamily fiber is exactly this collection of subsets.
    if enumerate_fiber:
        fiber = periodic_contact_fiber(core_count, rank, False, False)
        require(fiber["complete_contact_subfamily_fiber_size"] == safe_binomial(rank, core_count),
                (core_count, rank, "periodic full-fiber replay"))
    member = contact_member(n, core_count, candidates[:core_count], rows, True)
    return {"core_count": core_count, "rank": rank, "order": n,
            "area": rank + 3 * core_count, "candidate_start_count": len(candidates),
            "complete_contact_subfamily_fiber_size": safe_binomial(rank, core_count),
            "closed_form": "binomial(rank,core_count)",
            "complete_fiber_enumerated": enumerate_fiber,
            "representative_check_level": "linear_loss_word_area_signature_skeleton_checked",
            "representative_word_sha256": hashlib.sha256(member["word"].encode()).hexdigest(),
            "representative_signature_sha256": hashlib.sha256(
                json.dumps(member["signature"], separators=(",", ":")).encode()).hexdigest(),
            "representative_skeleton": member["skeleton"],
            "sharp_criterion_applies": sharp_criterion(rank, core_count),
            "simple_sufficient_threshold_applies": rank >= simple_sufficient_rank(core_count)}


def threshold_row(core_count: int) -> dict:
    first = first_criterion_rank(core_count)
    sufficient = simple_sufficient_rank(core_count)
    require(sharp_criterion(first, core_count) and sharp_criterion(sufficient, core_count),
            (core_count, first, sufficient, "criterion does not hold"))
    if first > core_count:
        require(not sharp_criterion(first - 1, core_count),
                (core_count, first, "not the first criterion rank"))
    require(2 * safe_binomial(sufficient, core_count) >
            safe_binomial(sufficient + 4 * core_count, core_count),
            (core_count, sufficient, "simple sufficient ratio"))
    return {"core_count": core_count,
            "first_rank_satisfying_general_external_criterion": first,
            "simple_explicit_sufficient_rank": sufficient,
            "criterion_is_sufficient_not_claimed_necessary": True,
            "strict_ratio_at_simple_sufficient_rank": True}


def histogram_rows(counter) -> list[list[int]]:
    return [[int(key), int(counter[key])] for key in sorted(counter)]


def reading_census(n: int, core_count: int, full_inverse: bool = True) -> dict:
    groups = {}
    label_counts = collections.Counter()
    rank_counts = collections.Counter()
    words = set()
    reading_count = 0
    for heavy, rows in contact_readings(n, core_count):
        member = contact_member(n, core_count, heavy, rows, True)
        require(member["word"] not in words, (n, core_count, heavy, rows, "duplicate word"))
        words.add(member["word"])
        label_counts[member["skeleton"]] += 1
        rank_counts[len(rows)] += 1
        key = (member["area"], tuple(member["signature"]))
        groups.setdefault(key, []).append(tuple(heavy))
        reading_count += 1

    expected_rank_counts = {rank: contact_rank_count(n, core_count, rank)
                            for rank in range(n) if contact_rank_count(n, core_count, rank)}
    require(dict(rank_counts) == expected_rank_counts and
            reading_count == len(words) == contact_total_count(n, core_count),
            (n, core_count, reading_count, len(words), rank_counts, expected_rank_counts))
    require(set(label_counts) <= set(contact_labels(core_count)),
            (n, core_count, set(label_counts) - set(contact_labels(core_count))))

    inverse_checked = 0
    bound_violations = 0
    criterion_violations = 0
    maximum_external_candidates = 0
    if full_inverse:
        for (area, signature), expected in groups.items():
            fiber = contact_fiber_from_key(n, core_count, area, signature, False, False)
            if fiber["heavy_start_tuples"] != [list(heavy) for heavy in expected]:
                bound_violations += 1
                continue
            maximum_external_candidates = max(maximum_external_candidates,
                                              len(fiber["external_candidates"]))
            if not (fiber["complete_contact_subfamily_fiber_size"] <=
                    fiber["vandermonde_tight_count_bound"] <=
                    fiber["universal_external_rank_bound"]):
                bound_violations += 1
            if fiber["sharp_criterion_applies"] and not (
                    fiber["complete_contact_subfamily_fiber_size"] <=
                    safe_binomial(fiber["rank"], core_count)):
                criterion_violations += 1
            inverse_checked += 1
        require(bound_violations == criterion_violations == 0,
                (n, core_count, bound_violations, criterion_violations))
    multiplicity = collections.Counter(len(readings) for readings in groups.values())
    return {"core_count": core_count, "order": n, "reading_count": reading_count,
            "predicted_reading_count": contact_total_count(n, core_count),
            "rank_reading_counts": [[rank, rank_counts[rank]] for rank in sorted(rank_counts)],
            "distinct_contact_key_count": len(groups),
            "observed_skeleton_label_count": len(label_counts),
            "observed_skeleton_labels": sorted(label_counts),
            "skeleton_reading_histogram": [[label, label_counts[label]]
                                            for label in sorted(label_counts)],
            "maximum_model_key_fiber_size": max((len(readings) for readings in groups.values()),
                                                default=0),
            "multiplicity_histogram": histogram_rows(multiplicity),
            "full_inverse_checked": full_inverse,
            "full_inverse_key_count": inverse_checked,
            "inverse_or_vandermonde_bound_violations": bound_violations,
            "sharp_criterion_violations": criterion_violations,
            "maximum_external_candidate_count": maximum_external_candidates,
            "all_words_loss_area_signature_skeleton_checked": True}


def actual_contact_word_crosscheck(n: int) -> dict:
    """Finite audit only: compare ballot-word labels with the constructed model."""
    residual.validate_order(n)
    model = {}
    for core_count in ACTUAL_CORE_COUNTS:
        if n < 2 * core_count:
            continue
        words = set()
        for heavy, rows in contact_readings(n, core_count):
            member = contact_member(n, core_count, heavy, rows, False)
            words.add(member["word"])
        model[core_count] = words
    actual = {core_count: set() for core_count in model}
    path_count = 0
    target_gaps = {3 * core_count: core_count for core_count in model}
    for word in residual.ballot_words(n):
        path_count += 1
        beta = residual.losses_from_word(word)
        signature = residual.descent_signature(word)
        rows = residual.even_rows_from_signature(n, signature)
        gap = sum(beta) - len(rows)
        core_count = target_gaps.get(gap)
        if core_count is None:
            continue
        label = residual.fast_skeleton(word)["label"]
        if label not in contact_labels(core_count):
            continue
        heavy, decoded_rows = decode_contact(word, core_count)
        require(tuple(rows) == tuple(decoded_rows), (n, core_count, word, rows, decoded_rows))
        actual[core_count].add(word)
    require(path_count == math.comb(2 * n, n), (n, path_count))
    rows_out = []
    for core_count in model:
        missing = model[core_count] - actual[core_count]
        unexpected = actual[core_count] - model[core_count]
        require(not missing and not unexpected,
                (n, core_count, sorted(missing), sorted(unexpected)))
        rows_out.append({"core_count": core_count,
                         "actual_contact_word_count": len(actual[core_count]),
                         "model_contact_word_count": len(model[core_count]),
                         "predicted_contact_word_count": contact_total_count(n, core_count),
                         "missing_actual_words": len(missing),
                         "unexpected_actual_words": len(unexpected)})
    return {"order": n, "actual_path_count": path_count,
            "contact_crosschecks": rows_out,
            "finite_audit_not_arbitrary_order_proof": True}


def summarize_periodic_fiber(fiber: dict) -> dict:
    return {key: value for key, value in fiber.items() if key != "members"}


def round_seven_double_hub_example() -> dict:
    n = 14
    rows = (0, 5, 8, 11)
    closure = residual.ordinary_closure(n, rows)
    zero = closure | {3}
    signature = residual.signature_from_zero_even(n, zero, rows)
    fiber = contact_fiber_from_key(n, 2, len(rows) + 6, signature, False, False)
    require(fiber["complete_contact_subfamily_fiber_size"] == 7 and
            fiber["external_candidates"] == [1, 3] and
            fiber["vandermonde_tight_count_bound"] == 7,
            fiber)
    return summarize_periodic_fiber(fiber)


def selected_examples() -> dict:
    periodic = periodic_contact_fiber(3, 5, False, False)
    minimal = []
    for core_count in range(1, 6):
        n = 2 * core_count
        heavy = tuple(range(0, n, 2))
        member = contact_member(n, core_count, heavy, (), True)
        require(contact_total_count(n, core_count) == 1,
                (n, core_count, "minimal order must have one reading"))
        minimal.append({"core_count": core_count, "order": n,
                        "heavy_starts": list(heavy), "word": member["word"],
                        "skeleton": member["skeleton"], "rank": 0,
                        "complete_contact_subfamily_fiber_size": 1})
    return {"three_core_periodic_rank_five": summarize_periodic_fiber(periodic),
            "round_seven_double_hub_in_general_framework": round_seven_double_hub_example(),
            "minimal_order_terminal_contact_words": minimal}


def arbitrary_order_theorems() -> list[dict]:
    return [
        {"id": "B01-T042", "name": "arbitrary contact H family and its skeletons",
         "statement": "For every m>=1, legal starts h_1<...<h_m with gaps at least two and R avoiding every h_i,h_i+1 give unique actual words of gap 3m and area |R|+3m. Their complete signature is Z=B(R) union the union of K_2(h_i). Canonical run reduction gives exactly 2^m global contact skeletons: compositions of m into contact runs, with a terminal N/T choice."},
        {"id": "B01-T043", "name": "exact contact reading rank count",
         "statement": "With binomial coefficients zero outside their natural domain, the number of contact m-H readings of order n and rank r is C(n-m-1,m) C(n-1-2m,r) + C(n-m-1,m-1) C(n-2m,r). The two terms distinguish nonterminal and terminal last heavy starts; readings and actual words are in bijection."},
        {"id": "B01-T044", "name": "complete contact-subfamily inverse and Vandermonde external bound",
         "statement": "A complete contact-subfamily fiber consists precisely of legal m-subsets of candidates satisfying the token union equation. Internal candidates charge injectively by h to h-1 in R. If c=|I|<=r and s=|E|<=2d<=4m, then a fiber with nonempty external zero rows has at most C(c+s,m)-C(c,m)<=C(r+4m,m)-C(r,m) members; this degree-drop bound is valid across all orders."},
        {"id": "B01-T045", "name": "eventual sharp binomial rank law",
         "statement": "The period-three order 3r contact family has exactly C(r,m) members for r>=m. Consequently its cross-order maximum is exactly C(r,m) whenever 2 C(r,m)>=C(r+4m,m). This criterion holds for every r>=6m^2+m, so the sharp eventual law is proved for every fixed m. The threshold is sufficient, not asserted optimal, and the statement does not classify unrestricted gap-(3m) fibers for m>=3."},
    ]


def build_analysis() -> dict:
    census = [reading_census(n, m, n <= FULL_INVERSE_MAX_ORDERS[m])
              for m, n in CENSUS_SPECS]
    actual = [actual_contact_word_crosscheck(n) for n in ACTUAL_AUDIT_ORDERS]
    thresholds = [threshold_row(m) for m in THRESHOLD_CORE_COUNTS]
    replays = [periodic_formula_replay(m, rank, rank <= m + 1)
               for m, rank in FORMULA_REPLAY_SPECS]
    selected = selected_examples()

    label_coverage = {}
    for core_count in range(1, 6):
        observed = set().union(*(set(row["observed_skeleton_labels"]) for row in census
                                 if row["core_count"] == core_count))
        require(observed == set(contact_labels(core_count)),
                (core_count, sorted(set(contact_labels(core_count)) - observed)))
        label_coverage[str(core_count)] = len(observed)
    require(all(row["inverse_or_vandermonde_bound_violations"] == 0 and
                row["sharp_criterion_violations"] == 0 for row in census),
            "contact census failure")
    require(all(item["missing_actual_words"] == item["unexpected_actual_words"] == 0
                for row in actual for item in row["contact_crosschecks"]),
            "actual/model contact word mismatch")
    require([row["first_rank_satisfying_general_external_criterion"]
             for row in thresholds[:5]] == [4, 20, 48, 87, 137], thresholds[:5])

    full_inverse_rows = [row for row in census if row["full_inverse_checked"]]
    return {
        "metadata": {
            "branch": BRANCH, "round": ROUND, "date": DATE,
            "title": "arbitrary contact H-cores and the eventual binomial rank law",
            "public_base_commit": PUBLIC_BASE_COMMIT,
            "previous_round_commit": PREVIOUS_ROUND_COMMIT,
            "target_file_read": False, "saved_target_compared": False,
            "solver_used": False, "old_formal_witnesses_modified": False,
            "root_readme_modified": False, "main_registry_modified": False,
            "full_repository_tests_run": False, "cloud_operations_performed": False,
            "next_round_started": False,
            "arbitrary_contact_m_h_family_classified": True,
            "contact_m_h_two_power_skeletons_proved": True,
            "contact_m_h_exact_rank_count_proved": True,
            "contact_m_h_full_subfamily_fibers_classified": True,
            "contact_m_h_external_vandermonde_bound_proved": True,
            "contact_m_h_eventual_sharp_binomial_law_proved": True,
            "contact_m_h_explicit_sufficient_threshold_proved": True,
            "simple_threshold_claimed_optimal": False,
            "unrestricted_gap_three_m_classified_for_m_at_least_three": False,
            "arbitrary_gap_closed_form_multiplicities_classified": False,
            "natural_area_partner_constructed": False,
            "original_problem_solved": False,
        },
        "arbitrary_order_theorems": arbitrary_order_theorems(),
        "finite_contact_reading_census": census,
        "finite_actual_word_crosschecks": actual,
        "sharp_criterion_thresholds": thresholds,
        "periodic_formula_replays": replays,
        "selected_examples": selected,
        "evidence_summary": {
            "census_specs": [[m, n] for m, n in CENSUS_SPECS],
            "census_reading_count": sum(row["reading_count"] for row in census),
            "census_distinct_key_count": sum(row["distinct_contact_key_count"] for row in census),
            "full_inverse_key_count": sum(row["full_inverse_key_count"] for row in full_inverse_rows),
            "inverse_or_vandermonde_bound_violations": sum(
                row["inverse_or_vandermonde_bound_violations"] for row in census),
            "sharp_criterion_violations": sum(row["sharp_criterion_violations"] for row in census),
            "skeleton_label_coverage_by_core_count": label_coverage,
            "actual_crosscheck_orders": list(ACTUAL_AUDIT_ORDERS),
            "actual_ballot_word_count": sum(row["actual_path_count"] for row in actual),
            "actual_contact_word_count_by_core_count": {
                str(core_count): sum(item["actual_contact_word_count"] for row in actual
                                     for item in row["contact_crosschecks"]
                                     if item["core_count"] == core_count)
                for core_count in ACTUAL_CORE_COUNTS},
            "actual_model_missing_or_unexpected_words": 0,
            "formula_replay_specs": [[m, rank] for m, rank in FORMULA_REPLAY_SPECS],
            "finite_audits_are_not_the_arbitrary_m_proof": True,
            "simple_sufficient_threshold_is_not_claimed_optimal": True,
        },
        "scope_boundary": "the theorem classifies complete fibers only inside the explicit contact m-H subfamily and proves its eventual sharp C(r,m) cross-order law. It does not classify unrestricted gap-(3m) fibers for m>=3, give an arbitrary-gap multiplicity closed form, construct a natural area partner, or solve the original problem",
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
