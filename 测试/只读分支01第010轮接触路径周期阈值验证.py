#!/usr/bin/env python3
"""Read-only independent stdlib verifier for Branch 01 Round 010.

No project module is imported and no repository file is read during normal
execution.  Words, canonical labels, contact models, complete subfamily
fibers, path covers, normalized comparison and periodic thresholds
are rebuilt independently from the definitions.
"""
from __future__ import annotations
import argparse
import collections
import functools
from fractions import Fraction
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



# Expose the independently rebuilt Round 008 routines under the same small
# interface used by the Round 009 constructor.  This is not a project import.
contact=SimpleNamespace(
    VerificationError=VerificationError,require=require,
    canonical_bytes=canonical_bytes,safe_binomial=safe_binomial,
    validate_core_count=validate_core_count,
    contact_fiber_from_key=contact_fiber_from_key,
    complete_contact_fiber=complete_contact_fiber,
    contact_candidate_starts=contact_candidate_starts,
    contact_member=contact_member,contact_readings=contact_readings,
    contact_rank_count=contact_rank_count,contact_total_count=contact_total_count,
    periodic_formula_replay=periodic_formula_replay,
    PUBLIC_BASE_COMMIT=PUBLIC_BASE_COMMIT)

ROOT = Path(__file__).resolve().parents[1]
DEFAULT_WITNESS = ROOT / "见证" / "运输" / "branch01-contact-path-cover-rank-law.json"
VerificationError = contact.VerificationError
require = contact.require
canonical_bytes = contact.canonical_bytes
safe_binomial = contact.safe_binomial

BRANCH = "01"
ROUND = 9
DATE = "2026-12-11"
PUBLIC_BASE_COMMIT = contact.PUBLIC_BASE_COMMIT
PREVIOUS_ROUND_COMMIT = "e4e70ae7f4b65c0e92f2ab5b0b6c112951534851"
CENSUS_MAX_ORDERS = {1: 11, 2: 12, 3: 12, 4: 12}
CENSUS_SPECS = tuple((m, n) for m, maximum in CENSUS_MAX_ORDERS.items()
                     for n in range(2 * m, maximum + 1))
BRUTE_COVER_MAX_D = 9
MERGE_MAX_D = 8
MULTIBLOCK_MAX_D = 7
FORMULA_TABLE_CORE_COUNTS = tuple(range(1, 6))
FORMULA_TABLE_RANKS = tuple(range(13))
FORMULA_REPLAY_SPECS = tuple(
    (m, rank) for m in range(1, 6)
    for rank in sorted({0, 1, m, m + 1, 3 * m - 1, 1000}))


def _trim(polynomial) -> tuple[int, ...]:
    values = list(polynomial)
    require(all(type(value) is int for value in values), polynomial)
    while values and values[-1] == 0:
        values.pop()
    return tuple(values)


def polynomial_coefficient(polynomial, degree: int) -> int:
    require(type(degree) is int and degree >= 0, degree)
    return polynomial[degree] if degree < len(polynomial) else 0


def polynomial_add(left, right) -> tuple[int, ...]:
    size = max(len(left), len(right))
    return _trim((left[index] if index < len(left) else 0) +
                 (right[index] if index < len(right) else 0)
                 for index in range(size))


def polynomial_shift(polynomial) -> tuple[int, ...]:
    return _trim((0,) + tuple(polynomial))


def polynomial_product(left, right) -> tuple[int, ...]:
    if not left or not right:
        return ()
    output = [0] * (len(left) + len(right) - 1)
    for i, a in enumerate(left):
        for j, b in enumerate(right):
            output[i + j] += a * b
    return _trim(output)


def polynomial_leq(left, right) -> bool:
    return all(polynomial_coefficient(left, degree) <=
               polynomial_coefficient(right, degree)
               for degree in range(max(len(left), len(right))))


def binomial_polynomial(rank: int) -> tuple[int, ...]:
    require(type(rank) is int and rank >= 0, rank)
    return tuple(math.comb(rank, degree) for degree in range(rank + 1))


@functools.lru_cache(None)
def g_polynomial(d: int) -> tuple[int, ...]:
    """Covers of a d-vertex path with both endpoint loops allowed."""
    require(type(d) is int and d >= 0, d)
    if d == 0:
        return (1, 1)
    if d == 1:
        return (0, 2, 1)
    return polynomial_shift(polynomial_add(g_polynomial(d - 1), g_polynomial(d - 2)))


@functools.lru_cache(None)
def h_polynomial(d: int) -> tuple[int, ...]:
    """The same covers after deleting the left endpoint loop."""
    require(type(d) is int and d >= 1, d)
    return (0, 1) if d == 1 else polynomial_shift(g_polynomial(d - 2))


def path_cover_value(core_count: int, rank: int, d: int) -> int:
    contact.validate_core_count(core_count)
    require(type(rank) is int and rank >= 0 and type(d) is int, (core_count, rank, d))
    if rank == 0:
        require(1 <= d <= 2 * core_count, (core_count, rank, d))
        return polynomial_coefficient(h_polynomial(d), core_count)
    require(0 <= d <= 2 * core_count, (core_count, rank, d))
    polynomial = polynomial_product(binomial_polynomial(rank - 1), g_polynomial(d))
    return polynomial_coefficient(polynomial, core_count)


def rank_maximizers(core_count: int, rank: int) -> tuple[int, ...]:
    contact.validate_core_count(core_count)
    require(type(rank) is int and rank >= 0, rank)
    values = {d: path_cover_value(core_count, rank, d)
              for d in range(0 if rank else 1, 2 * core_count + 1)}
    maximum = max(values.values())
    return tuple(d for d, value in values.items() if value == maximum)


def exact_rank_maximum(core_count: int, rank: int) -> int:
    maximizers = rank_maximizers(core_count, rank)
    return path_cover_value(core_count, rank, maximizers[0])


# Defined after the polynomial routines; no saved target is consulted.
PATH_FULL_SPECS = tuple(
    (m, rank, d) for m in range(1, 5) for rank in range(6)
    for d in range(0 if rank else 1, 2 * m + 1)
    if 0 < path_cover_value(m, rank, d) <= 60)


def external_blocks(n: int, even_rows, zero) -> tuple[tuple[int, ...], ...]:
    rows = tuple(even_rows)
    closure = residual.ordinary_closure(n, rows)
    zero = set(zero)
    require(zero <= set(range(n)) and closure <= zero, (n, rows, sorted(zero)))
    external = sorted(zero - closure)
    blocks = []
    for row in external:
        if not blocks or row - blocks[-1][-1] != 2:
            blocks.append([row])
        else:
            blocks[-1].append(row)
    return tuple(tuple(block) for block in blocks)


def old_three_term_value(core_count: int, rank: int) -> int:
    """The discarded positive-rank conjecture, under the old zero convention."""
    contact.validate_core_count(core_count)
    require(type(rank) is int and rank >= 1, rank)
    p = safe_binomial(rank, core_count)
    v = (safe_binomial(rank, core_count - 1) +
         safe_binomial(rank - 1, core_count - 1))
    w = (safe_binomial(rank + 1, core_count - 1) +
         safe_binomial(rank - 1, core_count - 2))
    return max(p, v, w)


def small_m_law(core_count: int, rank: int) -> int:
    require(core_count in (1, 2) and type(rank) is int and rank >= 0,
            (core_count, rank))
    if core_count == 1:
        return {0: 1, 1: 2, 2: 2}.get(rank, rank)
    return max(rank + 2, 2 * rank - 1, safe_binomial(rank, 2))


def block_cover_bound_from_key(n: int, core_count: int, area: int, signature) -> dict:
    """Exact inverse plus the per-block and merged coefficientwise bounds."""
    fiber = contact.contact_fiber_from_key(n, core_count, area, signature, False, False)
    rows = tuple(fiber["even_rows"])
    rank = fiber["rank"]
    zero = set(fiber["zero_rows"])
    blocks = external_blocks(n, rows, zero)
    d = sum(map(len, blocks))
    internal = tuple(fiber["internal_candidates"])
    external = tuple(fiber["external_candidates"])
    external_set = set(external)
    internal_charges = tuple(fiber["internal_charge_rows"])
    q = sum(bool(block) and block[0] - 2 in external_set for block in blocks)
    require(len(internal) + q <= rank,
            (n, core_count, rows, internal, blocks, q, "left-loop charge failure"))

    allowed_by_block = []
    block_rows = []
    polynomial = binomial_polynomial(rank - q)
    for block in blocks:
        allowed = {block[0] - 2} | set(block)
        actual = tuple(row for row in external if row in allowed)
        allowed_by_block.append(allowed)
        has_left_loop = block[0] - 2 in external_set
        if has_left_loop:
            charge = block[0] - 3
            require(charge in rows and charge not in internal_charges,
                    (n, core_count, block, charge, internal_charges))
        block_polynomial = g_polynomial(len(block)) if has_left_loop else h_polynomial(len(block))
        polynomial = polynomial_product(polynomial, block_polynomial)
        block_rows.append({
            "external_zero_rows": list(block), "length": len(block),
            "possible_external_starts": sorted(allowed),
            "actual_external_starts": list(actual),
            "left_loop_present": has_left_loop,
            "left_loop_charge_row": block[0] - 3 if has_left_loop else None,
            "relaxation_polynomial": "G" if has_left_loop else "H",
            "polynomial_coefficients": list(block_polynomial),
        })
    allowed_union = set().union(*allowed_by_block) if allowed_by_block else set()
    require(external_set <= allowed_union and
            sum(len(row["actual_external_starts"]) for row in block_rows) == len(external),
            (n, core_count, external, blocks, "external candidate outside its block"))
    raw_bound = polynomial_coefficient(polynomial, core_count)
    if d == 0:
        merged_bound = safe_binomial(rank, core_count)
        merged_polynomial = binomial_polynomial(rank)
    elif rank == 0:
        merged_polynomial = h_polynomial(d)
        merged_bound = polynomial_coefficient(merged_polynomial, core_count)
    else:
        merged_polynomial = polynomial_product(binomial_polynomial(rank - 1), g_polynomial(d))
        merged_bound = polynomial_coefficient(merged_polynomial, core_count)
    size = fiber["complete_contact_subfamily_fiber_size"]
    global_maximum = exact_rank_maximum(core_count, rank)
    require(size <= raw_bound <= merged_bound <= global_maximum,
            (n, core_count, rank, d, size, raw_bound, merged_bound, global_maximum))
    return {
        "order": n, "core_count": core_count, "area": area,
        "signature": list(signature), "rank": rank, "external_size": d,
        "even_rows": list(rows), "zero_rows": sorted(zero),
        "complete_contact_subfamily_fiber_size": size,
        "candidate_starts": fiber["candidate_starts"],
        "internal_candidates": list(internal), "external_candidates": list(external),
        "internal_charge_rows": list(internal_charges),
        "left_loop_count": q, "block_count": len(blocks), "blocks": block_rows,
        "block_cover_bound": raw_bound, "merged_single_block_bound": merged_bound,
        "exact_cross_order_rank_maximum": global_maximum,
        "actual_leq_block_leq_merged_leq_global": True,
        "heavy_start_tuples": fiber["heavy_start_tuples"],
    }


def summarize_fiber(fiber: dict) -> dict:
    return {key: value for key, value in fiber.items() if key != "members"}


def path_parameters(core_count: int, rank: int, d: int):
    """One positive-rank external block followed by a period-three chain."""
    contact.validate_core_count(core_count)
    require(type(rank) is int and rank >= 1 and type(d) is int and 1 <= d <= 2 * core_count,
            (core_count, rank, d))
    n = 3 * rank + 2 * d
    rows = (0,) + tuple(2 * d + 3 + 3 * index for index in range(rank - 1))
    external = tuple(2 * index + 1 for index in range(d + 1))
    internal = tuple(2 * d + 4 + 3 * index for index in range(rank - 1))
    external_zero = tuple(2 * index + 3 for index in range(d))
    return n, rows, external, internal, external_zero


def zero_rank_parameters(core_count: int, d: int):
    contact.validate_core_count(core_count)
    require(type(d) is int and 1 <= d <= 2 * core_count, (core_count, d))
    n = 2 * d
    candidates = tuple(range(0, n, 2))
    return n, (), candidates, candidates


def cover_selection_g(d: int, size: int) -> tuple[int, ...]:
    """Construct one G-cover by following its recurrence, not a solver."""
    require(polynomial_coefficient(g_polynomial(d), size) > 0, (d, size))
    if d == 0:
        return () if size == 0 else (0,)
    if d == 1:
        return (0,) if size == 1 else (0, 1)
    if polynomial_coefficient(g_polynomial(d - 1), size - 1) > 0:
        return cover_selection_g(d - 1, size - 1) + (d,)
    require(polynomial_coefficient(g_polynomial(d - 2), size - 1) > 0,
            (d, size, "missing no-right-loop branch"))
    return cover_selection_g(d - 2, size - 1) + (d - 1,)


def cover_selection_h(d: int, size: int) -> tuple[int, ...]:
    require(polynomial_coefficient(h_polynomial(d), size) > 0, (d, size))
    if d == 1:
        return (0,)
    suffix = cover_selection_g(d - 2, size - 1)
    return (0,) + tuple(index + 1 for index in suffix)


def _path_representative(core_count: int, rank: int, d: int):
    n, rows, external, internal, external_zero = path_parameters(core_count, rank, d)
    choices = []
    for external_size in range(core_count + 1):
        internal_size = core_count - external_size
        if (0 <= internal_size <= len(internal) and
                polynomial_coefficient(g_polynomial(d), external_size) > 0):
            choices.append(external_size)
    require(choices, (core_count, rank, d, "empty path construction"))
    external_size = choices[0]
    selected = cover_selection_g(d, external_size)
    heavy = tuple(sorted([external[index] for index in selected] +
                         list(internal[:core_count - external_size])))
    return (n, rows, external, internal, external_zero, heavy,
            external_size, selected)


def _zero_rank_representative(core_count: int, d: int):
    n, rows, candidates, external_zero = zero_rank_parameters(core_count, d)
    selected = cover_selection_h(d, core_count)
    heavy = tuple(candidates[index] for index in selected)
    return n, rows, candidates, external_zero, heavy, selected


def _expected_path_heavy_tuples(core_count: int, rank: int, d: int):
    n, rows, external, internal, external_zero = path_parameters(core_count, rank, d)
    target = set(external_zero)
    expected = []
    for external_size in range(core_count + 1):
        internal_size = core_count - external_size
        if not 0 <= internal_size <= len(internal):
            continue
        for chosen in itertools.combinations(external, external_size):
            covered = set().union(*(residual.h_token(n, row) for row in chosen)) if chosen else set()
            if not target <= covered:
                continue
            for rest in itertools.combinations(internal, internal_size):
                expected.append(list(tuple(sorted(chosen + rest))))
    return sorted(expected)


def path_cover_fiber(core_count: int, rank: int, d: int,
                     include_words: bool = False, check_skeleton: bool = False) -> dict:
    value = path_cover_value(core_count, rank, d)
    require(rank >= 1 and d >= 1 and value > 0, (core_count, rank, d, value))
    (n, rows, external, internal, external_zero, heavy,
     external_size, selected) = _path_representative(core_count, rank, d)
    fiber = contact.complete_contact_fiber(n, core_count, heavy, rows,
                                           include_words, check_skeleton)
    expected = _expected_path_heavy_tuples(core_count, rank, d)
    require(tuple(fiber["candidate_starts"]) == tuple(sorted(external + internal)) and
            tuple(fiber["external_candidates"]) == external and
            tuple(fiber["internal_candidates"]) == internal and
            tuple(fiber["external_zero_rows"]) == external_zero and
            fiber["heavy_start_tuples"] == expected and len(expected) == value,
            (core_count, rank, d, fiber, len(expected), value))
    result = summarize_fiber(fiber)
    result.update({"construction": "positive_rank_path", "path_d": d,
                   "path_cover_value": value, "representative_external_size": external_size,
                   "representative_external_indices": list(selected)})
    return result


def zero_rank_path_fiber(core_count: int, d: int,
                         include_words: bool = False, check_skeleton: bool = False) -> dict:
    value = path_cover_value(core_count, 0, d)
    require(value > 0, (core_count, d, value))
    n, rows, candidates, external_zero, heavy, selected = _zero_rank_representative(core_count, d)
    fiber = contact.complete_contact_fiber(n, core_count, heavy, rows,
                                           include_words, check_skeleton)
    expected = []
    for chosen in itertools.combinations(candidates, core_count):
        covered = set().union(*(residual.h_token(n, row) for row in chosen))
        if set(external_zero) <= covered:
            expected.append(list(chosen))
    require(tuple(fiber["candidate_starts"]) == candidates and
            tuple(fiber["external_candidates"]) == candidates and
            not fiber["internal_candidates"] and
            tuple(fiber["external_zero_rows"]) == external_zero and
            fiber["heavy_start_tuples"] == expected and len(expected) == value,
            (core_count, d, fiber, len(expected), value))
    result = summarize_fiber(fiber)
    result.update({"construction": "zero_rank_terminal_path", "path_d": d,
                   "path_cover_value": value,
                   "representative_external_indices": list(selected)})
    return result


def _representative_hashes(member: dict) -> dict:
    return {
        "representative_word_sha256": hashlib.sha256(member["word"].encode()).hexdigest(),
        "representative_signature_sha256": hashlib.sha256(
            json.dumps(member["signature"], separators=(",", ":")).encode()).hexdigest(),
        "representative_skeleton": member["skeleton"],
    }


def path_formula_replay(core_count: int, rank: int, d: int | None = None,
                        enumerate_fiber: bool = False) -> dict:
    contact.validate_core_count(core_count)
    require(type(rank) is int and rank >= 0, rank)
    if d is None:
        d = rank_maximizers(core_count, rank)[0]
    value = path_cover_value(core_count, rank, d)
    require(value > 0, (core_count, rank, d, value))
    maximum = exact_rank_maximum(core_count, rank)
    if rank > 0 and d == 0:
        base = contact.periodic_formula_replay(core_count, rank, enumerate_fiber)
        return {"core_count": core_count, "rank": rank, "path_d": d,
                "construction": "period_three", "path_cover_value": value,
                "exact_cross_order_rank_maximum": maximum,
                "is_maximizing_d": value == maximum,
                "complete_fiber_enumerated": enumerate_fiber,
                "candidate_start_count": base["candidate_start_count"],
                "representative_check_level": base["representative_check_level"],
                "representative_word_sha256": base["representative_word_sha256"],
                "representative_signature_sha256": base["representative_signature_sha256"],
                "representative_skeleton": base["representative_skeleton"]}
    if rank == 0:
        n, rows, candidates, external_zero, heavy, selected = _zero_rank_representative(core_count, d)
        if enumerate_fiber:
            zero_rank_path_fiber(core_count, d, False, False)
        construction = "zero_rank_terminal_path"
    else:
        (n, rows, external, internal, external_zero, heavy,
         external_size, selected) = _path_representative(core_count, rank, d)
        candidates = tuple(sorted(external + internal))
        if enumerate_fiber:
            path_cover_fiber(core_count, rank, d, False, False)
        construction = "positive_rank_path"
    member = contact.contact_member(n, core_count, heavy, rows, True)
    closure = residual.ordinary_closure(n, rows)
    zero = set(member["zero_rows"])
    require(zero - closure == set(external_zero) and
            contact.contact_candidate_starts(n, rows, zero) == candidates,
            (core_count, rank, d, "representative candidate set mismatch"))
    result = {"core_count": core_count, "rank": rank, "path_d": d,
              "construction": construction, "path_cover_value": value,
              "exact_cross_order_rank_maximum": maximum,
              "is_maximizing_d": value == maximum,
              "complete_fiber_enumerated": enumerate_fiber,
              "candidate_start_count": len(candidates),
              "representative_external_indices": list(selected),
              "representative_check_level": "linear_loss_word_area_signature_skeleton_and_exact_candidates_checked"}
    result.update(_representative_hashes(member))
    return result


def brute_path_cover_polynomial(d: int, left_loop: bool = True,
                                right_loop: bool = True) -> tuple[int, ...]:
    require(type(d) is int and d >= 1, d)
    candidates = []
    if left_loop:
        candidates.append((0,))
    candidates.extend((index, index + 1) for index in range(d - 1))
    if right_loop:
        candidates.append((d - 1,))
    coefficients = [0] * (len(candidates) + 1)
    for mask in range(1 << len(candidates)):
        covered = set()
        for index, token in enumerate(candidates):
            if mask & (1 << index):
                covered.update(token)
        if covered == set(range(d)):
            coefficients[mask.bit_count()] += 1
    return _trim(coefficients)


def path_polynomial_audit() -> dict:
    rows = []
    for d in range(1, BRUTE_COVER_MAX_D + 1):
        both = brute_path_cover_polynomial(d)
        no_left = brute_path_cover_polynomial(d, False, True)
        no_right = brute_path_cover_polynomial(d, True, False)
        neither = brute_path_cover_polynomial(d, False, False)
        require(both == g_polynomial(d) and no_left == h_polynomial(d) and
                polynomial_leq(no_right, g_polynomial(d)) and
                polynomial_leq(neither, h_polynomial(d)),
                (d, both, no_left, no_right, neither))
        rows.append({"d": d, "G": list(both), "H": list(no_left),
                     "omitted_right_dominated": True,
                     "omitted_both_dominated": True,
                     "subset_enumeration_count": (1 << (d + 1)) + (1 << d) +
                                                 (1 << d) + (1 << (d - 1))})
    return {"rows": rows, "violations": 0,
            "finite_subset_audit_not_arbitrary_d_proof": True}


def polynomial_merge_audit() -> dict:
    one_x = (1, 1)
    counts = collections.Counter()
    for a in range(MERGE_MAX_D + 1):
        for b in range(1, MERGE_MAX_D + 1):
            require(polynomial_leq(polynomial_product(g_polynomial(a), h_polynomial(b)),
                                   g_polynomial(a + b)), ("A", a, b))
            counts["A_GH"] += 1
        for b in range(MERGE_MAX_D + 1):
            require(polynomial_leq(polynomial_product(g_polynomial(a), g_polynomial(b)),
                                   polynomial_product(one_x, g_polynomial(a + b))),
                    ("B", a, b))
            counts["B_GG"] += 1
    for a in range(1, MERGE_MAX_D + 1):
        require(polynomial_leq(polynomial_product(one_x, h_polynomial(a)),
                               g_polynomial(a)), ("aux", a))
        counts["auxiliary_one_x_H"] += 1
        for b in range(1, MERGE_MAX_D + 1):
            require(polynomial_leq(
                polynomial_product(one_x, polynomial_product(h_polynomial(a), h_polynomial(b))),
                g_polynomial(a + b)), ("C", a, b))
            counts["C_HH"] += 1
    for d in range(2, MERGE_MAX_D + 2):
        require(polynomial_leq(
            polynomial_product((0, 1), polynomial_product(one_x, g_polynomial(d - 2))),
            g_polynomial(d)), ("recurrence relaxation", d))
        counts["x_one_x_G"] += 1
    return {"maximum_index": MERGE_MAX_D, "checks": dict(sorted(counts.items())),
            "violations": 0, "finite_coefficient_audit_not_arbitrary_d_proof": True}


def multiblock_merge_audit() -> dict:
    checked_blocks = 0
    checked_products = 0
    for total in range(1, MULTIBLOCK_MAX_D + 1):
        for block_count in range(1, total + 1):
            for composition in residual.positive_compositions(total, block_count):
                for mask in range(1 << block_count):
                    product = (1,)
                    q = 0
                    for index, length in enumerate(composition):
                        has_left = bool(mask & (1 << index))
                        q += has_left
                        factor = g_polynomial(length) if has_left else h_polynomial(length)
                        product = polynomial_product(product, factor)
                    if q:
                        target = polynomial_product(binomial_polynomial(q - 1), g_polynomial(total))
                    else:
                        target = h_polynomial(total)
                    require(polynomial_leq(product, target),
                            (total, composition, mask, product, target))
                    checked_products += 1
                    checked_blocks += block_count
    return {"maximum_total_d": MULTIBLOCK_MAX_D,
            "composition_and_left_loop_patterns_checked": checked_products,
            "block_occurrences_checked": checked_blocks, "violations": 0,
            "finite_merge_audit_not_arbitrary_partition_proof": True}


def reading_census(n: int, core_count: int) -> dict:
    groups = {}
    words = set()
    rank_counts = collections.Counter()
    for heavy, rows in contact.contact_readings(n, core_count):
        member = contact.contact_member(n, core_count, heavy, rows, False)
        require(member["word"] not in words, (n, core_count, heavy, rows, "duplicate word"))
        words.add(member["word"])
        rank_counts[len(rows)] += 1
        key = (member["area"], tuple(member["signature"]))
        groups.setdefault(key, []).append(tuple(heavy))
    require(len(words) == contact.contact_total_count(n, core_count) and
            dict(rank_counts) == {rank: contact.contact_rank_count(n, core_count, rank)
                                  for rank in range(n)
                                  if contact.contact_rank_count(n, core_count, rank)},
            (n, core_count, len(words), rank_counts))

    old_violations = collections.Counter()
    first_old_violation = None
    block_count_histogram = collections.Counter()
    maximum_size = maximum_d = maximum_q = 0
    actual_equals_block = block_equals_merged = global_attaining = 0
    external_keys = multi_block_keys = 0
    for (area, signature), expected in groups.items():
        info = block_cover_bound_from_key(n, core_count, area, signature)
        require(info["heavy_start_tuples"] == [list(heavy) for heavy in expected],
                (n, core_count, area, signature, "complete inverse mismatch"))
        size = info["complete_contact_subfamily_fiber_size"]
        rank = info["rank"]
        d = info["external_size"]
        maximum_size = max(maximum_size, size)
        maximum_d = max(maximum_d, d)
        maximum_q = max(maximum_q, info["left_loop_count"])
        external_keys += bool(d)
        multi_block_keys += info["block_count"] >= 2
        block_count_histogram[info["block_count"]] += 1
        actual_equals_block += size == info["block_cover_bound"]
        block_equals_merged += info["block_cover_bound"] == info["merged_single_block_bound"]
        global_attaining += size == info["exact_cross_order_rank_maximum"]
        if rank >= 1:
            old = old_three_term_value(core_count, rank)
            if size > old:
                old_violations[rank] += 1
                if first_old_violation is None:
                    first_old_violation = {"rank": rank, "external_size": d,
                                           "fiber_size": size, "old_three_term_value": old,
                                           "area": area, "signature": list(signature)}
        if core_count <= 2:
            require(size <= small_m_law(core_count, rank),
                    (n, core_count, rank, size, "small-m law violation"))
    return {
        "core_count": core_count, "order": n, "reading_count": len(words),
        "predicted_reading_count": contact.contact_total_count(n, core_count),
        "distinct_contact_key_count": len(groups), "full_inverse_key_count": len(groups),
        "all_reading_words_loss_area_signature_checked": True,
        "actual_or_block_or_merged_or_global_bound_violations": 0,
        "complete_inverse_mismatches": 0,
        "maximum_fiber_size": maximum_size, "maximum_external_size": maximum_d,
        "maximum_left_loop_count": maximum_q,
        "external_key_count": external_keys, "multi_block_key_count": multi_block_keys,
        "block_count_histogram": [[key, block_count_histogram[key]]
                                  for key in sorted(block_count_histogram)],
        "actual_equals_block_bound_key_count": actual_equals_block,
        "block_equals_merged_bound_key_count": block_equals_merged,
        "global_rank_maximum_attaining_key_count": global_attaining,
        "old_three_term_violation_count": sum(old_violations.values()),
        "old_three_term_violations_by_rank": [[rank, old_violations[rank]]
                                               for rank in sorted(old_violations)],
        "first_old_three_term_violation": first_old_violation,
    }


def selected_examples() -> dict:
    examples = {}
    for name, m, rank, d in [
        ("minimal_order_three_core_counterexample", 3, 1, 3),
        ("three_core_rank_two_path", 3, 2, 4),
        ("three_core_rank_three_path", 3, 3, 3),
        ("four_core_rank_four_d_three", 4, 4, 3),
        ("four_core_rank_four_d_four", 4, 4, 4),
    ]:
        fiber = path_cover_fiber(m, rank, d, False, False)
        examples[name] = {
            "order": fiber["order"], "core_count": m, "rank": rank, "path_d": d,
            "even_rows": fiber["even_rows"], "zero_rows": fiber["zero_rows"],
            "fiber_size": fiber["complete_contact_subfamily_fiber_size"],
            "old_positive_rank_three_term_value": old_three_term_value(m, rank),
            "exact_cross_order_rank_maximum": exact_rank_maximum(m, rank),
            "heavy_start_tuples": fiber["heavy_start_tuples"],
        }
    zero = zero_rank_path_fiber(3, 4, False, False)
    examples["zero_rank_terminal_path"] = {
        "order": zero["order"], "core_count": 3, "rank": 0, "path_d": 4,
        "fiber_size": zero["complete_contact_subfamily_fiber_size"],
        "exact_cross_order_rank_maximum": exact_rank_maximum(3, 0),
        "heavy_start_tuples": zero["heavy_start_tuples"],
    }
    require(examples["minimal_order_three_core_counterexample"]["fiber_size"] == 4 and
            examples["minimal_order_three_core_counterexample"]["old_positive_rank_three_term_value"] == 1 and
            examples["four_core_rank_four_d_three"]["fiber_size"] == 22 and
            examples["four_core_rank_four_d_four"]["fiber_size"] == 26,
            examples)
    return examples


def arbitrary_order_theorems() -> list[dict]:
    return [
        {"id": "B01-T046", "name": "external parity-two blocks, path covers and left-loop charges",
         "statement": "For a complete contact key, D=Z\\B(R) splits into maximal difference-two blocks. Every external candidate associated with a block is its left loop, one of its path edges, or its right loop; terminal truncation is allowed. Each member restricts to a vertex cover of every block. Internal candidates charge injectively by h to h-1 in R, and each present left loop witnesses a distinct additional uncharged R row, so c+q<=r. Omitting candidate compatibility and omitting an absent endpoint loop gives the explicit per-block coefficient bound."},
        {"id": "B01-T047", "name": "path-cover polynomial recurrence and coefficientwise merging",
         "statement": "Let G_0=1+x, G_1=2x+x^2 and G_d=x(G_{d-1}+G_{d-2}); let H_1=x and H_d=xG_{d-2} for d>=2. These count full and left-loop-deleted path covers. For all admissible indices, G_a H_b <= G_{a+b}, G_a G_b <= (1+x)G_{a+b}, and (1+x)H_a H_b <= G_{a+b} coefficientwise; moreover (1+x)H_d <= G_d and products of H polynomials are bounded by H of the total length. Hence every positive-rank per-key bound is at most [x^m](1+x)^{r-1}G_d, while rank zero is at most [x^m]H_d."},
        {"id": "B01-T048", "name": "sharp path constructions at every d and rank",
         "statement": "For r>=1 and 1<=d<=2m, order n=3r+2d with R={0} union {2d+3+3j:0<=j<=r-2} has external starts 1,3,...,2d+1, internal starts 2d+4+3j, and D={3,5,...,2d+1}. Its complete contact fiber is exactly all external full covers plus arbitrary internal completions, of size [x^m](1+x)^{r-1}G_d. At rank zero, order 2d with R empty and even starts realizes exactly [x^m]H_d by terminal truncation. The d=0 period-three family realizes C(r,m)."},
        {"id": "B01-T049", "name": "exact arbitrary-m all-rank cross-order multiplicity law",
         "statement": "For every fixed m>=1 and r>=1, the maximum complete contact-subfamily fiber size across all orders is exactly max_{0<=d<=2m}[x^m](1+x)^{r-1}G_d(x). At r=0 it is exactly max_{1<=d<=2m}[x^m]H_d(x). The finite maximum is therefore a closed form, not merely an eventual bound. It recovers 1,2,2,r for m=1 and max(r+2,2r-1,C(r,2)) for m=2. The discarded positive-rank three-term maximum is false already at order nine for m=3; no uniform 3m-1 periodic-dominance threshold is asserted."},
    ]


def build_analysis() -> dict:
    polynomial_audit = path_polynomial_audit()
    merge_audit = polynomial_merge_audit()
    multiblock_audit = multiblock_merge_audit()
    census = [reading_census(n, m) for m, n in CENSUS_SPECS]
    full_replays = [path_formula_replay(m, rank, d, True)
                    for m, rank, d in PATH_FULL_SPECS]
    formula_replays = [path_formula_replay(m, rank, None, False)
                       for m, rank in FORMULA_REPLAY_SPECS]
    table = []
    for m in FORMULA_TABLE_CORE_COUNTS:
        for rank in FORMULA_TABLE_RANKS:
            maximum = exact_rank_maximum(m, rank)
            row = {"core_count": m, "rank": rank, "exact_maximum": maximum,
                   "maximizing_d": list(rank_maximizers(m, rank)),
                   "periodic_value": safe_binomial(rank, m),
                   "old_three_term_value": old_three_term_value(m, rank) if rank else None}
            if m <= 2:
                require(maximum == small_m_law(m, rank), (m, rank, maximum))
            table.append(row)
    selected = selected_examples()
    require(all(row["old_three_term_violation_count"] == 0 for row in census
                if row["core_count"] <= 2), "old formula must hold for m<=2")
    require(all(row["old_three_term_violation_count"] == 0 for row in census
                if row["core_count"] == 3 and row["order"] < 9),
            "order-nine counterexample is not minimal in the complete m=3 census")
    require(any(row["core_count"] == 3 and row["order"] == 9 and
                row["old_three_term_violation_count"] > 0 for row in census),
            "missing order-nine counterexample")
    require(all(row["complete_fiber_enumerated"] for row in full_replays) and
            all(not row["complete_fiber_enumerated"] for row in formula_replays),
            "replay check-level labeling failure")
    return {
        "metadata": {
            "branch": BRANCH, "round": ROUND, "date": DATE,
            "title": "contact external path covers and the exact all-rank multiplicity law",
            "public_base_commit": PUBLIC_BASE_COMMIT,
            "previous_round_commit": PREVIOUS_ROUND_COMMIT,
            "target_file_read": False, "saved_target_compared": False,
            "solver_used": False, "old_formal_witnesses_modified": False,
            "root_readme_modified": False, "main_registry_modified": False,
            "full_repository_tests_run": False, "cloud_operations_performed": False,
            "next_round_started": False,
            "external_two_block_path_cover_theorem_proved": True,
            "left_loop_charge_theorem_proved": True,
            "path_polynomial_merging_theorem_proved": True,
            "all_path_constructions_attain_closed_form": True,
            "contact_m_h_all_rank_maximum_classified": True,
            "rank_zero_terminal_path_law_classified": True,
            "three_term_conjecture_disproved": True,
            "periodic_dominance_threshold_claimed_optimal": False,
            "uniform_three_m_minus_one_threshold_asserted": False,
            "unrestricted_gap_three_m_classified_for_m_at_least_three": False,
            "arbitrary_gap_closed_form_multiplicities_classified": False,
            "natural_area_partner_constructed": False, "original_problem_solved": False,
        },
        "arbitrary_order_theorems": arbitrary_order_theorems(),
        "path_polynomial_definitions": {
            "G_0": [1, 1], "G_1": [0, 2, 1],
            "G_recurrence": "G_d=x(G_{d-1}+G_{d-2}) for d>=2",
            "H_1": [0, 1], "H_recurrence": "H_d=xG_{d-2} for d>=2",
            "positive_rank_formula": "max_{0<=d<=2m}[x^m](1+x)^(r-1)G_d",
            "zero_rank_formula": "max_{1<=d<=2m}[x^m]H_d",
        },
        "brute_path_cover_audit": polynomial_audit,
        "polynomial_merge_audit": merge_audit,
        "multiblock_merge_audit": multiblock_audit,
        "finite_contact_key_census": census,
        "complete_path_fiber_replays": full_replays,
        "extremal_formula_replays": formula_replays,
        "exact_rank_formula_table": table,
        "selected_counterexamples_and_terminal_example": selected,
        "evidence_summary": {
            "census_specs": [[m, n] for m, n in CENSUS_SPECS],
            "census_reading_count": sum(row["reading_count"] for row in census),
            "census_full_inverse_key_count": sum(row["full_inverse_key_count"] for row in census),
            "actual_or_block_or_merged_or_global_bound_violations": 0,
            "complete_inverse_mismatches": 0,
            "complete_path_fiber_replay_count": len(full_replays),
            "complete_path_fiber_replay_spec_count_by_rank": {
                str(rank): sum(row["rank"] == rank for row in full_replays)
                for rank in range(6)},
            "extremal_formula_replay_count": len(formula_replays),
            "highest_replay_rank": max(rank for m, rank in FORMULA_REPLAY_SPECS),
            "high_rank_replays_do_not_enumerate_complete_fibers": True,
            "old_three_term_violation_count": sum(row["old_three_term_violation_count"]
                                                   for row in census),
            "minimal_order_m_three_counterexample_order": 9,
            "finite_audits_are_not_the_arbitrary_m_or_rank_proof": True,
        },
        "scope_boundary": "the exact maximum is for complete fibers intersected with the explicit contact m-H subfamily. It does not classify unrestricted gap-(3m) fibers for m>=3, give arbitrary-gap multiplicity closed forms, construct a natural area partner, or solve the original problem. No optimal periodic-dominance threshold is asserted",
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




# Expose the independently rebuilt Round 009 routines required by Round 010.
# This is a namespace of local functions, not a project import.
path=SimpleNamespace(
    VerificationError=VerificationError,require=require,
    canonical_bytes=canonical_bytes,safe_binomial=safe_binomial,
    contact=contact,g_polynomial=g_polynomial,
    path_cover_value=path_cover_value,
    brute_path_cover_polynomial=brute_path_cover_polynomial,
    exact_rank_maximum=exact_rank_maximum,
    path_formula_replay=path_formula_replay,
    PUBLIC_BASE_COMMIT=PUBLIC_BASE_COMMIT)

ROOT = Path(__file__).resolve().parents[1]
DEFAULT_WITNESS = ROOT / "见证" / "运输" / "branch01-contact-path-periodic-threshold.json"
VerificationError = path.VerificationError
require = path.require
canonical_bytes = path.canonical_bytes
safe_binomial = path.safe_binomial

BRANCH = "01"
ROUND = 10
DATE = "2026-12-11"
PUBLIC_BASE_COMMIT = path.PUBLIC_BASE_COMMIT
PREVIOUS_ROUND_COMMIT = "eea903e987fa11477ab23ef411a85f2045f5059d"
COEFFICIENT_AUDIT_MAX_D = 60
HALF_AUDIT_MAX_D = 80
NORMALIZED_AUDIT_MAX_M = 12
ANALYTIC_AUDIT_MAX_M = 60
FIRST_PERIODIC_AUDIT_MAX_M = 40
THRESHOLD_AUDIT_MAX_M = 60
REDUCED_LAW_AUDIT_MAX_M = 20
BASE_SPECS = (
    (1, 1), (1, 2), (1, 3),
    (2, 4), (2, 5), (2, 6), (2, 7),
    (3, 11),
)
COUNTEREXAMPLE_SPECS = (
    (2, 3, 1, True),
    (3, 9, 2, False),
    (3, 10, 2, False),
)


def fraction_data(value: Fraction) -> list[int]:
    require(type(value) is Fraction, value)
    return [value.numerator, value.denominator]


def path_coefficient(d: int, t: int) -> int:
    """The closed coefficient [x^t]G_d, with zero outside its support."""
    require(type(d) is int and d >= 0 and type(t) is int and t >= 0, (d, t))
    return math.comb(t + 1, 2 * t - d) if 0 <= 2 * t - d <= t + 1 else 0


def closed_form_g_polynomial(d: int) -> tuple[int, ...]:
    require(type(d) is int and d >= 0, d)
    return tuple(path_coefficient(d, t) for t in range(d + 2))


def direct_path_value(core_count: int, rank: int, d: int) -> int:
    """Evaluate the Round 009 formula through the closed path coefficients."""
    path.contact.validate_core_count(core_count)
    require(type(rank) is int and rank >= 1 and
            type(d) is int and 0 <= d <= 2 * core_count,
            (core_count, rank, d))
    if d == 0:
        return safe_binomial(rank, core_count)
    return sum(path_coefficient(d, t) * safe_binomial(rank - 1, core_count - t)
               for t in range(1, min(d + 1, core_count) + 1))


def direct_rank_values(core_count: int, rank: int) -> list[int]:
    require(type(rank) is int and rank >= 1, (core_count, rank))
    return [direct_path_value(core_count, rank, d)
            for d in range(2 * core_count + 1)]


def direct_rank_maximizers(core_count: int, rank: int) -> tuple[int, ...]:
    values = direct_rank_values(core_count, rank)
    maximum = max(values)
    return tuple(d for d, value in enumerate(values) if value == maximum)


def normalized_ratio(core_count: int, rank: int, t: int) -> Fraction:
    """C(r-1,m-t)/C(r-1,m-1) as a falling-factorial product."""
    m = core_count
    require(type(m) is int and m >= 1 and type(rank) is int and rank >= m and
            type(t) is int and 1 <= t <= m, (m, rank, t))
    value = Fraction(1)
    for ell in range(1, t):
        value *= Fraction(m - ell, rank - m + ell)
    return value


def normalized_path_value(core_count: int, rank: int, d: int) -> Fraction:
    """F_{m,d}(r)/C(r-1,m-1), including the periodic value r/m at d=0."""
    m = core_count
    path.contact.validate_core_count(m)
    require(type(rank) is int and rank >= m and type(d) is int and 0 <= d <= 2 * m,
            (m, rank, d))
    if d == 0:
        return Fraction(rank, m)
    return sum((path_coefficient(d, t) * normalized_ratio(m, rank, t)
                for t in range(1, min(d + 1, m) + 1)), Fraction(0))


def half_g_value(d: int) -> Fraction:
    require(type(d) is int and d >= 0, d)
    return sum((path_coefficient(d, t) * Fraction(1, 2 ** t)
                for t in range(d + 2)), Fraction(0))


def dominance_row(core_count: int, rank: int) -> dict:
    m = core_count
    path.contact.validate_core_count(m)
    require(type(rank) is int and rank >= m, (m, rank))
    values = direct_rank_values(m, rank)
    require(values == [path.path_cover_value(m, rank, d) for d in range(2 * m + 1)],
            (m, rank, "closed coefficient evaluation mismatch"))
    periodic = values[0]
    nonperiodic = max(values[1:])
    maximizers = [d for d in range(1, 2 * m + 1) if values[d] == nonperiodic]
    denominator = math.comb(rank - 1, m - 1)
    return {
        "core_count": m, "rank": rank,
        "periodic_value": periodic,
        "maximum_nonperiodic_value": nonperiodic,
        "nonperiodic_maximizing_d": maximizers,
        "periodic_dominates": periodic >= nonperiodic,
        "periodic_strictly_dominates": periodic > nonperiodic,
        "periodic_normalized": fraction_data(Fraction(rank, m)),
        "maximum_nonperiodic_normalized": fraction_data(Fraction(nonperiodic, denominator)),
        "all_closed_form_values_match_round009": True,
    }


def coefficient_audit() -> dict:
    checks = 0
    brute_checks = 0
    for d in range(COEFFICIENT_AUDIT_MAX_D + 1):
        closed = closed_form_g_polynomial(d)
        require(closed == path.g_polynomial(d), (d, closed, path.g_polynomial(d)))
        checks += len(closed)
        if 1 <= d <= 9:
            require(closed == path.brute_path_cover_polynomial(d), (d, "brute cover"))
            brute_checks += 1 << (d + 1)
    return {
        "maximum_d": COEFFICIENT_AUDIT_MAX_D,
        "closed_coefficients_checked": checks,
        "brute_cover_d_maximum": 9,
        "brute_cover_subsets_checked": brute_checks,
        "closed_formula": "N_{d,t}=C(t+1,2t-d)",
        "violations": 0,
        "finite_audit_not_the_pascal_induction_proof": True,
    }


def half_evaluation_audit() -> dict:
    maximum = Fraction(0)
    maximum_d = []
    recurrence_checks = 0
    for d in range(1, HALF_AUDIT_MAX_D + 1):
        value = half_g_value(d)
        require(value <= Fraction(11, 8), (d, value))
        if d >= 2:
            require(value == (half_g_value(d - 1) + half_g_value(d - 2)) / 2,
                    (d, value, "half recurrence"))
            recurrence_checks += 1
        if value > maximum:
            maximum = value
            maximum_d = [d]
        elif value == maximum:
            maximum_d.append(d)
    require(maximum == Fraction(11, 8) and maximum_d == [2], (maximum, maximum_d))
    return {
        "maximum_d": HALF_AUDIT_MAX_D,
        "G_1_at_half": fraction_data(half_g_value(1)),
        "G_2_at_half": fraction_data(half_g_value(2)),
        "maximum_G_at_half": fraction_data(maximum),
        "maximizing_d": maximum_d,
        "two_G_uniform_bound": [11, 4],
        "recurrence_checks": recurrence_checks,
        "violations": 0,
        "induction_statement": "a_1=5/4, a_2=11/8, a_d=(a_{d-1}+a_{d-2})/2 implies a_d<=11/8",
    }


def normalized_comparison_audit() -> dict:
    value_checks = ratio_checks = monotonicity_checks = 0
    for m in range(1, NORMALIZED_AUDIT_MAX_M + 1):
        for rank in range(m, 3 * m + 1):
            denominator = math.comb(rank - 1, m - 1)
            for d in range(2 * m + 1):
                normalized = normalized_path_value(m, rank, d)
                require(normalized * denominator == direct_path_value(m, rank, d),
                        (m, rank, d, normalized))
                value_checks += 1
                if d and rank < 3 * m:
                    require(normalized_path_value(m, rank + 1, d) <= normalized,
                            (m, rank, d, "normalized monotonicity"))
                    monotonicity_checks += 1
            for t in range(1, m + 1):
                direct = Fraction(math.comb(rank - 1, m - t), denominator)
                require(normalized_ratio(m, rank, t) == direct, (m, rank, t))
                ratio_checks += 1
    return {
        "maximum_core_count": NORMALIZED_AUDIT_MAX_M,
        "normalized_value_checks": value_checks,
        "falling_factorial_ratio_checks": ratio_checks,
        "nonperiodic_monotonicity_checks": monotonicity_checks,
        "violations": 0,
        "finite_audit_not_the_arbitrary_m_product_proof": True,
    }


def analytic_certificate(core_count: int, offset: int) -> dict:
    """The arbitrary-m half-evaluation certificate at r=3m-offset."""
    m = core_count
    require(type(m) is int and type(offset) is int and 1 <= offset <= 3 and m >= 4 * offset,
            (m, offset))
    rank = 3 * m - offset
    for ell in range(1, m + 1):
        require(2 * (m - ell) <= 2 * m - offset + ell,
                (m, offset, ell, "half-factor inequality"))
    maximum = Fraction(0)
    maximizers = []
    for d in range(1, 2 * m + 1):
        value = normalized_path_value(m, rank, d)
        require(value <= Fraction(11, 4), (m, offset, d, value))
        if value > maximum:
            maximum = value
            maximizers = [d]
        elif value == maximum:
            maximizers.append(d)
    require(maximum <= Fraction(11, 4) <= Fraction(rank, m),
            (m, offset, maximum, Fraction(rank, m)))
    row = dominance_row(m, rank)
    require(row["periodic_dominates"], (m, offset, row))
    return {
        "core_count": m, "offset": offset, "rank": rank,
        "proof_kind": "arbitrary_m_half_evaluation",
        "factor_inequality": "2(m-ell)<=2m-offset+ell for 1<=ell<=m",
        "nonperiodic_normalized_upper_bound": [11, 4],
        "periodic_normalized": [rank, m],
        "actual_maximum_nonperiodic_normalized": fraction_data(maximum),
        "actual_nonperiodic_maximizing_d": maximizers,
        "periodic_value": row["periodic_value"],
        "maximum_nonperiodic_value": row["maximum_nonperiodic_value"],
        "periodic_dominates": True,
    }


def analytic_audit() -> dict:
    rows = []
    path_checks = 0
    for offset in range(1, 4):
        for m in range(4 * offset, ANALYTIC_AUDIT_MAX_M + 1):
            rows.append(analytic_certificate(m, offset))
            path_checks += 2 * m
    return {
        "maximum_core_count": ANALYTIC_AUDIT_MAX_M,
        "offsets": [1, 2, 3],
        "certificates": rows,
        "certificate_count": len(rows),
        "nonperiodic_path_checks": path_checks,
        "violations": 0,
        "these_finite_rows_replay_but_do_not_replace_the_arbitrary_m_inequalities": True,
    }


def exact_base_rows() -> list[dict]:
    rows = []
    for offset, m in BASE_SPECS:
        rank = 3 * m - offset
        row = dominance_row(m, rank)
        require(row["periodic_dominates"], (offset, m, row))
        row.update({"offset": offset, "proof_kind": "exact_base_identity"})
        rows.append(row)
    require(not rows[0]["periodic_strictly_dominates"], "m=1 threshold is a tie")
    require(all(row["periodic_strictly_dominates"] for row in rows[1:]), rows)
    return rows


def proved_periodic_threshold(core_count: int) -> int:
    """The strongest of the three uniform thresholds proved in this round."""
    m = core_count
    path.contact.validate_core_count(m)
    offset = 3 if m >= 11 else 2 if m >= 4 else 1
    return 3 * m - offset


def threshold_proof_kind(core_count: int) -> str:
    m = core_count
    offset = 3 * m - proved_periodic_threshold(m)
    return "arbitrary_m_half_evaluation" if m >= 4 * offset else "exact_base_identity"


def threshold_certificate(core_count: int) -> dict:
    m = core_count
    rank = proved_periodic_threshold(m)
    offset = 3 * m - rank
    if m >= 4 * offset:
        return analytic_certificate(m, offset)
    require((offset, m) in BASE_SPECS, (m, offset, "missing exact base"))
    row = dominance_row(m, rank)
    require(row["periodic_dominates"], (m, offset, row))
    row.update({"offset": offset, "proof_kind": "exact_base_identity"})
    return row


def threshold_audit() -> dict:
    rows = [threshold_certificate(m) for m in range(1, THRESHOLD_AUDIT_MAX_M + 1)]
    later_rows = []
    for m in range(1, THRESHOLD_AUDIT_MAX_M + 1):
        rank = proved_periodic_threshold(m)
        later = dominance_row(m, rank + 1)
        require(later["periodic_strictly_dominates"], (m, rank + 1, later))
        later_rows.append(later)
    return {
        "maximum_core_count": THRESHOLD_AUDIT_MAX_M,
        "threshold_rows": rows,
        "one_rank_later_strict_count": len(later_rows),
        "violations": 0,
        "upward_closure_is_the_general_product_proof_not_these_rows": True,
    }


def reduced_exact_rank_maximum(core_count: int, rank: int) -> int:
    m = core_count
    path.contact.validate_core_count(m)
    require(type(rank) is int and rank >= 0, (m, rank))
    if rank and rank >= proved_periodic_threshold(m):
        return math.comb(rank, m)
    return path.exact_rank_maximum(m, rank)


def reduced_law_audit() -> dict:
    checks = periodic_checks = 0
    for m in range(1, REDUCED_LAW_AUDIT_MAX_M + 1):
        threshold = proved_periodic_threshold(m)
        for rank in range(3 * m + 5):
            reduced = reduced_exact_rank_maximum(m, rank)
            require(reduced == path.exact_rank_maximum(m, rank), (m, rank, reduced))
            checks += 1
            if rank >= threshold:
                require(reduced == math.comb(rank, m), (m, rank, reduced))
                periodic_checks += 1
    return {
        "maximum_core_count": REDUCED_LAW_AUDIT_MAX_M,
        "all_rank_values_checked": checks,
        "periodic_values_checked": periodic_checks,
        "violations": 0,
        "rank_zero_remains_the_round009_H_formula": True,
    }


def first_periodic_table() -> list[dict]:
    """Finite exact first-positive-periodic ranks; not an arbitrary-m formula."""
    rows = []
    for m in range(1, FIRST_PERIODIC_AUDIT_MAX_M + 1):
        first = None
        for rank in range(m, 3 * m):
            if dominance_row(m, rank)["periodic_dominates"]:
                first = rank
                break
        require(first is not None and first <= proved_periodic_threshold(m), (m, first))
        previous = dominance_row(m, first - 1) if first > m else None
        require(previous is None or not previous["periodic_dominates"], (m, first, previous))
        rows.append({
            "core_count": m, "first_periodic_rank_at_least_m": first,
            "three_m_minus_first": 3 * m - first,
            "previous_nonperiodic_maximizing_d": (
                previous["nonperiodic_maximizing_d"] if previous else None),
            "previous_periodic_value": previous["periodic_value"] if previous else None,
            "previous_maximum_nonperiodic_value": (
                previous["maximum_nonperiodic_value"] if previous else None),
            "proved_uniform_threshold": proved_periodic_threshold(m),
            "uniform_threshold_is_pointwise_optimal": first == proved_periodic_threshold(m),
        })
    return rows


def counterexample_rows() -> list[dict]:
    rows = []
    for offset, m, d, enumerate_fiber in COUNTEREXAMPLE_SPECS:
        rank = 3 * m - offset
        row = dominance_row(m, rank)
        require(row["maximum_nonperiodic_value"] > row["periodic_value"] and
                d in row["nonperiodic_maximizing_d"], (offset, m, d, row))
        replay = path.path_formula_replay(m, rank, d, enumerate_fiber)
        require(replay["is_maximizing_d"] and
                replay["complete_fiber_enumerated"] == enumerate_fiber,
                (offset, m, d, replay))
        rows.append({
            "offset": offset, "core_count": m, "rank": rank, "path_d": d,
            "periodic_value": row["periodic_value"],
            "actual_nonperiodic_path_value": direct_path_value(m, rank, d),
            "strict_excess": direct_path_value(m, rank, d) - row["periodic_value"],
            "complete_fiber_enumerated": enumerate_fiber,
            "representative_replay": replay,
        })
    return rows


def threshold_replays() -> list[dict]:
    rows = []
    for m in range(1, 13):
        rank = proved_periodic_threshold(m)
        replay = path.path_formula_replay(m, rank, 0, False)
        require(replay["is_maximizing_d"] and replay["path_cover_value"] == math.comb(rank, m),
                (m, rank, replay))
        rows.append(replay)
    return rows


def arbitrary_order_theorems() -> list[dict]:
    return [
        {"id": "B01-T050", "name": "closed path coefficients and normalized upward closure",
         "statement": "For G_d(x)=sum_t N_{d,t}x^t, N_{d,t}=C(t+1,2t-d), proved by Pascal's rule and the G recurrence. For r>=m and d>=1, F_{m,d}(r)/C(r-1,m-1) is the N-weighted sum of products_{ell=1}^{t-1}(m-ell)/(r-m+ell), while F_{m,0}(r)/C(r-1,m-1)=r/m. Every nonperiodic normalized value is nonincreasing in r and the periodic one strictly increases; hence periodic dominance at one r>=m implies strict dominance at every later rank."},
        {"id": "B01-T051", "name": "half-evaluation bound and arbitrary-m analytic certificate",
         "statement": "For d>=1, G_1(1/2)=5/4, G_2(1/2)=11/8 and G_d(1/2)=(G_{d-1}(1/2)+G_{d-2}(1/2))/2, so 2G_d(1/2)<=11/4. If 1<=j<=3, r=3m-j and m>=4j, every factor in the normalized product is at most 1/2. Therefore every d>=1 has normalized value at most 11/4<=r/m, and d=0 dominates at r and strictly thereafter."},
        {"id": "B01-T052", "name": "three uniform periodic thresholds and the reduced exact law",
         "statement": "The exact contact-subfamily maximum M_m^CH(r) is C(r,m) whenever r>=3m-1 for all m>=1; whenever r>=3m-2 for m>=4; and whenever r>=3m-3 for m>=11. The first assertion uses exact bases m=1,2,3 and the analytic certificate for m>=4; the second uses exact bases m=4,5,6,7 and analysis for m>=8; the third uses the exact base m=11 and analysis for m>=12. Below these thresholds the Round 009 finite maximum remains exact, and rank zero is unchanged."},
        {"id": "B01-T053", "name": "optimal uniform starts for the first three offsets",
         "statement": "Among statements 'for every m>=m0, d=0 dominates at r=3m-j', the least possible starts for j=1,2,3 are m0=1,4,11 respectively. The exact path fibers at (j,m,r,d)=(2,3,7,1) and (3,10,27,2) have sizes 36>35 and 8469175>8436285, excluding smaller uniform starts; the j=1 domain begins at m=1. These are optimal uniform-start statements for the three displayed offsets, not a claim that the proved threshold is pointwise optimal for every individual m."},
    ]


def build_analysis() -> dict:
    coefficients = coefficient_audit()
    half = half_evaluation_audit()
    normalized = normalized_comparison_audit()
    analytic = analytic_audit()
    bases = exact_base_rows()
    thresholds = threshold_audit()
    reduced = reduced_law_audit()
    first = first_periodic_table()
    counterexamples = counterexample_rows()
    replays = threshold_replays()
    require(all(row["periodic_dominates"] for row in bases), bases)
    require(counterexamples[0]["actual_nonperiodic_path_value"] == 36 and
            counterexamples[0]["periodic_value"] == 35 and
            counterexamples[0]["complete_fiber_enumerated"], counterexamples[0])
    require(counterexamples[-1]["actual_nonperiodic_path_value"] == 8469175 and
            counterexamples[-1]["periodic_value"] == 8436285 and
            not counterexamples[-1]["complete_fiber_enumerated"], counterexamples[-1])
    return {
        "metadata": {
            "branch": BRANCH, "round": ROUND, "date": DATE,
            "title": "contact path normalized comparison and uniform periodic thresholds",
            "public_base_commit": PUBLIC_BASE_COMMIT,
            "previous_round_commit": PREVIOUS_ROUND_COMMIT,
            "target_file_read": False, "saved_target_compared": False,
            "solver_used": False, "old_formal_witnesses_modified": False,
            "root_readme_modified": False, "main_registry_modified": False,
            "full_repository_tests_run": False, "cloud_operations_performed": False,
            "next_round_started": False,
            "closed_path_coefficient_formula_proved": True,
            "normalized_periodic_upward_closure_proved": True,
            "half_evaluation_bound_proved": True,
            "uniform_three_m_minus_one_threshold_proved": True,
            "uniform_three_m_minus_two_threshold_for_m_at_least_four_proved": True,
            "uniform_three_m_minus_three_threshold_for_m_at_least_eleven_proved": True,
            "first_three_uniform_offset_starts_optimal": True,
            "pointwise_optimal_threshold_for_every_m_claimed": False,
            "unrestricted_gap_three_m_classified_for_m_at_least_three": False,
            "arbitrary_gap_closed_form_multiplicities_classified": False,
            "natural_area_partner_constructed": False, "original_problem_solved": False,
        },
        "arbitrary_order_theorems": arbitrary_order_theorems(),
        "definitions": {
            "F": "F_{m,d}(r)=[x^m](1+x)^(r-1)G_d(x), r>=1",
            "N": "N_{d,t}=C(t+1,2t-d)",
            "normalized_denominator": "C(r-1,m-1), r>=m",
            "normalized_ratio": "product_{ell=1}^{t-1}(m-ell)/(r-m+ell)",
            "periodic_normalized": "r/m",
            "half_bound": "2G_d(1/2)<=11/4 for d>=1",
            "proved_threshold": "3m-1 if 1<=m<=3; 3m-2 if 4<=m<=10; 3m-3 if m>=11",
        },
        "closed_coefficient_audit": coefficients,
        "half_evaluation_audit": half,
        "normalized_comparison_audit": normalized,
        "analytic_threshold_audit": analytic,
        "exact_base_rows": bases,
        "uniform_threshold_audit": thresholds,
        "reduced_exact_law_audit": reduced,
        "finite_first_periodic_table": first,
        "uniform_start_counterexamples": counterexamples,
        "threshold_actual_word_replays": replays,
        "evidence_summary": {
            "closed_coefficient_maximum_d": COEFFICIENT_AUDIT_MAX_D,
            "half_evaluation_maximum_d": HALF_AUDIT_MAX_D,
            "normalized_comparison_maximum_m": NORMALIZED_AUDIT_MAX_M,
            "analytic_certificate_maximum_m": ANALYTIC_AUDIT_MAX_M,
            "analytic_certificate_count": analytic["certificate_count"],
            "exact_base_count": len(bases),
            "uniform_threshold_maximum_m": THRESHOLD_AUDIT_MAX_M,
            "one_rank_later_strict_count": thresholds["one_rank_later_strict_count"],
            "reduced_law_maximum_m": REDUCED_LAW_AUDIT_MAX_M,
            "reduced_law_values_checked": reduced["all_rank_values_checked"],
            "finite_first_periodic_maximum_m": FIRST_PERIODIC_AUDIT_MAX_M,
            "counterexample_count": len(counterexamples),
            "small_counterexample_complete_fiber_enumerated": True,
            "large_counterexamples_do_not_enumerate_complete_fibers": True,
            "actual_threshold_word_replay_count": len(replays),
            "finite_audits_are_not_the_arbitrary_m_or_rank_proof": True,
        },
        "scope_boundary": "The periodic thresholds and reduced maximum concern complete fibers of the contact m-H subfamily only. They do not classify unrestricted gap-(3m) fibers for m>=3, arbitrary-gap multiplicities, arbitrary R-systems, a natural area partner, or the original problem. The starts 1,4,11 are optimal only for uniform statements at offsets 1,2,3; no pointwise-optimal threshold formula for every m is asserted.",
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
