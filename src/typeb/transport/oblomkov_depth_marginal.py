#!/usr/bin/env python3
"""Round 224: Oblomkov U-marginal, depth strata, and exact failed interfaces.

The general marginal equality remains unproved.  Arbitrary-order statements in
this module are the depth/rotation identities and the target q-ballot
recurrence.  Complete enumerations through orders ten and seven are finite
evidence only.  No saved q,t target is read and no solver is used.
"""
from __future__ import annotations

import argparse
import collections
import hashlib
import itertools
import json
from pathlib import Path
import sys

from typeb.core import research
from typeb.core import valley_components as vc
from typeb.core import zeta_maps
from typeb.transport import oblomkov_astb_interface as ob

ROOT = Path(__file__).resolve().parents[3]
DEFAULT_WITNESS = ROOT / "见证" / "运输" / "oblomkov-depth-marginal.json"
ROUND = 224
SECTION = 230
MARGINAL_ORDERS = tuple(range(1, 11))
DEPTH_ORDERS = tuple(range(1, 8))
ROTATION_ORDERS = tuple(range(1, 9))
RECURRENCE_ORDERS = tuple(range(2, 31))
Counter = collections.Counter


class VerificationError(ValueError):
    """A depth, marginal, recurrence, interface, or witness check failed."""


def require(condition: bool, message: object) -> None:
    if not condition:
        raise VerificationError(message)


def canonical_bytes(payload: object) -> bytes:
    return (json.dumps(payload, ensure_ascii=False, sort_keys=True, indent=2) + "\n").encode()


def counter_rows(counter: collections.Counter) -> list[list[int]]:
    return [(list(key) if isinstance(key, tuple) else [key]) + [counter[key]]
            for key in sorted(counter)]


def rows_counter(rows: list[list[int]]) -> collections.Counter:
    return collections.Counter({tuple(row[:-1]): row[-1] for row in rows})


def shift_counter(counter: collections.Counter, amount: int) -> collections.Counter:
    return collections.Counter({
        ((key[0] + amount,) if isinstance(key, tuple) else key + amount): value
        for key, value in counter.items()
    })


def digest_rows(rows: object) -> str:
    return hashlib.sha256(canonical_bytes(rows)).hexdigest()


def balanced_words(n: int) -> list[str]:
    require(type(n) is int and n >= 1, n)
    words = []
    for north in itertools.combinations(range(2 * n), n):
        chosen = set(north)
        words.append("".join("1" if i in chosen else "0" for i in range(2 * n)))
    return sorted(words, key=lambda word: tuple(0 if bit == "1" else 1 for bit in word))


def to_ne(word: str) -> str:
    return word.translate(str.maketrans("01", "EN"))


def to_binary(word: str) -> str:
    return word.translate(str.maketrans("NE", "10"))


def heights(word: str) -> tuple[int, ...]:
    result = [0]
    for bit in word:
        result.append(result[-1] + (1 if bit == "1" else -1))
    return tuple(result)


def depth(word: str) -> int:
    ob.validate_balanced_word(word)
    return -min(heights(word))


def left_rotation(word: str) -> str:
    ob.validate_balanced_word(word)
    return word[1:] + word[:1]


def b_values(word: str) -> tuple[int, ...]:
    return tuple(ob.statistics(word)["heights_b"])


def tunnel_unmatched(word: str) -> tuple[set[int], set[int]]:
    """Match U/D tunnels by height and return unmatched D/U positions."""
    ob.validate_balanced_word(word)
    stacks: dict[int, list[int]] = collections.defaultdict(list)
    matched: set[int] = set()
    unmatched_d: set[int] = set()
    height = 0
    for i, bit in enumerate(word):
        if bit == "1":
            stacks[height].append(i)
            height += 1
        else:
            height -= 1
            if stacks[height]:
                opening = stacks[height].pop()
                matched.add(opening)
                matched.add(i)
            else:
                unmatched_d.add(i)
    unmatched_u = {i for i, bit in enumerate(word) if bit == "1" and i not in matched}
    require(len(unmatched_d) == len(unmatched_u) == depth(word), word)
    return unmatched_d, unmatched_u


def rotation_certificate(word: str) -> dict:
    """Replay the arbitrary-order b, depth, and U left-rotation formulas."""
    n = ob.validate_balanced_word(word)
    image = left_rotation(word)
    b = b_values(word)
    new_b = b_values(image)
    if word[0] == "0":
        expected_b = tuple(value + 1 for value in b)
        delta_u = -2 * sum(value < 0 for value in b) - sum(value == 0 for value in b)
        expected_depth = depth(word) - 1
    else:
        expected_b = tuple(value - 1 for value in b[1:]) + (0,)
        rest = b[1:]
        delta_u = (1 + 2 * sum(value < 0 for value in rest)
                   + sum(value in (0, 1, 2) for value in rest))
        expected_depth = depth(word) + 1
    actual_delta = ob.statistics(image)["U"] - ob.statistics(word)["U"]
    require(new_b == expected_b, (word, new_b, expected_b))
    require(actual_delta == delta_u, (word, actual_delta, delta_u))
    require(depth(image) == expected_depth, (word, depth(image), expected_depth))
    require((depth(word) == 0) == all(value >= 1 for value in b), word)
    require((depth(word) == n) == (word == "0" * n + "1" * n), word)
    unmatched_d, unmatched_u = tunnel_unmatched(word)
    return {
        "word": word, "rotation": image, "depth": depth(word),
        "rotated_depth": depth(image), "U_delta": actual_delta,
        "unmatched_D_equals_depth": len(unmatched_d) == depth(word),
        "unmatched_U_equals_depth": len(unmatched_u) == depth(word),
    }


def xi_image(word: str) -> str:
    """Folklore tunnel bijection from a grand path to a ballot prefix."""
    unmatched_d, _ = tunnel_unmatched(word)
    return "".join("1" if bit == "1" or i in unmatched_d else "0"
                   for i, bit in enumerate(word))


def nelson_image(word: str) -> str:
    """Nelson's leftmost-minimum rotation/reflection bijection."""
    ob.validate_balanced_word(word)
    h = heights(word)
    cut = h.index(min(h))
    reflected = "".join("0" if bit == "1" else "1" for bit in reversed(word[:cut]))
    return word[cut:] + reflected


def primitive_block_reflection(word: str) -> str:
    """Rejected candidate: complement each negative zero-return block."""
    ob.validate_balanced_word(word)
    output = []
    height = 0
    block = []
    for bit in word:
        block.append(bit)
        height += 1 if bit == "1" else -1
        if height == 0:
            if block[0] == "0":
                block = ["1" if bit == "0" else "0" for bit in block]
            output.extend(block)
            block = []
    require(not block, word)
    return "".join(output)


def fixed_interface_counterexamples() -> dict:
    records = {}
    word = "1001"
    image = zeta_maps.zeta_c(to_ne(word))
    records["zeta_C"] = {
        "order": 2, "word": word, "U": ob.statistics(word)["U"],
        "image_binary": to_binary(image), "image_area": research.area(image),
    }
    word = "100101"
    image = zeta_maps.zeta_b(to_ne(word))
    records["zeta_B"] = {
        "order": 3, "word": word, "U": ob.statistics(word)["U"],
        "image_binary": to_binary(image), "image_area": research.area(image),
    }
    word = "1001"
    for name, mapping in (("tunnel_xi", xi_image), ("Nelson_nu", nelson_image)):
        image = mapping(word)
        records[name] = {
            "order": 2, "word": word, "U": ob.statistics(word)["U"],
            "image_binary": image, "image_area": research.area(to_ne(image)),
        }
    for name, row in records.items():
        require(row["U"] != row["image_area"], (name, row))
    word = "01"
    reflected = primitive_block_reflection(word)
    records["negative_block_reflection"] = {
        "order": 1, "word": word, "U": ob.statistics(word)["U"],
        "image_binary": reflected, "image_area": research.area(to_ne(reflected)),
        "order_two_distinct_images": len({primitive_block_reflection(w) for w in balanced_words(2)}),
        "order_three_distinct_images": len({primitive_block_reflection(w) for w in balanced_words(3)}),
    }
    require(records["negative_block_reflection"]["U"] == 1, records)
    require(records["negative_block_reflection"]["image_area"] == 0, records)
    require(records["negative_block_reflection"]["order_two_distinct_images"] == 2, records)
    require(records["negative_block_reflection"]["order_three_distinct_images"] == 5, records)
    u = "1100"
    word = "0" + u + "1"
    records["zero_u_one_recursion"] = {
        "order": 3, "u": u, "word": word, "U_u": ob.statistics(u)["U"],
        "U_word": ob.statistics(word)["U"], "claimed_increment": 2 * 2 + 1,
        "actual_increment": ob.statistics(word)["U"] - ob.statistics(u)["U"],
    }
    require(records["zero_u_one_recursion"]["actual_increment"] == 4, records)
    return records


def depth_target_distribution(n: int, r: int) -> collections.Counter:
    """Correct q-ballot area polynomial on the endpoint/depth stratum r."""
    require(type(n) is int and n >= 1 and type(r) is int and 0 <= r <= n, (n, r))
    e = n - r
    shift = vc.component_r(n, e)
    coefficients = vc.ballot_inv_coefficients(n + r, e)
    return collections.Counter({i - shift: coefficient
                                for i, coefficient in enumerate(coefficients) if coefficient})


def actual_depth_distribution(n: int, r: int) -> collections.Counter:
    return collections.Counter(
        (ob.statistics(word)["U"],) for word in balanced_words(n) if depth(word) == r
    )


def depth_census(n: int) -> dict:
    layers = []
    for r in range(n + 1):
        actual = actual_depth_distribution(n, r)
        target = collections.Counter({(key,): value
                                      for key, value in depth_target_distribution(n, r).items()})
        require(actual == target, (n, r, actual, target))
        layers.append({
            "depth": r, "words": sum(actual.values()),
            "U_marginal": counter_rows(actual),
            "qballot_area_marginal": counter_rows(target),
            "equal": True,
        })
    return {"order": n, "layers": layers,
            "all_depth_layers_match_qballot_area": True}


def target_two_step_recurrence(n: int, r: int) -> dict:
    """q-ballot target recurrence, valid for every n>=2 and 1<=r<=n."""
    require(type(n) is int and n >= 2 and type(r) is int and 1 <= r <= n, (n, r))
    lhs = depth_target_distribution(n, r)
    rhs = collections.Counter()
    used = []
    if 0 <= r - 1 <= n - 1:
        rhs.update(shift_counter(depth_target_distribution(n - 1, r - 1), 2 * r - 1))
        used.append("down")
    if r <= n - 1:
        same = depth_target_distribution(n - 1, r)
        rhs.update(shift_counter(same, 2 * r - 1))
        rhs.update(shift_counter(same, 2 * r))
        used.append("same")
    if r + 1 <= n - 1:
        rhs.update(shift_counter(depth_target_distribution(n - 1, r + 1), 2 * r))
        used.append("up")
    require(lhs == rhs, (n, r, lhs, rhs))
    return {
        "order": n, "depth": r, "branches": used,
        "shifts": {"down": 2 * r - 1, "same": [2 * r - 1, 2 * r], "up": 2 * r},
        "coefficient_sum": sum(lhs.values()),
        "minimum_exponent": min(lhs), "maximum_exponent": max(lhs),
    }


def u_two_step_recurrence_replay(n: int, r: int) -> dict:
    """Finite replay on actual U strata; not an arbitrary-order proof."""
    lhs = actual_depth_distribution(n, r)
    rhs = collections.Counter()
    if 0 <= r - 1 <= n - 1:
        rhs.update(shift_counter(actual_depth_distribution(n - 1, r - 1), 2 * r - 1))
    if r <= n - 1:
        same = actual_depth_distribution(n - 1, r)
        rhs.update(shift_counter(same, 2 * r - 1))
        rhs.update(shift_counter(same, 2 * r))
    if r + 1 <= n - 1:
        rhs.update(shift_counter(actual_depth_distribution(n - 1, r + 1), 2 * r))
    require(lhs == rhs, (n, r))
    return {"order": n, "depth": r, "matches": True}


def marginal_census(n: int) -> dict:
    paths = research.enumerate_paths(n)
    area = collections.Counter((research.area(path),) for path in paths)
    u = collections.Counter()
    v = collections.Counter()
    for word in balanced_words(n):
        stat = ob.statistics(word)
        u[stat["U"],] += 1
        v[stat["V"],] += 1
    require(area == u == v, n)
    return {
        "order": n, "paths": len(paths), "balanced_words": len(paths),
        "area_marginal": counter_rows(area), "U_marginal": counter_rows(u),
        "V_marginal": counter_rows(v), "all_three_equal": True,
        "maximum_exponent": max(key[0] for key in area),
    }


def build_analysis() -> dict:
    marginals = [marginal_census(n) for n in MARGINAL_ORDERS]
    depths = [depth_census(n) for n in DEPTH_ORDERS]
    rotation_checks = sum(len(balanced_words(n)) for n in ROTATION_ORDERS)
    for n in ROTATION_ORDERS:
        for word in balanced_words(n):
            rotation_certificate(word)
    target_replays = [target_two_step_recurrence(n, r)
                      for n in RECURRENCE_ORDERS for r in range(1, n + 1)]
    u_replays = [u_two_step_recurrence_replay(n, r)
                 for n in range(2, 8) for r in range(1, n + 1)]
    return {
        "metadata": {
            "witness_kind": "oblomkov-depth-marginal-round224-v1",
            "round": ROUND, "section": SECTION, "date": "2026-12-10",
            "title": "Oblomkov U marginal by depth: exact structure and proof obligations",
            "published_sources": [
                "Alexei Oblomkov, arXiv:2609.11691v3, Section 10",
                "Lingxi Lu, Type-B q,t-Catalan numbers and binomial, Proposition 1.18",
                "Sergi Elizalde, arXiv:1406.1709, Introduction (classical bridge/ballot bijections)",
                "Sulzgruber-Thiel, arXiv:1609.03128, type B/C zeta maps",
            ],
            "construction_reads_target_coefficients": False,
            "target_file_read": False, "saved_target_compared": False,
            "solver_used": False, "old_formal_witnesses_modified": False,
            "github_uploaded": False, "update_package_created": False,
            "full_repository_tests_run": False, "next_round_started": False,
            "natural_area_partner_constructed": False, "original_problem_solved": False,
            "general_marginal_theorem_proved": False,
        },
        "arbitrary_order_structure": {
            "depth_definition": "r(w)=-min_i h_i(w)",
            "unmatched_D_identity": "the tunnel-unmatched D count equals depth",
            "depth_zero": "r=0 exactly on ordinary Dyck words",
            "depth_n": "r=n exactly on 0^n 1^n",
            "left_rotation_depth": "r(Lw)=r(w)+1 if w_1=1 and r(w)-1 if w_1=0",
            "left_rotation_b_if_zero": "b(Lw)=(b_i+1)",
            "left_rotation_b_if_one": "b(Lw)=(b_2-1,...,b_n-1,0)",
            "U_rotation_formulas_proved_in_text": True,
            "target_qballot_recurrence_proved_in_text": True,
            "U_recurrence_proved": False,
            "conditional_reduction": "If the actual U strata satisfy the displayed two-step recurrence for every n,r, then every depth layer, and hence the total U marginal, equals the Type-B area marginal.",
        },
        "finite_marginal_censuses": marginals,
        "finite_depth_censuses": depths,
        "finite_target_recurrence_replays": target_replays,
        "finite_U_recurrence_replays": u_replays,
        "fixed_interface_counterexamples": fixed_interface_counterexamples(),
        "evidence_summary": {
            "marginal_orders": list(MARGINAL_ORDERS),
            "paths_or_words_per_order": sum(row["paths"] for row in marginals),
            "marginal_total_objects_including_all_three_sides": 3 * sum(row["paths"] for row in marginals),
            "depth_orders": list(DEPTH_ORDERS),
            "depth_layer_count": sum(len(row["layers"]) for row in depths),
            "depth_words_checked": sum(sum(layer["words"] for layer in row["layers"]) for row in depths),
            "rotation_identity_orders": list(ROTATION_ORDERS),
            "rotation_identity_checks": rotation_checks,
            "target_recurrence_order_range": [2, 30],
            "target_recurrence_replay_count": len(target_replays),
            "target_recurrence_replays_sha256": digest_rows(target_replays),
            "U_recurrence_replay_order_range": [2, 7],
            "U_recurrence_replay_count": len(u_replays),
            "finite_computation_is_not_general_proof": True,
            "marginal_remains_unresolved_for_general_n": True,
        },
        "scope_boundary": "No arbitrary-order U=area marginal, no natural area partner, no second exponent, and no complete target decomposition is claimed. Fixed zeta, tunnel, Nelson, block-reflection, and 0u1v candidates are rejected only in their explicitly tested forms.",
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
    require(result == build_analysis(), (str(path), "content mismatch"))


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
