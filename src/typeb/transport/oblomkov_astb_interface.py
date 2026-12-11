#!/usr/bin/env python3
"""Round 223: Oblomkov's m=1 statistics through the fixed AST_B interface.

The external path statistics and the published AST_B bijection are reproduced,
not claimed as new.  The new conclusion is a fixed-interface obstruction:
area is neither U nor V pointwise on the full-path endpoints, and the two
possible joint distributions already fail in finite exact censuses.  A separate
arbitrary-order zero-path argument also excludes one orientation.  No saved
q,t target is read and no solver is used.
"""
from __future__ import annotations

import argparse
import collections
import hashlib
import json
import math
from pathlib import Path
import sys

from typeb.core import research
from typeb.transport import astb_balanced_area as astb

ROOT = Path(__file__).resolve().parents[3]
DEFAULT_WITNESS = ROOT / "见证" / "运输" / "oblomkov-astb-interface.json"
ROUND = 223
SECTION = 229
CENSUS_ORDERS = tuple(range(1, 9))
ENDPOINT_ORDERS = tuple(range(1, 26)) + (50, 1000)


class VerificationError(ValueError):
    """An Oblomkov, AST_B, interface, or saved-witness check failed."""


def require(condition: bool, message: object) -> None:
    if not condition:
        raise VerificationError(message)


def canonical_bytes(payload: object) -> bytes:
    return (json.dumps(payload, ensure_ascii=False, sort_keys=True, indent=2) + "\n").encode()


def validate_order(n: int) -> None:
    require(type(n) is int and n >= 1, n)


def validate_balanced_word(word: str) -> int:
    require(type(word) is str and len(word) >= 2 and len(word) % 2 == 0, word)
    require(set(word) <= {"0", "1"}, word)
    n = len(word) // 2
    require(word.count("1") == n and word.count("0") == n, word)
    return n


def statistics(word: str) -> dict:
    """Oblomkov (120)--(123) at m=1, with 1=N and 0=E."""
    n = validate_balanced_word(word)
    east = []
    east_count = 0
    for bit in word:
        if bit == "0":
            east_count += 1
        else:
            east.append(east_count)
    e = tuple(east)
    b = tuple(i + 1 - e[i] for i in range(n))
    dinv = sum(b[i] - b[j] in (0, 1)
               for i in range(n) for j in range(i + 1, n))
    a_minus = sum(1 - 2 * value for value in b if value <= 0)
    a_plus = sum(2 * value - 1 for value in b if value > 0)
    u, v = dinv + a_minus, dinv + a_plus
    require(u - v == 2 * sum(e) - n * n, word)
    require(a_minus + a_plus == sum(abs(2 * value - 1) for value in b), word)
    require(u + v >= n, word)
    return {
        "order": n, "balanced_word": word, "east_before_north": list(e),
        "heights_b": list(b), "partition_size": sum(e), "dinv1": dinv,
        "A_minus": a_minus, "A_plus": a_plus, "U": u, "V": v,
    }


def hook_partition_statistics(word: str) -> dict:
    """Independent evaluation of Oblomkov Theorem 10.2 at m=1."""
    direct = statistics(word)
    n = direct["order"]
    alpha = tuple(reversed(direct["east_before_north"]))
    maximum = max(alpha, default=0)
    conjugate = [sum(part >= j for part in alpha) for j in range(maximum + 1)]
    hook = 0
    for i, part in enumerate(alpha, 1):
        for j in range(1, part + 1):
            arm = part - j
            leg = conjugate[j] - i
            hook += 0 <= arm - leg <= 1
    correction = sum(max(0, 2 * (part - (n + 1 - i)) - 1)
                     for i, part in enumerate(alpha, 1))
    u = hook + correction
    v = n * n - 2 * sum(alpha) + u
    require((u, v) == (direct["U"], direct["V"]),
            (word, direct, hook, correction))
    return {"H_1": hook, "c_1_n": correction, "U": u, "V": v}


def counter_rows(counter: collections.Counter) -> list:
    if not counter:
        return []
    width = len(next(iter(counter)))
    return [list(key) + [counter[key]] for key in sorted(counter)] if width > 1 else [
        [key[0], counter[key]] for key in sorted(counter)]


def digest_update(digest: "hashlib._Hash", value: object) -> None:
    digest.update(json.dumps(value, sort_keys=True, separators=(",", ":")).encode())
    digest.update(b"\n")


def endpoint_certificate(n: int, check_astb: bool = False) -> dict:
    validate_order(n)
    zero_path = "NE" * n
    full_path = "N" * (2 * n)
    zero_word = "0" * n + "1" * n
    full_word = "0" * (n - 1) + "1" * n + "0"
    if check_astb:
        require(astb.balanced_word(zero_path) == zero_word, n)
        require(astb.balanced_word(full_path) == full_word, n)
    zero = statistics(zero_word)
    full = statistics(full_word)
    require(research.area(zero_path) == 0 and research.area(full_path) == n * n, n)
    require((zero["U"], zero["V"]) == (n * n, 0), (n, zero))
    require((full["U"], full["V"]) == ((n - 1) ** 2, 1), (n, full))
    require(full["U"] != n * n, n)
    if n >= 2:
        require(full["V"] != n * n, n)
    return {
        "order": n,
        "zero": {"path": zero_path, "balanced_word": zero_word, "area": 0,
                 "U": zero["U"], "V": zero["V"]},
        "full": {"path": full_path, "balanced_word": full_word, "area": n * n,
                 "U": full["U"], "V": full["V"]},
        "area_equals_U_for_both_endpoints": n * n == full["U"],
        "area_equals_V_for_both_endpoints": n * n == full["V"],
        "zero_gives_area_V_key_0_0": True,
        "U_plus_V_is_at_least_n_for_every_rectangle_path": True,
        "astb_images_directly_checked": check_astb,
    }


def path_record(word: str) -> dict:
    balanced = astb.balanced_word(word)
    stat = statistics(balanced)
    hook = hook_partition_statistics(balanced)
    return {"path": word, "area": research.area(word), **stat,
            "hook_partition_crosscheck": hook}


def order_census(n: int) -> dict:
    validate_order(n)
    paths = research.enumerate_paths(n)
    uv = collections.Counter()
    area_if_u = collections.Counter()
    area_if_v = collections.Counter()
    area_marginal = collections.Counter()
    u_marginal = collections.Counter()
    v_marginal = collections.Counter()
    images = {}
    row_digest = hashlib.sha256()
    area_equals_u = area_equals_v = both_fail = 0
    for path in paths:
        word = astb.balanced_word(path)
        require(word not in images.values(), (n, path, word))
        stat = statistics(word)
        hook_partition_statistics(word)
        reverse = statistics(word[::-1])
        require(reverse["dinv1"] == stat["dinv1"], (n, word))
        require((reverse["A_minus"], reverse["A_plus"]) ==
                (stat["A_plus"], stat["A_minus"]), (n, word))
        require((reverse["U"], reverse["V"]) == (stat["V"], stat["U"]), (n, word))
        area = research.area(path)
        u, v = stat["U"], stat["V"]
        images[path] = word
        uv[u, v] += 1
        area_if_u[area, v] += 1
        area_if_v[area, u] += 1
        area_marginal[area,] += 1
        u_marginal[u,] += 1
        v_marginal[v,] += 1
        area_equals_u += area == u
        area_equals_v += area == v
        both_fail += area != u and area != v
        digest_update(row_digest, [path, word, area, u, v])
    require(len(set(images.values())) == len(paths) == math.comb(2 * n, n), n)
    endpoints = endpoint_certificate(n, False)
    require(images["NE" * n] == endpoints["zero"]["balanced_word"], n)
    require(images["N" * (2 * n)] == endpoints["full"]["balanced_word"], n)
    return {
        "order": n, "paths_checked": len(paths), "distinct_astb_images": len(set(images.values())),
        "balanced_word_set_exact_by_cardinality": True,
        "hook_partition_identity_checks": len(paths),
        "reverse_complement_symmetry_checks": len(paths),
        "U_minus_V_partition_identity_checks": len(paths),
        "area_equals_U_pointwise_count": area_equals_u,
        "area_equals_V_pointwise_count": area_equals_v,
        "area_equals_neither_U_nor_V_count": both_fail,
        "area_V_joint_equals_UV_if_U_is_area": area_if_u == uv,
        "area_U_joint_equals_UV_if_V_is_area": area_if_v == uv,
        "area_marginal_equals_U_marginal": area_marginal == u_marginal,
        "area_marginal_equals_V_marginal": area_marginal == v_marginal,
        "oblomkov_UV": counter_rows(uv),
        "area_V_if_U_is_area": counter_rows(area_if_u),
        "area_U_if_V_is_area": counter_rows(area_if_v),
        "area_marginal": counter_rows(area_marginal),
        "U_marginal": counter_rows(u_marginal),
        "V_marginal": counter_rows(v_marginal),
        "rows_sha256": row_digest.hexdigest(),
    }


def arbitrary_order_obstruction() -> dict:
    return {
        "ASTB_endpoint_images": "b((NE)^n)=0^n1^n and b(N^(2n))=0^(n-1)1^n0",
        "zero_endpoint": "area=0, U=n^2, V=0",
        "full_endpoint": "area=n^2, U=(n-1)^2, V=1, dinv1=0",
        "pointwise_area_U": "impossible for every n>=1 at the full endpoint",
        "pointwise_area_V": "fails for every n>=2 at the full endpoint; n=1 is an exact exception",
        "joint_if_U_is_area": "impossible for every n>=1: the zero endpoint would give (area,V)=(0,0), while every Oblomkov term has U+V>=n",
        "joint_if_V_is_area": "fails in the complete n=2 census; no arbitrary-order support exclusion is claimed",
        "fixed_ASTB_interface_accepted": False,
        "Oblomkov_shuffle_conjecture_disproved": False,
        "other_bijections_or_preprocessing_excluded": False,
        "natural_area_partner_constructed": False,
        "original_problem_solved": False,
    }


def build_analysis() -> dict:
    rows = [order_census(n) for n in CENSUS_ORDERS]
    endpoints = [endpoint_certificate(n, False) for n in ENDPOINT_ORDERS]
    representatives = [path_record(word) for word in research.enumerate_paths(2)]
    return {
        "metadata": {
            "witness_kind": "oblomkov-astb-interface-round223-v1",
            "round": ROUND, "section": SECTION, "date": "2026-12-10",
            "title": "Oblomkov m=1 statistics through the fixed AST_B interface",
            "published_sources": [
                "Alexei Oblomkov, Asymptotic q,t-Fuss-Catalan numbers for type B, arXiv:2609.11691v3, Section 10",
                "Armstrong-Stump-Thomas and Adenbaum AST_B, reproduced in Section 100",
            ],
            "external_statistics_reproduced_not_claimed_new": True,
            "ASTB_reproduced_not_claimed_new": True,
            "construction_reads_target_coefficients": False,
            "target_file_read": False, "saved_target_compared": False,
            "solver_used": False, "old_formal_witnesses_modified": False,
            "github_uploaded": False, "update_package_created": False,
            "full_repository_tests_run": False, "next_round_started": False,
            "natural_area_partner_constructed": False, "original_problem_solved": False,
        },
        "arbitrary_order_obstruction": arbitrary_order_obstruction(),
        "finite_complete_censuses": rows,
        "endpoint_formula_replays": endpoints,
        "order_two_complete_records": representatives,
        "evidence_summary": {
            "complete_orders": list(CENSUS_ORDERS),
            "paths_checked": sum(row["paths_checked"] for row in rows),
            "hook_partition_identity_checks": sum(row["hook_partition_identity_checks"] for row in rows),
            "reverse_complement_symmetry_checks": sum(row["reverse_complement_symmetry_checks"] for row in rows),
            "area_marginal_matches_U_orders": [row["order"] for row in rows
                                                if row["area_marginal_equals_U_marginal"]],
            "area_marginal_matches_V_orders": [row["order"] for row in rows
                                                if row["area_marginal_equals_V_marginal"]],
            "joint_match_if_U_is_area_orders": [row["order"] for row in rows
                                                 if row["area_V_joint_equals_UV_if_U_is_area"]],
            "joint_match_if_V_is_area_orders": [row["order"] for row in rows
                                                 if row["area_U_joint_equals_UV_if_V_is_area"]],
            "endpoint_formula_order_count": len(endpoints),
            "finite_census_is_not_arbitrary_order_proof": True,
            "fixed_ASTB_interface_rejected": True,
        },
        "scope_boundary": "Only the direct fixed AST_B pullback is rejected. This does not disprove Oblomkov's Conjecture 10.5, exclude another area-preserving bijection or preprocessing, construct a natural area partner, or solve the original problem. Marginal coincidences are finite evidence only.",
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
