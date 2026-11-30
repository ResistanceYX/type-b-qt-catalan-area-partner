#!/usr/bin/env python3
"""Independent, read-only verifier for 见证/运输/terminal-transport.json (round 31A).

Uses only the standard library.  It imports no project module, reads no target
file, writes no file, and retains explicit checks under python3 -O.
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


def require(condition: bool, message: object) -> None:
    if not condition:
        raise VerificationError(message)


def enumerate_paths(n: int) -> list[str]:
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


def validate_prefix(word: str) -> None:
    require(type(word) is str and set(word) <= {"N", "E"}, word)
    height = 0
    for step in word:
        height += 1 if step == "N" else -1
        require(height >= 0, word)


def validate_even_word(n: int, word: str) -> None:
    require(type(n) is int and n >= 1 and len(word) == 2 * n, (n, word))
    validate_prefix(word)


def area(word: str) -> int:
    require(type(word) is str and len(word) >= 2 and len(word) % 2 == 0, word)
    n = len(word) // 2
    validate_even_word(n, word)
    x = y = value = 0
    for step in word:
        if step == "N":
            capacity = y if y < n else 2 * n - y
            value += capacity - x
            y += 1
        else:
            x += 1
    return value


def descents(word: str) -> tuple[int, ...]:
    validate_prefix(word)
    return tuple(i + 1 for i in range(len(word) - 1) if word[i:i + 2] == "NE")


def comajor(word: str) -> int:
    return sum(len(word) - i for i in descents(word))


def major(word: str) -> int:
    return sum(descents(word))


def reduced(word: str) -> int:
    return comajor(word) - len(descents(word))


def rows(word: str) -> tuple[tuple[int, ...], tuple[int, ...]]:
    validate_prefix(word)
    return (
        tuple(i + 1 for i, step in enumerate(word) if step == "N"),
        tuple(i + 1 for i, step in enumerate(word) if step == "E"),
    )


def terminal_raise(n: int, word: str) -> str:
    validate_even_word(n, word)
    require(word.endswith("E"), word)
    image = word[:-1] + "N"
    validate_even_word(n, image)
    return image


def terminal_lower(n: int, word: str) -> str:
    validate_even_word(n, word)
    require(word.endswith("N"), word)
    image = word[:-1] + "E"
    validate_even_word(n, image)
    return image


def maximizers(n: int) -> tuple[str, str]:
    prefix = "NE" * (n - 1) + "N"
    result = (prefix + "N", prefix + "E")
    for word in result:
        validate_even_word(n, word)
        require(reduced(word) == n * (n - 1), (n, word))
    require(terminal_raise(n, result[1]) == result[0], n)
    return result


def transport_record(n: int, word: str) -> dict:
    image = terminal_raise(n, word)
    prefix = word[:-1]
    delta = -int(prefix.endswith("N"))
    source_rows = rows(word)
    image_rows = rows(image)
    prefix_rows = rows(prefix)
    require(source_rows[1][-1] == len(word), (word, source_rows))
    require(image_rows[0][-1] == len(word), (image, image_rows))
    require((source_rows[0], source_rows[1][:-1]) == prefix_rows, word)
    require((image_rows[0][:-1], image_rows[1]) == prefix_rows, image)
    record = {
        "word": word,
        "image": image,
        "prefix": prefix,
        "area": area(word),
        "image_area": area(image),
        "comajor": comajor(word),
        "image_comajor": comajor(image),
        "descent_count": len(descents(word)),
        "image_descent_count": len(descents(image)),
        "major": major(word),
        "image_major": major(image),
        "reduced_comajor": reduced(word),
        "prefix_comajor": comajor(prefix),
        "comajor_delta": delta,
    }
    require(record["image_area"] == record["area"] + 1, record)
    require(record["image_comajor"] - record["comajor"] == delta, record)
    require(record["image_descent_count"] - record["descent_count"] == delta, record)
    require(record["image_major"] - record["major"] == (2 * n - 1) * delta, record)
    require(record["reduced_comajor"] == record["prefix_comajor"] == reduced(image), record)
    require(terminal_lower(n, image) == word, record)
    return record


def terms(counter: collections.Counter) -> list[list[int]]:
    return [[int(key), int(value)] for key, value in sorted(counter.items())]


def joint_digest(total: collections.Counter, left: collections.Counter,
                 right: collections.Counter) -> str:
    digest = hashlib.sha256()
    for label, counter in (("total", total), ("E", left), ("N", right)):
        digest.update(label.encode("ascii") + b"\0")
        for key, value in sorted(counter.items()):
            digest.update(json.dumps([key, value], separators=(",", ":")).encode("ascii"))
            digest.update(b"\0")
    return digest.hexdigest()


def regression(max_n: int) -> list[dict]:
    require(type(max_n) is int and 1 <= max_n <= 9, max_n)
    reports = []
    for n in range(1, max_n + 1):
        paths = enumerate_paths(n)
        path_set = set(paths)
        transport_hash = hashlib.sha256()
        prefix_hash = hashlib.sha256()
        area_total = collections.Counter()
        area_e = collections.Counter()
        area_n = collections.Counter()
        joint_total = collections.Counter()
        joint_e = collections.Counter()
        joint_n = collections.Counter()
        e_count = n_count = good = bad = 0
        reduced_values = []
        for word in paths:
            a = area(word)
            r = reduced(word)
            prefix_r = comajor(word[:-1])
            require(r == prefix_r, (n, word, r, prefix_r))
            area_total[a] += 1
            joint_total[a, r] += 1
            reduced_values.append(r)
            prefix_hash.update(json.dumps([word, r, prefix_r], separators=(",", ":")).encode("ascii") + b"\0")
            if word.endswith("E"):
                e_count += 1
                rec = transport_record(n, word)
                require(rec["image"] in path_set, (n, word))
                good += rec["comajor_delta"] == -1
                bad += rec["comajor_delta"] == 0
                area_e[a] += 1
                joint_e[a, r] += 1
                transport_hash.update(json.dumps([
                    word, rec["image"], a, rec["image_area"], rec["comajor"],
                    rec["image_comajor"], rec["descent_count"],
                    rec["image_descent_count"], rec["major"], rec["image_major"],
                    r, word.count("N") - n, rec["image"].count("N") - n,
                ], separators=(",", ":")).encode("ascii") + b"\0")
            else:
                n_count += 1
                source = terminal_lower(n, word)
                require(source in path_set and terminal_raise(n, source) == word, (n, word))
                area_n[a] += 1
                joint_n[a, r] += 1
        endings = math.comb(2 * n - 1, n)
        require(e_count == n_count == endings, (n, e_count, n_count))
        require(good == math.comb(2 * n - 2, n - 1), (n, good))
        require(bad == math.comb(2 * n - 2, n), (n, bad))
        require(area_n == collections.Counter({a + 1: c for a, c in area_e.items()}), n)
        require(area_total == area_e + area_n, n)
        require(joint_n == collections.Counter({
            (a + 1, r): c for (a, r), c in joint_e.items()
        }), n)
        require(joint_total == joint_e + joint_n, n)
        alternating = sum((-1) ** a * c for a, c in area_total.items())
        require(alternating == 0, (n, alternating))
        maximum = n * (n - 1)
        max_words = [word for word in paths if reduced(word) == maximum]
        require(max(reduced_values) == maximum and tuple(max_words) == maximizers(n),
                (n, max_words))
        reports.append({
            "n": n,
            "paths_checked": len(paths),
            "odd_prefixes_checked": endings,
            "E_ending_paths": e_count,
            "N_ending_paths": n_count,
            "terminal_transport_bijections_checked": e_count,
            "comajor_decreasing_terminal_edges": good,
            "comajor_preserving_terminal_edges": bad,
            "area_factor_one_plus_q_checked": True,
            "joint_area_reduced_comajor_factor_checked": True,
            "area_alternating_sum": alternating,
            "area_coefficients": [area_total[a] for a in range(n * n + 1)],
            "E_ending_area_terms": terms(area_e),
            "N_ending_area_terms": terms(area_n),
            "reduced_comajor_range": [min(reduced_values), max(reduced_values)],
            "reduced_comajor_maximizers": max_words,
            "transport_rows_sha256": transport_hash.hexdigest(),
            "prefix_reduced_comajor_sha256": prefix_hash.hexdigest(),
            "joint_distributions_sha256": joint_digest(joint_total, joint_e, joint_n),
            "finite_regression_not_general_proof": True,
        })
    if max_n == 9:
        require(sum(row["paths_checked"] for row in reports) == 66196, reports)
        require(sum(row["terminal_transport_bijections_checked"] for row in reports) == 33098,
                reports)
    return reports


def expected(max_n: int) -> dict:
    word = "NENE"
    require(area(word) == 0 and reduced(word) == 2, word)
    require(sum(area(w) == 0 for w in enumerate_paths(2)) == 1, "order-two zero area")
    return {
        "metadata": {
            "witness_kind": "terminal-transport-round31a-v1",
            "round": "31A",
            "date": "2026-11-30",
            "max_n": max_n,
            "general_theorem_reference": "成果.md §35",
            "old_perfect_matching_claimed_as_new": False,
            "natural_area_partner_found": False,
            "new_chains_added_to_official_family": 0,
            "chain_count_or_coverage_changed": False,
            "coordinate_constructions_read_target_coefficients": False,
            "solver_used": False,
        },
        "terminal_transport_regression": regression(max_n),
        "candidate_counterexample": {
            "statistic": "reduced_comajor",
            "word": word,
            "area": 0,
            "statistic_value": 2,
            "required_order_two_partner_value": 4,
            "zero_area_path_is_unique": True,
            "matches_order_two_reference": False,
            "construction_reads_target_coefficients": False,
            "counterexample_check_reads_fixed_order_two_reference": True,
            "boundary": "Rejects R itself, not other cross-shape crystal energies or transport statistics.",
        },
        "representative_examples": [transport_record(2, w) for w in ("NENE", "NNEE", "NNNE")],
    }


def verify(path: Path, expected_hash: str | None = None) -> dict:
    raw = path.read_bytes()
    if expected_hash is not None:
        require(hashlib.sha256(raw).hexdigest() == expected_hash, "SHA-256 mismatch")
    saved = json.loads(raw)
    require(type(saved) is dict and set(saved) == {
        "metadata", "terminal_transport_regression", "candidate_counterexample",
        "representative_examples",
    }, "unexpected top-level fields")
    metadata = saved.get("metadata", {})
    require(metadata.get("witness_kind") == "terminal-transport-round31a-v1", metadata)
    require(saved == expected(metadata.get("max_n")), "independent reconstruction mismatch")
    return {
        "n_records": len(saved["terminal_transport_regression"]),
        "paths_checked": sum(x["paths_checked"] for x in saved["terminal_transport_regression"]),
        "terminal_transports_checked": sum(
            x["terminal_transport_bijections_checked"] for x in saved["terminal_transport_regression"]
        ),
        "area_factorization_checked": True,
        "joint_factorization_checked": True,
        "independent_standard_library_verifier": True,
        "natural_area_partner_claimed": False,
    }


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("witness", type=Path)
    parser.add_argument("--sha256")
    args = parser.parse_args()
    print(json.dumps(verify(args.witness, args.sha256), ensure_ascii=False, indent=2))


if __name__ == "__main__":
    main()
