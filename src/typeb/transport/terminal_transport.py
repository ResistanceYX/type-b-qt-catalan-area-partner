#!/usr/bin/env python3
"""Maximum-entry transport, reduced comajor, and area factorization.

Round 31A proves the general statements in 成果.md §35.  The old E-ending /
N-ending perfect matching is not claimed as new.  New coordinates and statistics
read no target coefficients and call no solver.  A fixed order-two target value
is used only in candidate_counterexample to falsify reduced comajor as a partner.
No chain is added and no natural area partner is claimed.
"""

from __future__ import annotations

import argparse
import collections
import hashlib
import json
import math
from pathlib import Path

from typeb.core import research
from typeb.coordinates import two_row


class VerificationError(ValueError):
    """A path, transport identity, or saved witness failed verification."""


def require(condition: bool, message: object) -> None:
    if not condition:
        raise VerificationError(message)


def validate_prefix(word: str) -> str:
    """Allow empty and odd-length ballot prefixes, unlike two_row.shape_of."""
    require(type(word) is str and set(word) <= {"N", "E"}, word)
    north = east = 0
    for step in word:
        north += step == "N"
        east += step == "E"
        require(north >= east, word)
    return word


def descents(word: str) -> tuple[int, ...]:
    validate_prefix(word)
    return tuple(i + 1 for i in range(len(word) - 1) if word[i:i + 2] == "NE")


def descent_count(word: str) -> int:
    return len(descents(word))


def major_index(word: str) -> int:
    return sum(descents(word))


def comajor_index(word: str) -> int:
    return sum(len(word) - i for i in descents(word))


def reduced_comajor(word: str) -> int:
    """R(word)=comajor(word)-des(word), for any ballot-prefix length."""
    return comajor_index(word) - descent_count(word)


def reduced_comajor_maximizers(n: int) -> tuple[str, str]:
    """The two words with R=n(n-1), paired by the terminal cover."""
    require(type(n) is int and n >= 1, n)
    prefix = "NE" * (n - 1) + "N"
    words = (prefix + "N", prefix + "E")
    for word in words:
        two_row.validate_word(n, word)
        require(reduced_comajor(word) == n * (n - 1), (n, word))
    require(terminal_raise(words[1]) == words[0], (n, words))
    return words


def prefix_tableau(word: str) -> tuple[tuple[int, ...], tuple[int, ...]]:
    validate_prefix(word)
    return (
        tuple(i + 1 for i, step in enumerate(word) if step == "N"),
        tuple(i + 1 for i, step in enumerate(word) if step == "E"),
    )


def terminal_raise(word: str) -> str:
    """PE -> PN; the inverse is terminal_lower on its image."""
    two_row.shape_of(word)
    require(word.endswith("E"), word)
    image = word[:-1] + "N"
    two_row.shape_of(image)
    return image


def terminal_lower(word: str) -> str:
    two_row.shape_of(word)
    require(word.endswith("N"), word)
    image = word[:-1] + "E"
    two_row.shape_of(image)
    return image


def transport_record(word: str) -> dict:
    """Target-independent calculation for one E-ending path and its image."""
    image = terminal_raise(word)
    prefix = word[:-1]
    delta = -int(prefix.endswith("N"))
    rows = two_row.tableau_from_word(word)
    image_rows = two_row.tableau_from_word(image)
    stripped = prefix_tableau(prefix)
    require(rows[1] and rows[1][-1] == len(word), (word, rows))
    require(image_rows[0] and image_rows[0][-1] == len(word), (image, image_rows))
    require((rows[0], rows[1][:-1]) == stripped, (word, rows, stripped))
    require((image_rows[0][:-1], image_rows[1]) == stripped, (image, image_rows, stripped))
    record = {
        "word": word,
        "image": image,
        "prefix": prefix,
        "area": research.area(word),
        "image_area": research.area(image),
        "comajor": comajor_index(word),
        "image_comajor": comajor_index(image),
        "descent_count": descent_count(word),
        "image_descent_count": descent_count(image),
        "major": major_index(word),
        "image_major": major_index(image),
        "reduced_comajor": reduced_comajor(word),
        "prefix_comajor": comajor_index(prefix),
        "comajor_delta": delta,
    }
    require(record["image_area"] == record["area"] + 1, record)
    require(record["image_comajor"] - record["comajor"] == delta, record)
    require(record["image_descent_count"] - record["descent_count"] == delta, record)
    require(record["image_major"] - record["major"] == (len(word) - 1) * delta, record)
    require(record["reduced_comajor"] == record["prefix_comajor"] ==
            reduced_comajor(image), record)
    require(terminal_lower(image) == word, record)
    return record


def _terms(counter: collections.Counter) -> list[list[int]]:
    return [[int(key), int(value)] for key, value in sorted(counter.items())]


def _joint_digest(
    total: collections.Counter,
    e_ending: collections.Counter,
    n_ending: collections.Counter,
) -> str:
    digest = hashlib.sha256()
    for label, counter in (("total", total), ("E", e_ending), ("N", n_ending)):
        digest.update(label.encode("ascii") + b"\0")
        for key, value in sorted(counter.items()):
            digest.update(json.dumps([key, value], separators=(",", ":")).encode("ascii"))
            digest.update(b"\0")
    return digest.hexdigest()


def verify_terminal_transport(max_n: int = 9) -> list[dict]:
    """Exhaustive regression; the arbitrary-order proofs are in 成果.md §35."""
    require(type(max_n) is int and 1 <= max_n <= 9, max_n)
    reports = []
    for n in range(1, max_n + 1):
        paths = research.enumerate_paths(n)
        path_set = set(paths)
        transport_digest = hashlib.sha256()
        prefix_digest = hashlib.sha256()
        area_total = collections.Counter()
        area_e = collections.Counter()
        area_n = collections.Counter()
        joint_total = collections.Counter()
        joint_e = collections.Counter()
        joint_n = collections.Counter()
        e_ending = n_ending = good = bad = 0
        reduced_values = []
        for word in paths:
            area = research.area(word)
            reduced = reduced_comajor(word)
            prefix_reduced = comajor_index(word[:-1])
            require(reduced == prefix_reduced, (n, word, reduced, prefix_reduced))
            area_total[area] += 1
            joint_total[area, reduced] += 1
            reduced_values.append(reduced)
            prefix_digest.update(json.dumps(
                [word, reduced, prefix_reduced], separators=(",", ":")
            ).encode("ascii") + b"\0")
            if word.endswith("E"):
                e_ending += 1
                record = transport_record(word)
                image = record["image"]
                require(image in path_set, (n, word, image))
                good += record["comajor_delta"] == -1
                bad += record["comajor_delta"] == 0
                area_e[area] += 1
                joint_e[area, reduced] += 1
                transport_digest.update(json.dumps([
                    word, image, area, record["image_area"], record["comajor"],
                    record["image_comajor"], record["descent_count"],
                    record["image_descent_count"], record["major"],
                    record["image_major"], reduced,
                    two_row.shape_of(word)[1], two_row.shape_of(image)[1],
                ], separators=(",", ":")).encode("ascii") + b"\0")
            else:
                n_ending += 1
                source = terminal_lower(word)
                require(source in path_set and terminal_raise(source) == word, (n, word, source))
                area_n[area] += 1
                joint_n[area, reduced] += 1
        expected_endings = math.comb(2 * n - 1, n)
        require(e_ending == n_ending == expected_endings, (n, e_ending, n_ending))
        require(good == math.comb(2 * n - 2, n - 1), (n, good))
        require(bad == math.comb(2 * n - 2, n), (n, bad))
        require(good + bad == expected_endings, (n, good, bad))
        require(area_n == collections.Counter({a + 1: c for a, c in area_e.items()}),
                (n, area_e, area_n))
        require(area_total == area_e + area_n, (n, area_total, area_e, area_n))
        require(joint_n == collections.Counter({
            (a + 1, r): c for (a, r), c in joint_e.items()
        }), (n, joint_e, joint_n))
        require(joint_total == joint_e + joint_n, n)
        alternating = sum((-1) ** a * c for a, c in area_total.items())
        require(alternating == 0, (n, alternating))
        maximum = n * (n - 1)
        maximizers = [word for word in paths if reduced_comajor(word) == maximum]
        require(max(reduced_values) == maximum, (n, max(reduced_values), maximum))
        require(tuple(maximizers) == reduced_comajor_maximizers(n), (n, maximizers))
        reports.append({
            "n": n,
            "paths_checked": len(paths),
            "odd_prefixes_checked": expected_endings,
            "E_ending_paths": e_ending,
            "N_ending_paths": n_ending,
            "terminal_transport_bijections_checked": e_ending,
            "comajor_decreasing_terminal_edges": good,
            "comajor_preserving_terminal_edges": bad,
            "area_factor_one_plus_q_checked": True,
            "joint_area_reduced_comajor_factor_checked": True,
            "area_alternating_sum": alternating,
            "area_coefficients": [area_total[a] for a in range(n * n + 1)],
            "E_ending_area_terms": _terms(area_e),
            "N_ending_area_terms": _terms(area_n),
            "reduced_comajor_range": [min(reduced_values), max(reduced_values)],
            "reduced_comajor_maximizers": maximizers,
            "transport_rows_sha256": transport_digest.hexdigest(),
            "prefix_reduced_comajor_sha256": prefix_digest.hexdigest(),
            "joint_distributions_sha256": _joint_digest(joint_total, joint_e, joint_n),
            "finite_regression_not_general_proof": True,
        })
    if max_n == 9:
        require(sum(row["paths_checked"] for row in reports) == 66196, reports)
        require(sum(row["terminal_transport_bijections_checked"] for row in reports) == 33098,
                reports)
    return reports


def candidate_counterexample() -> dict:
    """Only this function reads the fixed order-two reference target."""
    word = "NENE"
    actual = reduced_comajor(word)
    required = 4
    require(two_row.N2_TARGET[(0, required)] == 1, "fixed order-two reference changed")
    require(research.area(word) == 0 and actual == 2, (word, actual))
    return {
        "statistic": "reduced_comajor",
        "word": word,
        "area": 0,
        "statistic_value": actual,
        "required_order_two_partner_value": required,
        "zero_area_path_is_unique": True,
        "matches_order_two_reference": False,
        "construction_reads_target_coefficients": False,
        "counterexample_check_reads_fixed_order_two_reference": True,
        "boundary": "Rejects R itself, not other cross-shape crystal energies or transport statistics.",
    }


def representative_examples() -> list[dict]:
    return [transport_record(word) for word in ("NENE", "NNEE", "NNNE")]


def build_analysis(max_n: int = 9) -> dict:
    require(type(max_n) is int and 1 <= max_n <= 9, max_n)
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
        "terminal_transport_regression": verify_terminal_transport(max_n),
        "candidate_counterexample": candidate_counterexample(),
        "representative_examples": representative_examples(),
    }


def verify_witness(path: Path) -> dict:
    saved = json.loads(path.read_text())
    require(type(saved) is dict and set(saved) == {
        "metadata", "terminal_transport_regression", "candidate_counterexample",
        "representative_examples",
    }, "unexpected top-level fields")
    metadata = saved.get("metadata", {})
    require(metadata.get("witness_kind") == "terminal-transport-round31a-v1", metadata)
    max_n = metadata.get("max_n")
    expected = build_analysis(max_n)
    require(saved == expected, "saved witness differs from deterministic reconstruction")
    return {
        "n_records": len(saved["terminal_transport_regression"]),
        "paths_checked": sum(x["paths_checked"] for x in saved["terminal_transport_regression"]),
        "terminal_transports_checked": sum(
            x["terminal_transport_bijections_checked"] for x in saved["terminal_transport_regression"]
        ),
        "area_factorization_checked": True,
        "joint_factorization_checked": True,
        "natural_area_partner_claimed": False,
        "complete_decomposition_claimed": False,
    }


def main() -> None:
    if not __debug__:
        raise SystemExit("optimized mode disables safety checks; refusing to run")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--max-n", type=int, default=9)
    parser.add_argument("--output", type=Path)
    parser.add_argument("--force", action="store_true")
    parser.add_argument("--verify", type=Path)
    args = parser.parse_args()
    require(not (args.output and args.verify), "choose --output or --verify")
    if args.verify:
        require(not args.force, "--force is meaningless with --verify")
        print(json.dumps(verify_witness(args.verify), ensure_ascii=False, indent=2))
        return
    result = build_analysis(args.max_n)
    text = json.dumps(result, ensure_ascii=False, indent=2) + "\n"
    if args.output:
        if args.output.exists() and not args.force:
            raise SystemExit(f"refusing to overwrite {args.output}; pass --force explicitly")
        args.output.write_text(text)
    else:
        print(text, end="")


if __name__ == "__main__":
    main()
