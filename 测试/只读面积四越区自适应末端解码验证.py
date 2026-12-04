#!/usr/bin/env python3
"""Independent standard-library replay for round 138; read-only and target-free."""
from __future__ import annotations

import hashlib
import json
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
WITNESS = ROOT / "见证" / "行运动" / "面积四越区自适应末端解码.json"
FORMULA_MAX_ORDER = 60
DIRECT_MAX_ORDER = 12
MAX_AGE = 12
EXTRA_Z = 4
MAX_WINDOW = 12


class ReplayError(ValueError):
    pass


def require(condition, message):
    if not condition:
        raise ReplayError(message)


# Independent path, area-cell and strict-partition implementation.
def pair_cells(i, j):
    require(type(i) is int and type(j) is int and 2 <= i < j, (i, j))
    return frozenset({(0, 1), (1, 2), (i, i + 1), (j, j + 1)})


def birth_prefix(i):
    require(type(i) is int and i >= 2, i)
    if i == 2:
        return "NNENEN"
    return "NNENEEN" + "EN" * (i - 3) + "N"


def shallow_pair_word(i, j, age):
    require(type(i) is int and type(j) is int and 2 <= i < j and
            type(age) is int and age >= 0, (i, j, age))
    prefix = birth_prefix(i)
    gap = j - i - 1
    if gap == 0:
        birth = prefix + "EN"
    else:
        birth = prefix + "EEN" + "EN" * (gap - 1) + "N"
    return birth if age == 0 else birth + "EE" + "NE" * (age - 1)


def pair_coordinates(n, i, j):
    require(type(n) is int and n >= 3 and 2 <= i < j <= n - 1, (n, i, j))
    age = n - j - 1
    margin = i + j - n + 2
    stable = i + j <= n - 2
    require(stable == (age >= i + 1) and margin == i + 1 - age and
            (not stable) == (0 <= age <= i), (n, i, j))
    return {"age": age, "stable": stable, "overflow": not stable,
            "margin": margin}


def area_word(word):
    n = len(word) // 2
    x = y = 0
    result = []
    for step in word:
        if step == "N":
            capacity = min(y, 2 * n - y)
            result.append(capacity - x)
            y += 1
        else:
            require(step == "E", (word, step))
            x += 1
    return tuple(result)


def area(word):
    return sum(area_word(word))


def path_cells(word):
    n = len(word) // 2
    x = y = 0
    cells = set()
    for step in word:
        if step == "N":
            capacity = min(y, 2 * n - y)
            cells.update((i, y) for i in range(x, capacity))
            y += 1
        else:
            require(step == "E" and x < y, (word, step))
            x += 1
    return frozenset(cells)


def validate_word(n, word):
    require(type(n) is int and n >= 1 and type(word) is str and
            len(word) == 2 * n, (n, word))
    x = y = 0
    for step in word:
        require(step in ("N", "E"), (n, word))
        if step == "N":
            y += 1
        else:
            require(x < y, (n, word))
            x += 1
    require(y == 2 * n - x and area(word) == len(path_cells(word)), (n, word))


def root_triangle(n):
    return frozenset((i, j) for i in range(2 * n) for j in range(2 * n)
                     if i < j and i + j <= 2 * n - 1)


def transformed_triangle(n):
    return frozenset((a, b) for a in range(n)
                     for b in range(a, 2 * n - 1 - a))


def strict_partition(partition):
    require(all(type(part) is int and part > 0 for part in partition), partition)
    require(all(a > b for a, b in zip(partition, partition[1:])), partition)


def shifted_cells(partition):
    strict_partition(partition)
    return frozenset((a, a + c) for a, length in enumerate(partition)
                     for c in range(length))


def word_from_ideal(n, ideal):
    require(ideal <= root_triangle(n), (n, "ideal outside root triangle"))
    word = []
    x = y = previous = 0
    while len(word) < 2 * n:
        capacity = min(y, 2 * n - y)
        row = [i for i, j in ideal if j == y]
        require(all(0 <= i < capacity for i in row), (n, y, row, capacity))
        new_x = min(row) if row else capacity
        if new_x < previous:
            while len(word) < 2 * n:
                require(x < y, (n, "terminal E"))
                word.append("E")
                x += 1
            break
        while previous < new_x:
            require(len(word) < 2 * n and x < y, (n, word, previous, new_x))
            word.append("E")
            previous += 1
        if len(word) == 2 * n:
            break
        word.append("N")
        y += 1
    result = "".join(word)
    require(len(result) == 2 * n and path_cells(result) == ideal, (n, result))
    validate_word(n, result)
    return result


def path_from_partition(n, partition):
    shifted = shifted_cells(partition)
    require(shifted <= transformed_triangle(n), (n, partition))
    root_filter = frozenset((a, 2 * n - 1 - b) for a, b in shifted)
    require(root_filter <= root_triangle(n), (n, partition))
    ideal = root_triangle(n) - root_filter
    result = word_from_ideal(n, ideal)
    require(area(result) == n * n - sum(partition), (n, partition, result))
    return result


def root_filter_partition(n, word):
    validate_word(n, word)
    ideal = path_cells(word)
    require(ideal <= root_triangle(n), (n, word))
    transformed = frozenset((i, 2 * n - 1 - j)
                            for i, j in root_triangle(n) - ideal)
    lengths = []
    a = 0
    while any(i == a for i, _ in transformed):
        row = sorted(j for i, j in transformed if i == a)
        require(row == list(range(a, a + len(row))), (n, word, row))
        lengths.append(len(row))
        a += 1
    result = tuple(lengths)
    require(shifted_cells(result) == transformed, (n, word, result))
    require(sum(result) == n * n - area(word), (n, word, result))
    return result


def cross_pair_target(n, i, j):
    require(type(n) is int and n >= 4 and 2 <= i < j <= n - 1, (n, i, j))
    order = n - 1
    losses = [0] * order
    losses[0] = losses[i - 1] = losses[j - 1] = 1
    staircase = tuple(range(2 * order - 1, 0, -2))
    tail = tuple(part - loss for part, loss in zip(staircase, losses)
                 if part - loss > 0)
    result = (2 * n - 2,) + tail
    strict_partition(result)
    require(sum(result) == n * n - 4, (n, i, j, result))
    return result




# Independent adaptive terminal, age-table and cohort implementation.
def validate_pair(i, j):
    require(type(i) is int and type(j) is int and 2 <= i < j, (i, j))


def validate_terminal_word(word):
    require(type(word) is str and len(word) >= 2 and set(word) <= {"N", "E"}, word)


def decode_terminal(word):
    validate_terminal_word(word)
    if word[-1] == "N":
        return 0, 0, 1
    require(len(word) % 2 == 0, word)
    end = len(word)
    run = 0
    while end >= 2 and word[end - 2:end] == "NE":
        run += 1
        end -= 2
    require(end >= 2 and word[end - 2:end] == "EE", (word, "missing EE"))
    return run + 1, run, 2 * run + 2


def length_age(i, j, word):
    validate_pair(i, j)
    validate_terminal_word(word)
    require(len(word) % 2 == 0, (i, j, word))
    age = len(word) // 2 - j - 1
    require(age >= 0, (i, j, word, age))
    return age


def minimum_window(age):
    require(type(age) is int and age >= 0, age)
    return 1 if age == 0 else 2 * age


def anchor(age):
    require(type(age) is int and age >= 0, age)
    return max(2, age)


def uniform_correction(i, j, age):
    validate_pair(i, j)
    require(type(age) is int and age >= 0, age)
    return max(0, i - anchor(age) - age)


def terminal_rule_correction(i, j, word):
    return uniform_correction(i, j, decode_terminal(word)[0])


def length_rule_correction(i, j, word):
    return uniform_correction(i, j, length_age(i, j, word))


def sample_age_table(i, j, age):
    validate_pair(i, j)
    require(type(age) is int and age >= 0, age)
    return 0 if age >= i + 1 else (7 * i + 11 * j + 13 * age) % 17 - 8


def age_table_correction(i, j, word):
    return sample_age_table(i, j, decode_terminal(word)[0])


def length_age_table_correction(i, j, word):
    return sample_age_table(i, j, length_age(i, j, word))


def base_layer(age, x, z):
    require(type(x) is int and type(z) is int and 0 <= x <= z, (x, z))
    return 2 * anchor(age) + 1 + x + z


def base_layer_sum(age, z):
    require(type(z) is int and z >= 0, z)
    value = (z + 1) * (4 * anchor(age) + 2 + 3 * z)
    require(value % 2 == 0, (age, z, value))
    return value // 2


def uniform_row(age, z):
    require(type(age) is int and age >= 0 and type(z) is int and z >= 0, (age, z))
    r = anchor(age)
    corrections = [max(0, x - age) for x in range(z + 1)]
    layers = [base_layer(age, x, z) - corrections[x] for x in range(z + 1)]
    require(layers == [2 * r + 1 + z + min(x, age) for x in range(z + 1)],
            (age, z, layers))
    eta = max(0, z - age)
    tau = 2 * r + 1 + z + min(z, age)
    require(tau == 2 * r + 2 * z + 1 - eta == layers[-1], (age, z, tau))
    deviation = (z - age) * (z - age + 1) // 2 if z > age else 0
    require(sum(corrections) == deviation, (age, z, corrections, deviation))
    curvature = [layers[x + 1] - 2 * layers[x] + layers[x - 1]
                 for x in range(1, z)]
    expected = [-1 if age >= 1 and x == age else 0 for x in range(1, z)]
    require(curvature == expected, (age, z, curvature, expected))
    result = {
        "H": corrections, "layers": layers, "eta": eta, "tau": tau,
        "layer_sum": sum(layers), "base_layer_sum": base_layer_sum(age, z),
        "sum_deviation": deviation, "curvature": curvature,
        "plateau_multiplicity": max(1, z - age + 1),
        "minimum_coordinate_sum": sum(min(x, age) for x in range(z + 1)),
    }
    require(result["layer_sum"] == result["base_layer_sum"] - deviation, result)
    if z >= 1:
        previous = uniform_row(age, z - 1)
        result["g"] = tau - previous["tau"]
        require(result["g"] == (2 if z <= age else 1), (age, z, result))
        require(layers[:-1] == [value + 1 for value in previous["layers"]],
                (age, z, "T_i"))
    return result


def formula_path_certificate():
    positions = stable = overflow = 0
    birth = age_one = periodic = 0
    adaptive_letters = table_positions = 0
    max_age = 0
    for n in range(4, FORMULA_MAX_ORDER + 1):
        for i in range(2, n - 1):
            for j in range(i + 1, n):
                coordinates = pair_coordinates(n, i, j)
                age = coordinates["age"]
                word = shallow_pair_word(i, j, age)
                decoded, run, read = decode_terminal(word)
                require(decoded == age and length_age(i, j, word) == age,
                        (n, i, j, age, decoded))
                require(run == (0 if age <= 1 else age - 1) and
                        read == minimum_window(age), (n, i, j, age, run, read))
                expected = uniform_correction(i, j, age)
                require(terminal_rule_correction(i, j, word) == expected and
                        length_rule_correction(i, j, word) == expected,
                        (n, i, j, age, expected))
                if coordinates["stable"]:
                    stable += 1
                    require(expected == 0 and age >= i + 1, (n, i, j, age))
                else:
                    overflow += 1
                    require(age <= i and i >= anchor(age), (n, i, j, age))
                table_value = sample_age_table(i, j, age)
                require(age_table_correction(i, j, word) == table_value and
                        length_age_table_correction(i, j, word) == table_value,
                        (n, i, j, age, table_value))
                require((table_value == 0) == coordinates["stable"] or
                        coordinates["overflow"], (n, i, j, age, table_value))
                table_positions += 1
                positions += 1
                adaptive_letters += read
                birth += age == 0
                age_one += age == 1
                periodic += age >= 2
                max_age = max(max_age, age)
    require(positions == 32509 and stable + overflow == positions,
            (positions, stable, overflow))
    return {
        "orders": [4, FORMULA_MAX_ORDER],
        "shallow_pair_positions": positions,
        "stable_positions": stable, "overflow_positions": overflow,
        "birth_positions": birth, "age_one_positions": age_one,
        "periodic_positive_age_positions": periodic,
        "maximum_decoded_age": max_age,
        "adaptive_terminal_letters_read": adaptive_letters,
        "arbitrary_age_table_positions_checked": table_positions,
        "length_decoder_positions_checked": positions,
        "uniform_rule_positions_checked": positions,
        "saved_target_read": False,
    }


def direct_path_certificate():
    positions = stable = overflow = 0
    adaptive_letters = table_positions = 0
    seen = set()
    for n in range(4, DIRECT_MAX_ORDER + 1):
        for i in range(2, n - 1):
            for j in range(i + 1, n):
                coordinates = pair_coordinates(n, i, j)
                age = coordinates["age"]
                word = shallow_pair_word(i, j, age)
                partition = cross_pair_target(n, i, j)
                validate_word(n, word)
                require(area(word) == 4 and path_cells(word) == pair_cells(i, j) and
                        path_from_partition(n, partition) == word and
                        root_filter_partition(n, word) == partition, (n, i, j, word))
                require((n, word) not in seen, (n, i, j))
                seen.add((n, word))
                decoded, run, read = decode_terminal(word)
                require(decoded == age == length_age(i, j, word) and
                        run == (0 if age <= 1 else age - 1) and
                        read == minimum_window(age), (n, i, j, age, decoded, run, read))
                expected = uniform_correction(i, j, age)
                require(terminal_rule_correction(i, j, word) == expected and
                        length_rule_correction(i, j, word) == expected,
                        (n, i, j, expected))
                table_value = sample_age_table(i, j, age)
                require(age_table_correction(i, j, word) == table_value and
                        length_age_table_correction(i, j, word) == table_value,
                        (n, i, j, age, table_value))
                positions += 1
                stable += coordinates["stable"]
                overflow += coordinates["overflow"]
                adaptive_letters += read
                table_positions += 1
    require((positions, stable, overflow) == (165, 34, 131),
            (positions, stable, overflow))
    return {
        "orders": [4, DIRECT_MAX_ORDER],
        "actual_paths_checked": positions,
        "stable_paths_checked": stable, "overflow_paths_checked": overflow,
        "adaptive_terminal_letters_read": adaptive_letters,
        "arbitrary_age_table_paths_checked": table_positions,
        "path_cells_and_partition_inverse_checked_by_round121_engine": True,
        "saved_target_read": False,
    }


def uniform_family_certificate():
    rows = positions = stable_checks = 0
    nontrivial_diagonal = increments_two = increments_one = 0
    prefix_edges = curvature_entries = nonzero_curvature_rows = 0
    examples = []
    for age in range(MAX_AGE + 1):
        r = anchor(age)
        for z in range(age + EXTRA_Z + 1):
            row = uniform_row(age, z)
            observed_layers = []
            for x in range(z + 1):
                i, j = r + x, r + z + 1
                word = shallow_pair_word(i, j, age)
                correction = terminal_rule_correction(i, j, word)
                require(correction == max(0, x - age) ==
                        length_rule_correction(i, j, word), (age, z, x, correction))
                observed_layers.append(base_layer(age, x, z) - correction)
                stable_age = i + 1
                stable_word = shallow_pair_word(i, j, stable_age)
                coordinates = pair_coordinates(j + 1 + stable_age, i, j)
                require(coordinates["stable"] and
                        terminal_rule_correction(i, j, stable_word) == 0 and
                        length_rule_correction(i, j, stable_word) == 0,
                        (age, z, x, stable_age))
                stable_checks += 1
                positions += 1
            require(observed_layers == row["layers"], (age, z, observed_layers))
            rows += 1
            prefix_edges += z
            curvature_entries += len(row["curvature"])
            nonzero_curvature_rows += any(row["curvature"])
            if z > age:
                nontrivial_diagonal += 1
                require(row["eta"] > 0 and row["g"] == 1 and
                        row["sum_deviation"] > 0, (age, z, row))
            if z >= 1:
                if z <= age:
                    increments_two += 1
                else:
                    increments_one += 1
            if z == age + 1 and age in {0, 1, 2, 7, 12}:
                i, j = r + z, r + z + 1
                word = shallow_pair_word(i, j, age)
                examples.append({
                    "age": age, "r": r, "z": z, "n_i_j": [j + 1 + age, i, j],
                    "decoded_age_run_read": list(decode_terminal(word)),
                    "H": row["H"], "layers": row["layers"],
                    "eta": row["eta"], "g": row["g"], "S": row["layer_sum"],
                    "base_S": row["base_layer_sum"],
                    "curvature": row["curvature"],
                    "plateau_multiplicity": row["plateau_multiplicity"],
                })
    require(len(examples) == 5, examples)
    return {
        "ages": [0, MAX_AGE], "extra_z_after_first_nonzero_diagonal": EXTRA_Z - 1,
        "rows_checked": rows, "designated_age_positions_checked": positions,
        "stable_zero_positions_checked": stable_checks,
        "nonzero_diagonal_rows_checked": nontrivial_diagonal,
        "diagonal_increments_equal_two_checked": increments_two,
        "diagonal_increments_equal_one_checked": increments_one,
        "prefix_T_i_increments_equal_one_checked": prefix_edges,
        "curvature_entries_checked": curvature_entries,
        "rows_with_one_negative_curvature_checked": nonzero_curvature_rows,
        "single_rule_realizes_every_age_simultaneously": True,
        "examples": examples,
    }


def bounded_suffix_escape_certificate():
    rows = []
    for q in range(MAX_WINDOW + 1):
        age = 0 if q == 0 else q // 2 + 1
        r = anchor(age)
        z = age + 1
        i, j = r + z, r + z + 1
        word = shallow_pair_word(i, j, age)
        saturated = "NE" * (q // 2) if q % 2 == 0 else "E" + "NE" * (q // 2)
        observed_suffix = word[-q:] if q else ""
        correction = terminal_rule_correction(i, j, word)
        require(observed_suffix == saturated and correction == 1,
                (q, age, observed_suffix, saturated, correction))
        stable_word = shallow_pair_word(i, j, i + 1)
        require(terminal_rule_correction(i, j, stable_word) == 0, (q, age, i, j))
        rows.append({
            "q": q, "bounded_suffix_forced_zero_age": age,
            "n_i_j": [j + 1 + age, i, j],
            "saturated_q_suffix": observed_suffix,
            "adaptive_decoded_age_run_read": list(decode_terminal(word)),
            "uniform_H": correction, "stable_H": 0,
        })
    require(len(rows) == MAX_WINDOW + 1, len(rows))
    return {
        "windows": [0, MAX_WINDOW],
        "saturation_ages_escaped_by_one_uniform_rule": len(rows),
        "all_rows_have_saturated_bounded_suffix_but_H_equals_one": True,
        "rows": rows,
    }


def build_analysis():
    formula = formula_path_certificate()
    direct = direct_path_certificate()
    uniform = uniform_family_certificate()
    escape = bounded_suffix_escape_certificate()
    return {
        "metadata": {
            "witness_kind": "area-four-overflow-adaptive-terminal-decoding-round138-v1",
            "round": 138, "date": "2026-12-04", "target_file_read": False,
            "solver_used": False, "binary_assignment_variables_used": False,
            "artificial_coefficient_bound_used_in_theorems": False,
            "finite_window_bounds_are_not_theorem_bounds": True,
            "adaptive_terminal_and_length_age_decoders_proved": True,
            "adaptive_decoder_reads_exact_sharp_minimum_window": True,
            "all_stable_compatible_integer_age_tables_representable": True,
            "single_uniform_all_age_vertical_curvature_family_constructed": True,
            "uniform_family_is_not_asserted_natural_or_target_compatible": True,
            "independent_natural_numerical_rule_for_all_ages_constructed": False,
            "low_age_H_or_S_selected_for_actual_target": False,
            "saved_target_completion_constructed": False,
            "actual_target_assignment_identified": False,
            "actual_individual_target_exponents_identified": False,
            "natural_area_partner_constructed": False,
            "C002_proved": False, "Z_n_equals_one_proved": False,
            "original_problem_solved": False,
        },
        "arbitrary_order_theorem": {
            "terminal_run": "rho(W)=max{s>=0:(NE)^s is a suffix of W}",
            "age_decoder": "a=0 if the last letter is N; otherwise a=rho(W)+1",
            "adaptive_read_length": "1 at age 0 and 2a at every age a>=1",
            "length_decoder": "a=|W|/2-j-1 after fixed area cells decode j",
            "end_data_minimality": "last letter alone and terminal run alone do not determine age",
            "representation": "fixed cells plus adaptive terminal data, or plus length, represent every stable-compatible integer age table",
            "bounded_suffix_contrast": "no fixed q can realize the uniform rule at every age; high-age zero rigidity is specific to bounded windows",
            "uniform_H": "H*=max(0,i-r-a)=max(0,x-a), r=max(2,a)",
            "stable_compatibility": "a>=i+1 implies H*=0",
            "uniform_layers": "k_z(x)=2*r+1+z+min(x,a)",
            "uniform_eta_tau": "eta_z=max(0,z-a); tau_z=2*r+1+z+min(z,a)",
            "uniform_g": "g_z=2 for 1<=z<=a and g_z=1 for z>=a+1",
            "uniform_sum": "S_z=S_z^0-binomial(z-a+1,2) for z>a and S_z=S_z^0 otherwise",
            "uniform_curvature": "age 0 has zero curvature; age a>=1 has only c_a=-1 when z>=a+1",
            "uniform_transport": "T_i adds 1 to every old prefix layer and T_g adds g_z to the old tail",
            "plateau": "the highest layer has multiplicity max(1,z-a+1); this formal family is not a natural target completion",
        },
        "formula_path_certificate": formula,
        "direct_path_certificate": direct,
        "uniform_family_certificate": uniform,
        "bounded_suffix_escape_certificate": escape,
        "summary": {
            "formula_shallow_pair_positions": formula["shallow_pair_positions"],
            "formula_stable_positions": formula["stable_positions"],
            "formula_overflow_positions": formula["overflow_positions"],
            "formula_adaptive_letters_read": formula["adaptive_terminal_letters_read"],
            "arbitrary_age_table_positions_checked": formula["arbitrary_age_table_positions_checked"],
            "direct_actual_paths_checked": direct["actual_paths_checked"],
            "direct_stable_paths_checked": direct["stable_paths_checked"],
            "uniform_rows_checked": uniform["rows_checked"],
            "uniform_designated_positions_checked": uniform["designated_age_positions_checked"],
            "uniform_stable_zero_checks": uniform["stable_zero_positions_checked"],
            "uniform_nonzero_diagonal_rows": uniform["nonzero_diagonal_rows_checked"],
            "uniform_nonzero_curvature_rows": uniform["rows_with_one_negative_curvature_checked"],
            "bounded_suffix_saturation_ages_escaped": escape["saturation_ages_escaped_by_one_uniform_rule"],
            "saved_target_read": False, "original_problem_solved": False,
        },
        "evidence_boundary": {
            "arbitrary_order_results": [
                "exact adaptive terminal and length age decoders with sharp adaptive read length",
                "exact representation of all stable-compatible integer age tables",
                "one uniform all-age separable vertical-curvature family with explicit transport and sums",
            ],
            "finite_window_and_order_bounds_are_replay_only": True,
            "uniform_rule_is_a_formal_sharpness_construction_not_a_natural_selection": True,
            "plateau_multiplicities_are_not_compared_with_saved_target_residuals": True,
            "actual_saved_target_is_not_proved_to_use_terminal_or_length_information": True,
            "no_order10_saved_target_residual_used_or_constructed": True,
            "no_natural_statistic_or_complete_target_decomposition_claimed": True,
        },
    }


def main():
    raw_bytes = WITNESS.read_bytes()
    raw = json.loads(raw_bytes.decode("utf-8"))
    rebuilt = build_analysis()
    require(raw == rebuilt, "field-by-field witness mismatch")
    expected = (json.dumps(rebuilt, ensure_ascii=False, sort_keys=True,
                           separators=(",", ":")) + "\n").encode("utf-8")
    require(raw_bytes == expected, "byte-for-byte witness mismatch")
    result = dict(rebuilt["summary"])
    result.update({
        "bytes": len(raw_bytes), "sha256": hashlib.sha256(raw_bytes).hexdigest(),
        "field_by_field_replay": True, "byte_for_byte_replay": True,
        "project_modules_imported": False, "target_file_read": False,
        "files_written": False,
    })
    print(json.dumps(result, ensure_ascii=False, indent=2))


if __name__ == "__main__":
    main()
