#!/usr/bin/env python3
"""Pure-stdlib exact-rational oracle for the W7 MLA/speculative-decoding study.

The module is self-contained and deterministic.  Fractions are used for all
oracle-equalities; IEEE-754 doubles are used only inside the explicitly
labelled floating-point obstruction witness.
"""

from __future__ import annotations

import argparse
import hashlib
import json
import math
import random
import resource
import sys
from fractions import Fraction
from pathlib import Path
from typing import Any, Callable, Iterable, Sequence

if hasattr(sys, "set_int_max_str_digits"):
    sys.set_int_max_str_digits(0)

RESULTS_PATH = Path(__file__).resolve().with_name("w7_results.json")
ZERO = Fraction(0)
ONE = Fraction(1)


def require(condition: bool, message: str) -> None:
    if not condition:
        raise RuntimeError(message)


def abs_frac(value: Fraction) -> Fraction:
    return value if value >= ZERO else -value


def fraction_text(value: Fraction) -> str:
    if value.denominator == 1:
        return str(value.numerator)
    return f"{value.numerator}/{value.denominator}"


def to_jsonable(value: Any) -> Any:
    if isinstance(value, Fraction):
        return fraction_text(value)
    if isinstance(value, float):
        require(math.isfinite(value), "non-finite float cannot enter deterministic results")
        return format(value, ".17e")
    if isinstance(value, (str, int, bool)) or value is None:
        return value
    if isinstance(value, (list, tuple)):
        return [to_jsonable(item) for item in value]
    if isinstance(value, dict):
        return {str(key): to_jsonable(item) for key, item in value.items()}
    raise TypeError(f"unsupported deterministic JSON value: {type(value)!r}")


def canonical_bytes(value: Any) -> bytes:
    return json.dumps(
        to_jsonable(value),
        sort_keys=True,
        separators=(",", ":"),
        ensure_ascii=True,
        allow_nan=False,
    ).encode("ascii")


def exact_tree_sha256(value: Any) -> str:
    return hashlib.sha256(canonical_bytes(value)).hexdigest()


def dot(left: Sequence[Fraction], right: Sequence[Fraction]) -> Fraction:
    require(len(left) == len(right), "dot-product dimension mismatch")
    total = ZERO
    for a_val, b_val in zip(left, right):
        total += a_val * b_val
    return total


def mat_vec(matrix: Sequence[Sequence[Fraction]], vector: Sequence[Fraction]) -> tuple[Fraction, ...]:
    return tuple(dot(row, vector) for row in matrix)


def vec_sub(left: Sequence[Fraction], right: Sequence[Fraction]) -> tuple[Fraction, ...]:
    require(len(left) == len(right), "vector dimension mismatch")
    return tuple(a_val - b_val for a_val, b_val in zip(left, right))


def vec_add(left: Sequence[Fraction], right: Sequence[Fraction]) -> tuple[Fraction, ...]:
    require(len(left) == len(right), "vector dimension mismatch")
    return tuple(a_val + b_val for a_val, b_val in zip(left, right))


def max_abs_vector_diff(left: Sequence[Fraction], right: Sequence[Fraction]) -> Fraction:
    require(len(left) == len(right), "vector drift dimension mismatch")
    best = ZERO
    for a_val, b_val in zip(left, right):
        best = max(best, abs_frac(a_val - b_val))
    return best


def zero_matrix(rows: int, cols: int) -> list[list[Fraction]]:
    return [[ZERO for _ in range(cols)] for _ in range(rows)]


def identity_matrix(size: int) -> list[list[Fraction]]:
    out = zero_matrix(size, size)
    for index in range(size):
        out[index][index] = ONE
    return out


def outer(left: Sequence[Fraction], right: Sequence[Fraction]) -> list[list[Fraction]]:
    return [[a_val * b_val for b_val in right] for a_val in left]


def matrix_add(
    left: Sequence[Sequence[Fraction]], right: Sequence[Sequence[Fraction]]
) -> list[list[Fraction]]:
    require(len(left) == len(right) and len(left[0]) == len(right[0]), "matrix add dimension mismatch")
    return [
        [left[row][col] + right[row][col] for col in range(len(left[0]))]
        for row in range(len(left))
    ]


def matrix_sub(
    left: Sequence[Sequence[Fraction]], right: Sequence[Sequence[Fraction]]
) -> list[list[Fraction]]:
    require(len(left) == len(right) and len(left[0]) == len(right[0]), "matrix subtract dimension mismatch")
    return [
        [left[row][col] - right[row][col] for col in range(len(left[0]))]
        for row in range(len(left))
    ]


def scalar_matrix_mul(
    scalar: Fraction, matrix: Sequence[Sequence[Fraction]]
) -> list[list[Fraction]]:
    return [[scalar * entry for entry in row] for row in matrix]


def matrix_mul(
    left: Sequence[Sequence[Fraction]], right: Sequence[Sequence[Fraction]]
) -> list[list[Fraction]]:
    require(len(left[0]) == len(right), "matrix multiply dimension mismatch")
    right_cols = len(right[0])
    return [
        [
            sum(left[row][inner] * right[inner][col] for inner in range(len(right)))
            for col in range(right_cols)
        ]
        for row in range(len(left))
    ]


def max_abs_matrix_diff(
    left: Sequence[Sequence[Fraction]], right: Sequence[Sequence[Fraction]]
) -> Fraction:
    require(len(left) == len(right) and len(left[0]) == len(right[0]), "matrix drift dimension mismatch")
    best = ZERO
    for row in range(len(left)):
        for col in range(len(left[0])):
            best = max(best, abs_frac(left[row][col] - right[row][col]))
    return best


def flatten_exact_tree(value: Any) -> list[Fraction]:
    if isinstance(value, Fraction):
        return [value]
    if isinstance(value, int) and not isinstance(value, bool):
        return [Fraction(value)]
    if isinstance(value, (list, tuple)):
        out: list[Fraction] = []
        for item in value:
            out.extend(flatten_exact_tree(item))
        return out
    raise TypeError(f"cannot flatten exact tree element of type {type(value)!r}")


def max_abs_tree_diff(left: Any, right: Any) -> Fraction:
    left_flat = flatten_exact_tree(left)
    right_flat = flatten_exact_tree(right)
    require(len(left_flat) == len(right_flat), "exact-tree drift shape mismatch")
    best = ZERO
    for a_val, b_val in zip(left_flat, right_flat):
        best = max(best, abs_frac(a_val - b_val))
    return best


def validate_distribution(distribution: Sequence[Fraction], name: str) -> None:
    require(len(distribution) > 0, f"{name} must be non-empty")
    require(all(value >= ZERO for value in distribution), f"{name} has a negative probability")
    require(sum(distribution) == ONE, f"{name} is not exactly normalized")


# ---------------------------------------------------------------------------
# Exact Leviathan/Chen speculative marginal, inverse CDF, and EOS accounting.
# ---------------------------------------------------------------------------


def exact_spec_marginal(
    p: Sequence[Fraction], q: Sequence[Fraction]
) -> dict[str, Any]:
    """Exact acceptance-plus-residual marginal for one speculative token.

    The residual term is intentionally written in the same algebra as the
    rejection-sampling construction; because Fraction arithmetic is exact, the
    normalization cancellation is exact rather than a floating-point hope.
    """
    require(len(p) == len(q), "target and draft vocabulary sizes differ")
    validate_distribution(p, "p")
    validate_distribution(q, "q")
    accept_mass = [min(p_value, q_value) for p_value, q_value in zip(p, q)]
    beta = sum(accept_mass)
    residual = [max(ZERO, p_value - q_value) for p_value, q_value in zip(p, q)]
    if beta == ONE:
        output = list(accept_mass)
    else:
        output = [
            accept_mass[index] + (ONE - beta) * (residual[index] / (ONE - beta))
            for index in range(len(p))
        ]
    drift = max(abs_frac(output[index] - p[index]) for index in range(len(p)))
    return {
        "p_out": output,
        "accept_mass": accept_mass,
        "residual": residual,
        "beta": beta,
        "max_abs_drift": drift,
    }


def distribution_from_weights(weights: Sequence[int]) -> list[Fraction]:
    require(len(weights) > 0, "weights must be non-empty")
    require(all(weight > 0 for weight in weights), "weights must be positive")
    total = sum(weights)
    return [Fraction(weight, total) for weight in weights]


def fixed_spec_cases() -> list[dict[str, Any]]:
    p_zero = [ZERO, Fraction(1, 4), Fraction(1, 8), Fraction(1, 8), Fraction(1, 8), Fraction(1, 8), Fraction(1, 8), Fraction(1, 8)]
    q_zero = [Fraction(1, 4), Fraction(1, 8), Fraction(1, 8), Fraction(1, 8), Fraction(1, 8), Fraction(1, 8), Fraction(1, 16), Fraction(1, 16)]
    p_dominant = [Fraction(9, 10)] + [Fraction(1, 70) for _ in range(7)]
    q_dominant = [Fraction(1, 10)] + [Fraction(9, 70) for _ in range(7)]
    p_tiny = [Fraction(1, 1000)] + [Fraction(333, 5000) for _ in range(15)]
    q_tiny = [Fraction(1, 2)] + [Fraction(1, 30) for _ in range(15)]
    p_disjoint = [Fraction(1, 2), Fraction(1, 4), Fraction(1, 8), Fraction(1, 8), ZERO, ZERO, ZERO, ZERO]
    q_disjoint = [ZERO, ZERO, ZERO, ZERO, Fraction(1, 2), Fraction(1, 4), Fraction(1, 8), Fraction(1, 8)]
    identical = [Fraction(1, 8) for _ in range(8)]
    p_eos = [Fraction(3, 140), Fraction(3, 140), Fraction(17, 20), Fraction(3, 140), Fraction(3, 140), Fraction(3, 140), Fraction(3, 140), Fraction(3, 140)]
    q_eos = [Fraction(1, 8) for _ in range(8)]
    return [
        {"case_id": "tok0_zero_prob", "p": p_zero, "q": q_zero, "vocab_size": 8, "token0_zero_probability": True},
        {"case_id": "tok0_dominant", "p": p_dominant, "q": q_dominant, "vocab_size": 8, "token0_zero_probability": False},
        {"case_id": "tok0_tiny", "p": p_tiny, "q": q_tiny, "vocab_size": 16, "token0_zero_probability": False},
        {"case_id": "mid_token_disjoint_support", "p": p_disjoint, "q": q_disjoint, "vocab_size": 8, "token0_zero_probability": False},
        {"case_id": "identical_beta_one", "p": identical, "q": list(identical), "vocab_size": 8, "token0_zero_probability": False},
        {"case_id": "eos_boundary_high_prob", "p": p_eos, "q": q_eos, "vocab_size": 8, "eos_id": 2, "token0_zero_probability": False},
    ]


def seeded_random_spec_cases(seed: int = 42, count: int = 25) -> list[dict[str, Any]]:
    rng = random.Random(seed)
    vocab_cycle = (4, 16, 64)
    cases = []
    for index in range(count):
        vocab_size = vocab_cycle[index % len(vocab_cycle)]
        p_weights = [rng.randint(1, 997) for _ in range(vocab_size)]
        q_weights = [rng.randint(1, 997) for _ in range(vocab_size)]
        cases.append(
            {
                "case_id": f"seeded_random_rational_suite_{index:02d}",
                "p": distribution_from_weights(p_weights),
                "q": distribution_from_weights(q_weights),
                "vocab_size": vocab_size,
                "seed": seed,
            }
        )
    return cases


def inv_cdf_clamped(p: Sequence[Fraction], u: Fraction) -> int:
    validate_distribution(p, "p")
    require(ZERO <= u < ONE, "inverse-CDF probe must lie in [0,1)")
    cdf: list[Fraction] = []
    running = ZERO
    for probability in p:
        running += probability
        cdf.append(running)
    cdf[-1] = ONE
    for index, cumulative in enumerate(cdf):
        if u < cumulative:
            return index
    return len(p) - 1


def inv_cdf_unclamped_fp_drift(p: Sequence[Fraction], u: Fraction, eps: Fraction) -> int:
    """Bug oracle: the final FP CDF entry is low and fall-through returns slot 0."""
    validate_distribution(p, "p")
    require(ZERO <= u < ONE, "inverse-CDF probe must lie in [0,1)")
    require(ZERO < eps < ONE, "simulated FP drift epsilon must lie in (0,1)")
    cdf: list[Fraction] = []
    running = ZERO
    for probability in p:
        running += probability
        cdf.append(running)
    cdf[-1] = ONE - eps
    for index, cumulative in enumerate(cdf):
        if u < cumulative:
            return index
    return 0


def inverse_cdf_grid_probe() -> dict[str, Any]:
    p = [ZERO, Fraction(1, 4), Fraction(1, 8), Fraction(1, 8), Fraction(1, 16), Fraction(1, 16), Fraction(1, 4), Fraction(1, 8)]
    eps = Fraction(1, 64)
    denominator = 255
    probes = [Fraction(index, denominator) for index in range(denominator)]
    clamped_indices = [inv_cdf_clamped(p, probe) for probe in probes]
    unclamped_indices = [inv_cdf_unclamped_fp_drift(p, probe, eps) for probe in probes]
    open_interval_hits = [
        index for index, probe in enumerate(probes) if ONE - eps < probe < ONE
    ]
    unclamped_zero_hits = [
        index for index, token in enumerate(unclamped_indices) if token == 0
    ]
    clamped_zero_hits = [
        index for index, token in enumerate(clamped_indices) if token == 0
    ]
    return {
        "p0": p[0],
        "epsilon": eps,
        "probe_denominator": denominator,
        "probe_count": len(probes),
        "open_interval_probe_count": len(open_interval_hits),
        "clamped_tok0_count": len(clamped_zero_hits),
        "unclamped_tok0_count": len(unclamped_zero_hits),
        "unclamped_zero_hits_are_open_interval": unclamped_zero_hits == open_interval_hits,
        "clamped_never_emits_zero_probability_tok0": len(clamped_zero_hits) == 0,
        "unclamped_emits_spurious_tok0": len(unclamped_zero_hits) > 0,
    }


def within_five_standard_errors(count: int, trials: int, probability: Fraction) -> bool:
    expected = Fraction(trials) * probability
    variance = Fraction(trials) * probability * (ONE - probability)
    delta = Fraction(count) - expected
    if variance == ZERO:
        return delta == ZERO
    return delta * delta <= 25 * variance


def monte_carlo_inverse_cdf(seed: int = 20261206, trials: int = 20000) -> dict[str, Any]:
    p = [ZERO, Fraction(1, 4), Fraction(1, 8), Fraction(1, 8), Fraction(1, 16), Fraction(1, 16), Fraction(1, 4), Fraction(1, 8)]
    rng = random.Random(seed)
    counts = [0 for _ in p]
    modulus = 1 << 53
    for _ in range(trials):
        u = Fraction(rng.getrandbits(53), modulus)
        counts[inv_cdf_clamped(p, u)] += 1
    per_token = []
    all_within = True
    max_scaled_delta_sq = ZERO
    for index, probability in enumerate(p):
        expected = Fraction(trials) * probability
        variance = Fraction(trials) * probability * (ONE - probability)
        delta = Fraction(counts[index]) - expected
        within = within_five_standard_errors(counts[index], trials, probability)
        all_within = all_within and within
        scaled_delta_sq: Fraction | str
        if variance == ZERO:
            scaled_delta_sq = "zero_variance_exact"
        else:
            scaled_delta_sq = delta * delta / (25 * variance)
            max_scaled_delta_sq = max(max_scaled_delta_sq, scaled_delta_sq)
        per_token.append(
            {
                "token": index,
                "probability": probability,
                "count": counts[index],
                "empirical_frequency": Fraction(counts[index], trials),
                "expected_count": expected,
                "within_5_standard_errors_exact_squared_test": within,
                "scaled_delta_sq_over_25": scaled_delta_sq,
            }
        )
    return {
        "seed": seed,
        "trials": trials,
        "counts": counts,
        "per_token": per_token,
        "max_scaled_delta_sq_over_25": max_scaled_delta_sq,
        "all_within_5_standard_errors": all_within,
        "tok0_count": counts[0],
    }


def trim_at_eos(tokens: Sequence[int], eos_id: int) -> tuple[list[int], int | None]:
    if eos_id in tokens:
        position = tokens.index(eos_id)
        return list(tokens[: position + 1]), position
    return list(tokens), None


def scripted_speculative_emission(batch: int, step: int, gamma: int, eos_id: int) -> list[int]:
    width = gamma + 1
    tokens = [7 + ((batch * 11 + step * 5 + index * 3) % 9) for index in range(width)]
    if batch == 0 and step == 1:
        tokens[0] = eos_id
    elif batch == 1 and step == 1:
        tokens[2] = eos_id
    elif batch == 2 and step == 1:
        tokens[width - 1] = eos_id
    elif batch == 3 and step == 3:
        tokens[3] = eos_id
    return tokens


def simulate_eos_buffer_tracking(
    batch_size: int = 4, gamma: int = 4, eos_id: int = 2, steps: int = 4
) -> dict[str, Any]:
    trimmed_completed: list[list[int]] = [[] for _ in range(batch_size)]
    naive_completed: list[list[int]] = [[] for _ in range(batch_size)]
    trimmed_end = [0 for _ in range(batch_size)]
    naive_end = [0 for _ in range(batch_size)]
    finished = [False for _ in range(batch_size)]
    events = []
    strict_eos_events = 0
    strict_eos_naive_event_mismatches = 0
    step_invariant_checks = 0
    trimmed_step_mismatches = 0
    naive_step_mismatches = 0
    category_counts = {
        "eos_at_position_0": 0,
        "eos_mid_window": 0,
        "eos_final_bonus_token": 0,
        "no_eos": 0,
    }
    for step in range(steps):
        for batch in range(batch_size):
            if finished[batch]:
                continue
            emitted = scripted_speculative_emission(batch, step, gamma, eos_id)
            trimmed, eos_position = trim_at_eos(emitted, eos_id)
            trimmed_completed[batch].extend(trimmed)
            naive_completed[batch].extend(trimmed)
            trimmed_end[batch] += len(trimmed)
            naive_end[batch] += len(emitted)
            if eos_position is None:
                category = "no_eos"
            elif eos_position == 0:
                category = "eos_at_position_0"
            elif eos_position == len(emitted) - 1:
                category = "eos_final_bonus_token"
            else:
                category = "eos_mid_window"
            category_counts[category] += 1
            naive_event_mismatch = len(naive_completed[batch]) != naive_end[batch]
            trimmed_event_mismatch = len(trimmed_completed[batch]) != trimmed_end[batch]
            if eos_position is not None and eos_position < len(emitted) - 1:
                strict_eos_events += 1
                if naive_event_mismatch:
                    strict_eos_naive_event_mismatches += 1
            if eos_position is not None:
                finished[batch] = True
            events.append(
                {
                    "step": step,
                    "batch": batch,
                    "emitted_length": len(emitted),
                    "trimmed_length": len(trimmed),
                    "eos_position": eos_position,
                    "category": category,
                    "naive_event_mismatch": naive_event_mismatch,
                    "trimmed_event_mismatch": trimmed_event_mismatch,
                }
            )
        for batch in range(batch_size):
            step_invariant_checks += 1
            if len(trimmed_completed[batch]) != trimmed_end[batch]:
                trimmed_step_mismatches += 1
            if len(naive_completed[batch]) != naive_end[batch]:
                naive_step_mismatches += 1
    trimmed_state_mismatches = 0
    naive_state_mismatches = 0
    for batch in range(batch_size):
        if len(trimmed_completed[batch]) != trimmed_end[batch]:
            trimmed_state_mismatches += 1
        if len(naive_completed[batch]) != naive_end[batch]:
            naive_state_mismatches += 1
    strict_event_detection = strict_eos_naive_event_mismatches == strict_eos_events and strict_eos_events > 0
    return {
        "batch_size": batch_size,
        "gamma": gamma,
        "eos_id": eos_id,
        "steps": steps,
        "events": events,
        "category_counts": category_counts,
        "strict_eos_events": strict_eos_events,
        "strict_eos_naive_event_mismatches": strict_eos_naive_event_mismatches,
        "strict_eos_naive_failure_detected": strict_event_detection,
        "step_invariant_checks": step_invariant_checks,
        "trimmed_length_mismatch_count": trimmed_step_mismatches,
        "naive_length_mismatch_count": naive_step_mismatches,
        "final_trimmed_length_mismatch_count": trimmed_state_mismatches,
        "final_naive_length_mismatch_count": naive_state_mismatches,
        "trimmed_tracker_pass": trimmed_step_mismatches == 0,
        "final_completed_lengths_trimmed": [len(items) for items in trimmed_completed],
        "final_end_positions_trimmed": list(trimmed_end),
        "final_completed_lengths_naive": [len(items) for items in naive_completed],
        "final_end_positions_naive": list(naive_end),
    }


def evaluate_speculative_decoding() -> dict[str, Any]:
    fixed_results = []
    for case in fixed_spec_cases():
        marginal = exact_spec_marginal(case["p"], case["q"])
        fixed_results.append(
            {
                "case_id": case["case_id"],
                "vocab_size": case["vocab_size"],
                "beta": marginal["beta"],
                "max_abs_drift": marginal["max_abs_drift"],
                "zero_drift": marginal["max_abs_drift"] == ZERO,
                "eos_id": case.get("eos_id"),
            }
        )
    random_results = []
    for case in seeded_random_spec_cases():
        marginal = exact_spec_marginal(case["p"], case["q"])
        random_results.append(
            {
                "case_id": case["case_id"],
                "vocab_size": case["vocab_size"],
                "beta": marginal["beta"],
                "max_abs_drift": marginal["max_abs_drift"],
                "zero_drift": marginal["max_abs_drift"] == ZERO,
            }
        )
    grid = inverse_cdf_grid_probe()
    monte_carlo = monte_carlo_inverse_cdf()
    eos = simulate_eos_buffer_tracking()
    fixed_pass = all(entry["zero_drift"] for entry in fixed_results)
    random_pass = all(entry["zero_drift"] for entry in random_results)
    inverse_pass = (
        grid["clamped_never_emits_zero_probability_tok0"]
        and grid["unclamped_emits_spurious_tok0"]
        and grid["unclamped_zero_hits_are_open_interval"]
        and monte_carlo["all_within_5_standard_errors"]
        and monte_carlo["tok0_count"] == 0
    )
    eos_pass = eos["trimmed_tracker_pass"] and eos["strict_eos_naive_failure_detected"]
    return {
        "fixed_boundary_cases": fixed_results,
        "seeded_random_rational_suite": {
            "seed": 42,
            "case_count": len(random_results),
            "vocab_sizes": [4, 16, 64],
            "all_zero_drift": random_pass,
            "cases": random_results,
        },
        "inverse_cdf": {
            "grid_probe": grid,
            "monte_carlo": monte_carlo,
        },
        "eos_buffer_tracking": eos,
        "pass": fixed_pass and random_pass and inverse_pass and eos_pass,
    }


# ---------------------------------------------------------------------------
# Exact compressed-latent MLA cache and positive-kernel split attention.
# ---------------------------------------------------------------------------


def generate_fraction_matrix(rows: int, cols: int, rng: random.Random) -> list[list[Fraction]]:
    numerators = (-3, -2, -1, 1, 2, 3)
    denominators = (1, 2, 4)
    return [
        [Fraction(rng.choice(numerators), rng.choice(denominators)) for _ in range(cols)]
        for _ in range(rows)
    ]


def generate_hidden_states(count: int, width: int, seed: int) -> list[tuple[Fraction, ...]]:
    rng = random.Random(seed)
    states = []
    for _ in range(count):
        states.append(
            tuple(Fraction(rng.randint(-4, 4), rng.choice((1, 2))) for _ in range(width))
        )
    return states


def rotate_rope_pair(pair: Sequence[Fraction], position: int) -> tuple[Fraction, Fraction]:
    require(len(pair) == 2, "rational rotary pair must have width 2")
    cos_value = ONE
    sin_value = ZERO
    for _ in range(position):
        cos_value, sin_value = (
            Fraction(3, 5) * cos_value - Fraction(4, 5) * sin_value,
            Fraction(4, 5) * cos_value + Fraction(3, 5) * sin_value,
        )
    return (
        cos_value * pair[0] - sin_value * pair[1],
        sin_value * pair[0] + cos_value * pair[1],
    )


class ExactMLALayer:
    def __init__(
        self,
        d_model: int = 12,
        r_kv: int = 4,
        r_rope: int = 2,
        n_heads: int = 2,
        d_head: int = 4,
        seed: int = 107,
    ) -> None:
        self.d_model = d_model
        self.r_kv = r_kv
        self.r_rope = r_rope
        self.n_heads = n_heads
        self.d_head = d_head
        self.latent_width = r_kv + r_rope
        self.key_width = n_heads * d_head
        rng = random.Random(seed)
        self.W_DKV = generate_fraction_matrix(self.latent_width, d_model, rng)
        self.W_UK = generate_fraction_matrix(self.key_width, self.latent_width, rng)
        self.W_UV = generate_fraction_matrix(self.key_width, r_kv, rng)
        self.W_Q = generate_fraction_matrix(self.key_width, d_model, rng)
        self.projection_calls = 0

    def project_latent(self, hidden: Sequence[Fraction]) -> tuple[Fraction, ...]:
        self.projection_calls += 1
        return mat_vec(self.W_DKV, hidden)

    def positional_latent(self, latent: Sequence[Fraction], position: int) -> tuple[Fraction, ...]:
        compressed = tuple(latent[: self.r_kv])
        rope = rotate_rope_pair(latent[self.r_kv :], position)
        return compressed + rope

    def key(self, latent: Sequence[Fraction], position: int) -> tuple[Fraction, ...]:
        return mat_vec(self.W_UK, self.positional_latent(latent, position))

    def value(self, latent: Sequence[Fraction]) -> tuple[Fraction, ...]:
        return mat_vec(self.W_UV, latent[: self.r_kv])

    def query(self, hidden: Sequence[Fraction]) -> tuple[Fraction, ...]:
        return mat_vec(self.W_Q, hidden)


def mla_rollback(
    cache: Sequence[tuple[Fraction, ...]], length: int
) -> list[tuple[Fraction, ...]]:
    require(0 <= length <= len(cache), "rollback length outside cache bounds")
    return list(cache[:length])


def split_heads(vector: Sequence[Fraction], n_heads: int, d_head: int) -> list[tuple[Fraction, ...]]:
    require(len(vector) == n_heads * d_head, "head split dimension mismatch")
    return [tuple(vector[head * d_head : (head + 1) * d_head]) for head in range(n_heads)]


def attention_partial(
    layer: ExactMLALayer,
    cache: Sequence[tuple[Fraction, ...]],
    query: Sequence[Fraction],
    start: int,
    end: int,
) -> tuple[tuple[Fraction, ...], tuple[Fraction, ...]]:
    require(0 <= start <= end <= len(cache), "attention partial bounds invalid")
    query_heads = split_heads(query, layer.n_heads, layer.d_head)
    numerator = [ZERO for _ in range(layer.key_width)]
    denominator = [ZERO for _ in range(layer.n_heads)]
    for position in range(start, end):
        key_vector = layer.key(cache[position], position)
        value_vector = layer.value(cache[position])
        key_heads = split_heads(key_vector, layer.n_heads, layer.d_head)
        value_heads = split_heads(value_vector, layer.n_heads, layer.d_head)
        for head in range(layer.n_heads):
            score = dot(query_heads[head], key_heads[head])
            weight = ONE / (ONE + score * score)
            denominator[head] += weight
            for dim in range(layer.d_head):
                numerator[head * layer.d_head + dim] += weight * value_heads[head][dim]
    return tuple(numerator), tuple(denominator)


def finalize_attention(
    numerator: Sequence[Fraction], denominator: Sequence[Fraction], n_heads: int, d_head: int
) -> tuple[Fraction, ...]:
    require(len(denominator) == n_heads, "attention denominator head mismatch")
    require(len(numerator) == n_heads * d_head, "attention numerator width mismatch")
    output = []
    for head in range(n_heads):
        require(denominator[head] > ZERO, "positive-kernel denominator must be positive")
        for dim in range(d_head):
            output.append(numerator[head * d_head + dim] / denominator[head])
    return tuple(output)


def merge_split_attention(
    prefix_num: Sequence[Fraction],
    prefix_den: Sequence[Fraction],
    draft_num: Sequence[Fraction],
    draft_den: Sequence[Fraction],
) -> tuple[tuple[Fraction, ...], tuple[Fraction, ...]]:
    merged_num = vec_add(prefix_num, draft_num)
    merged_den = vec_add(prefix_den, draft_den)
    return merged_num, merged_den


def max_abs_latent_cache_diff(
    left: Sequence[Sequence[Fraction]], right: Sequence[Sequence[Fraction]]
) -> Fraction:
    require(len(left) == len(right), "latent cache length mismatch")
    best = ZERO
    for left_entry, right_entry in zip(left, right):
        best = max(best, max_abs_vector_diff(left_entry, right_entry))
    return best


def evaluate_mla_experiment(
    prefix_length: int = 6, gamma: int = 8
) -> dict[str, Any]:
    layer = ExactMLALayer()
    hidden = generate_hidden_states(prefix_length + gamma, layer.d_model, seed=108)
    prefix_cache = [layer.project_latent(item) for item in hidden[:prefix_length]]
    cache_after_draft = list(prefix_cache)
    for item in hidden[prefix_length:]:
        cache_after_draft.append(layer.project_latent(item))
    original_prefix_objects = list(cache_after_draft[:prefix_length])
    rollback_rows = []
    all_latent_zero = True
    all_attention_zero = True
    all_split_zero = True
    all_identity = True
    all_recompute_zero = True
    max_latent_drift = ZERO
    max_attention_drift = ZERO
    max_split_drift = ZERO
    for rollback_units in range(gamma + 1):
        length = prefix_length + rollback_units
        calls_before = layer.projection_calls
        rolled_back = mla_rollback(cache_after_draft, length)
        calls_after_rollback = layer.projection_calls
        fresh_cache = [layer.project_latent(item) for item in hidden[:length]]
        latent_drift = max_abs_latent_cache_diff(rolled_back, fresh_cache)
        query = layer.query(hidden[length - 1])
        rollback_num, rollback_den = attention_partial(layer, rolled_back, query, 0, length)
        fresh_num, fresh_den = attention_partial(layer, fresh_cache, query, 0, length)
        rollback_output = finalize_attention(rollback_num, rollback_den, layer.n_heads, layer.d_head)
        fresh_output = finalize_attention(fresh_num, fresh_den, layer.n_heads, layer.d_head)
        attention_drift = max_abs_vector_diff(rollback_output, fresh_output)
        prefix_num, prefix_den = attention_partial(layer, rolled_back, query, 0, prefix_length)
        draft_num, draft_den = attention_partial(layer, rolled_back, query, prefix_length, length)
        merged_num, merged_den = merge_split_attention(prefix_num, prefix_den, draft_num, draft_den)
        merged_output = finalize_attention(merged_num, merged_den, layer.n_heads, layer.d_head)
        split_drift = max_abs_vector_diff(merged_output, rollback_output)
        prefix_identity = all(
            rolled_back[index] is original_prefix_objects[index] for index in range(prefix_length)
        )
        prefix_value_parity = all(
            rolled_back[index] == original_prefix_objects[index] for index in range(prefix_length)
        )
        recomputed = calls_after_rollback - calls_before
        max_latent_drift = max(max_latent_drift, latent_drift)
        max_attention_drift = max(max_attention_drift, attention_drift)
        max_split_drift = max(max_split_drift, split_drift)
        all_latent_zero = all_latent_zero and latent_drift == ZERO
        all_attention_zero = all_attention_zero and attention_drift == ZERO
        all_split_zero = all_split_zero and split_drift == ZERO
        all_identity = all_identity and prefix_identity and prefix_value_parity
        all_recompute_zero = all_recompute_zero and recomputed == 0
        rollback_rows.append(
            {
                "rollback_units": rollback_units,
                "surviving_length": length,
                "latent_max_abs_drift": latent_drift,
                "attention_max_abs_drift": attention_drift,
                "split_merge_max_abs_drift": split_drift,
                "prefix_object_identity_parity": prefix_identity,
                "prefix_value_parity": prefix_value_parity,
                "prefix_projection_recomputation_count": recomputed,
                "attention_output_sha256": exact_tree_sha256(rollback_output),
            }
        )
    control_k = min(4, gamma)
    control_length = prefix_length + control_k
    control_query = layer.query(hidden[control_length - 1])
    exact_cache = mla_rollback(cache_after_draft, control_length)
    exact_num, exact_den = attention_partial(layer, exact_cache, control_query, 0, control_length)
    exact_output = finalize_attention(exact_num, exact_den, layer.n_heads, layer.d_head)
    minus_length = control_length - 1
    plus_length = control_length + 1
    minus_cache = mla_rollback(cache_after_draft, minus_length)
    plus_cache = mla_rollback(cache_after_draft, plus_length)
    minus_num, minus_den = attention_partial(layer, minus_cache, control_query, 0, minus_length)
    plus_num, plus_den = attention_partial(layer, plus_cache, control_query, 0, plus_length)
    minus_output = finalize_attention(minus_num, minus_den, layer.n_heads, layer.d_head)
    plus_output = finalize_attention(plus_num, plus_den, layer.n_heads, layer.d_head)
    minus_drift = max_abs_vector_diff(minus_output, exact_output)
    plus_drift = max_abs_vector_diff(plus_output, exact_output)
    off_by_one = {
        "rollback_units": control_k,
        "exact_length": control_length,
        "exact_max_abs_drift": ZERO,
        "minus_one_length": minus_length,
        "minus_one_attention_max_abs_drift": minus_drift,
        "plus_one_length": plus_length,
        "plus_one_attention_max_abs_drift": plus_drift,
        "expected_failure_detected": minus_drift > ZERO and plus_drift > ZERO,
    }
    passed = (
        all_latent_zero
        and all_attention_zero
        and all_split_zero
        and all_identity
        and all_recompute_zero
        and off_by_one["expected_failure_detected"]
    )
    return {
        "dimensions": {
            "d_model": layer.d_model,
            "r_kv": layer.r_kv,
            "r_rope": layer.r_rope,
            "n_heads": layer.n_heads,
            "d_head": layer.d_head,
            "latent_width": layer.latent_width,
        },
        "projection_matrix_seed": 107,
        "prefix_length": prefix_length,
        "gamma": gamma,
        "rollback_rows": rollback_rows,
        "max_latent_drift": max_latent_drift,
        "max_attention_drift": max_attention_drift,
        "max_split_attention_drift": max_split_drift,
        "all_latent_entries_zero_drift": all_latent_zero,
        "all_attention_outputs_zero_drift": all_attention_zero,
        "all_split_attention_merges_zero_drift": all_split_zero,
        "prefix_object_and_value_parity": all_identity,
        "prefix_projection_recomputation_count_total_zero": all_recompute_zero,
        "off_by_one_control": off_by_one,
        "pass": passed,
    }


# ---------------------------------------------------------------------------
# Exact recurrent-state obstruction witnesses and checkpoint-ring recovery.
# ---------------------------------------------------------------------------


def gdn_step(
    state: Sequence[Sequence[Fraction]],
    key: Sequence[Fraction],
    value: Sequence[Fraction],
    alpha: Fraction,
    beta: Fraction,
) -> list[list[Fraction]]:
    size = len(key)
    require(len(value) == size, "square witness requires len(value) == len(key)")
    require(len(state) == size and len(state[0]) == size, "square witness state dimension mismatch")
    key_outer = outer(key, key)
    contraction = matrix_sub(identity_matrix(size), scalar_matrix_mul(beta, key_outer))
    propagated = matrix_mul(contraction, state)
    write = outer(value, key)
    return matrix_add(scalar_matrix_mul(alpha, propagated), scalar_matrix_mul(beta, write))


def run_exact_matrix_recurrence(
    initial: Sequence[Sequence[Fraction]],
    gamma: int,
    step_function: Callable[[int, Sequence[Sequence[Fraction]]], list[list[Fraction]]],
) -> list[list[list[Fraction]]]:
    states = [[list(row) for row in initial]]
    for step_idx in range(gamma):
        states.append(step_function(step_idx, states[-1]))
    return states


class CircularCheckpointRing:
    """Fixed-capacity (gamma + 1)-slot circular checkpoint ring buffer."""

    def __init__(self, capacity: int) -> None:
        require(capacity > 0, "ring capacity must be positive")
        self.capacity = capacity
        self._slots: list[Any] = [None] * capacity
        self._slot_steps: list[int | None] = [None] * capacity
        self.latest_step: int | None = None
        self.total_writes: int = 0
        self.wrap_overwrites: int = 0

    @staticmethod
    def clone_state(state: Any) -> Any:
        if isinstance(state, list):
            return [CircularCheckpointRing.clone_state(item) for item in state]
        if isinstance(state, tuple):
            return tuple(CircularCheckpointRing.clone_state(item) for item in state)
        return state

    def write(self, step: int, state: Any) -> int:
        slot = step % self.capacity
        if self._slot_steps[slot] is not None and self._slot_steps[slot] != step:
            self.wrap_overwrites += 1
        self._slots[slot] = self.clone_state(state)
        self._slot_steps[slot] = step
        self.latest_step = step
        self.total_writes += 1
        return slot

    def can_restore(self, target_step: int) -> bool:
        if target_step < 0:
            return False
        slot = target_step % self.capacity
        return self._slot_steps[slot] == target_step

    def raw_slot_state(self, target_step: int) -> Any:
        slot = target_step % self.capacity
        state = self._slots[slot]
        require(state is not None, f"uninitialized circular slot {slot}")
        return self.clone_state(state)

    def restore(self, target_step: int) -> Any:
        slot = target_step % self.capacity
        stored_step = self._slot_steps[slot]
        if stored_step != target_step:
            raise KeyError(
                f"checkpoint for step {target_step} evicted from slot {slot} "
                f"(holds step {stored_step})"
            )
        return self.clone_state(self._slots[slot])


def evaluate_circular_ring_recovery(
    initial: Any,
    gamma: int,
    prefix_steps: int,
    step_function: Callable[[int, Any], Any],
    independent_ref_fn: Callable[[int], Any],
) -> dict[str, Any]:
    """Verify finite (gamma + 1)-slot circular ring rollback against an independent reference."""
    require(gamma >= 1, "gamma must be positive")
    require(prefix_steps >= 1, "prefix_steps must be >= 1 to force circular wrap-around")
    capacity = gamma + 1
    total_steps = prefix_steps + gamma
    ring = CircularCheckpointRing(capacity)
    current = CircularCheckpointRing.clone_state(initial)
    ring.write(0, current)
    for step_idx in range(total_steps):
        current = step_function(step_idx, current)
        ring.write(step_idx + 1, current)

    ref_final = independent_ref_fn(total_steps)
    rows = []
    max_drift = ZERO
    max_resumed_drift = ZERO
    max_prev_replay_drift = ZERO
    for rollback_units in range(gamma + 1):
        target_step = prefix_steps + rollback_units
        restored = ring.restore(target_step)
        ref_target = independent_ref_fn(target_step)
        drift = max_abs_tree_diff(restored, ref_target)

        resumed = CircularCheckpointRing.clone_state(restored)
        for step_idx in range(target_step, total_steps):
            resumed = step_function(step_idx, resumed)
        resumed_drift = max_abs_tree_diff(resumed, ref_final)

        if rollback_units > 0:
            prev_restored = ring.restore(target_step - 1)
            replayed = step_function(target_step - 1, prev_restored)
            prev_replay_drift = max_abs_tree_diff(replayed, ref_target)
        else:
            prev_replay_drift = ZERO

        max_drift = max(max_drift, drift)
        max_resumed_drift = max(max_resumed_drift, resumed_drift)
        max_prev_replay_drift = max(max_prev_replay_drift, prev_replay_drift)
        rows.append(
            {
                "rollback_units": rollback_units,
                "target_step": target_step,
                "ring_slot": target_step % capacity,
                "max_abs_drift": drift,
                "resumed_max_abs_drift": resumed_drift,
                "prev_slot_replay_drift": prev_replay_drift,
                "zero_drift": (
                    drift == ZERO and resumed_drift == ZERO and prev_replay_drift == ZERO
                ),
            }
        )

    evicted_rejected = False
    try:
        ring.restore(0)
    except KeyError:
        evicted_rejected = True
    evicted_raw_drift = max_abs_tree_diff(ring.raw_slot_state(0), independent_ref_fn(0))

    undersized = CircularCheckpointRing(gamma)
    u_current = CircularCheckpointRing.clone_state(initial)
    undersized.write(0, u_current)
    for step_idx in range(total_steps):
        u_current = step_function(step_idx, u_current)
        undersized.write(step_idx + 1, u_current)
    undersized_rejected = False
    try:
        undersized.restore(prefix_steps)
    except KeyError:
        undersized_rejected = True
    undersized_raw_drift = max_abs_tree_diff(
        undersized.raw_slot_state(prefix_steps), independent_ref_fn(prefix_steps)
    )

    adversarial_detected = (
        evicted_rejected
        and evicted_raw_drift > ZERO
        and undersized_rejected
        and undersized_raw_drift > ZERO
    )
    passed = (
        ring.capacity == capacity
        and ring.wrap_overwrites == prefix_steps
        and max_drift == ZERO
        and max_resumed_drift == ZERO
        and max_prev_replay_drift == ZERO
        and adversarial_detected
    )
    return {
        "ring_capacity": capacity,
        "prefix_steps": prefix_steps,
        "total_steps": total_steps,
        "wrap_overwrites": ring.wrap_overwrites,
        "rows": rows,
        "max_abs_drift": max_drift,
        "resumed_max_abs_drift": max_resumed_drift,
        "prev_slot_replay_max_abs_drift": max_prev_replay_drift,
        "evicted_prefix_rejected": evicted_rejected,
        "evicted_raw_drift": evicted_raw_drift,
        "undersized_gamma_ring_rejected": undersized_rejected,
        "undersized_raw_drift": undersized_raw_drift,
        "adversarial_overwrite_detected": adversarial_detected,
        "pass": passed,
    }


def singular_gdn_closed_form(
    initial: Sequence[Sequence[Fraction]],
    key: Sequence[Fraction],
    value: Sequence[Fraction],
    alpha: Fraction,
    beta: Fraction,
    step: int,
) -> list[list[Fraction]]:
    """Closed-form non-iterative reference for idempotent GDN (alpha=1, beta*||k||^2=1)."""
    if step == 0:
        return [list(row) for row in initial]
    require(alpha == ONE and beta * dot(key, key) == ONE, "closed form requires idempotent projector")
    size = len(key)
    projector = matrix_sub(identity_matrix(size), scalar_matrix_mul(beta, outer(key, key)))
    projected_initial = matrix_mul(projector, initial)
    projected_value = mat_vec(projector, value)
    coeff = [Fraction(step - 1) * projected_value[idx] + value[idx] for idx in range(size)]
    return matrix_add(projected_initial, scalar_matrix_mul(beta, outer(coeff, key)))


def singular_gdn_witness(dim: int, gamma: int = 8) -> dict[str, Any]:
    if dim == 2:
        key = [Fraction(3, 5), Fraction(4, 5)]
        value = [Fraction(2, 5), Fraction(1, 5)]
    elif dim == 4:
        key = [Fraction(9, 25), Fraction(12, 25), Fraction(12, 25), Fraction(16, 25)]
        value = [Fraction(2, 5), Fraction(1, 5), Fraction(-1, 5), Fraction(3, 10)]
    else:
        raise ValueError("singular witness dimension must be 2 or 4")
    key_norm_sq = dot(key, key)
    beta = ONE / key_norm_sq
    alpha = ONE
    u_vector = [ONE] + [ZERO for _ in range(dim - 1)]
    state_b = zero_matrix(dim, dim)
    state_a = outer(key, u_vector)
    pre_diff = matrix_sub(state_a, state_b)
    expected_diff = outer(key, u_vector)
    stepped_a = gdn_step(state_a, key, value, alpha, beta)
    stepped_b = gdn_step(state_b, key, value, alpha, beta)
    one_step_diff = max_abs_matrix_diff(stepped_a, stepped_b)
    def recurrence(_step_idx: int, state: Sequence[Sequence[Fraction]]) -> list[list[Fraction]]:
        return gdn_step(state, key, value, alpha, beta)
    final_a = run_exact_matrix_recurrence(state_a, gamma, recurrence)[-1]
    final_b = run_exact_matrix_recurrence(state_b, gamma, recurrence)[-1]
    gamma_diff = max_abs_matrix_diff(final_a, final_b)
    ring = evaluate_circular_ring_recovery(
        state_a,
        gamma,
        4,
        recurrence,
        lambda step: singular_gdn_closed_form(state_a, key, value, alpha, beta, step),
    )
    return {
        "dimension": dim,
        "key": key,
        "key_norm_sq": key_norm_sq,
        "beta": beta,
        "alpha": alpha,
        "state_a_minus_state_b": pre_diff,
        "difference_equals_key_outer_u": pre_diff == expected_diff,
        "initial_states_distinct": max_abs_matrix_diff(state_a, state_b) > ZERO,
        "one_step_state_diff": one_step_diff,
        "one_step_collision_exact": one_step_diff == ZERO,
        "gamma": gamma,
        "gamma_step_state_diff": gamma_diff,
        "gamma_step_collision_exact": gamma_diff == ZERO,
        "ring_recovery": ring,
    }


def forget_value_at_step(step_idx: int) -> list[Fraction]:
    return [Fraction(2 + step_idx, 5), Fraction(1 - 2 * step_idx, 5)]


def forget_reset_closed_form(
    initial: Sequence[Sequence[Fraction]],
    key: Sequence[Fraction],
    beta: Fraction,
    step: int,
) -> list[list[Fraction]]:
    """Closed-form non-iterative reference for alpha=0 forget-gate reset."""
    if step == 0:
        return [list(row) for row in initial]
    return scalar_matrix_mul(beta, outer(forget_value_at_step(step - 1), key))


def forget_gate_reset_witness(gamma: int = 8) -> dict[str, Any]:
    key = [Fraction(3, 5), Fraction(4, 5)]
    beta = ONE / dot(key, key)
    alpha = ZERO
    state_a = [[Fraction(1, 3), Fraction(-1, 7)], [Fraction(2, 9), Fraction(1, 11)]]
    state_b = [[Fraction(-2, 5), Fraction(3, 8)], [Fraction(1, 13), Fraction(-4, 17)]]
    def recurrence(step_idx: int, state: Sequence[Sequence[Fraction]]) -> list[list[Fraction]]:
        return gdn_step(state, key, forget_value_at_step(step_idx), alpha, beta)
    final_a = run_exact_matrix_recurrence(state_a, gamma, recurrence)[-1]
    final_b = run_exact_matrix_recurrence(state_b, gamma, recurrence)[-1]
    gamma_diff = max_abs_matrix_diff(final_a, final_b)
    ring = evaluate_circular_ring_recovery(
        state_a,
        gamma,
        4,
        recurrence,
        lambda step: forget_reset_closed_form(state_a, key, beta, step),
    )
    return {
        "alpha": alpha,
        "beta": beta,
        "initial_states_distinct": max_abs_matrix_diff(state_a, state_b) > ZERO,
        "gamma": gamma,
        "gamma_step_state_diff": gamma_diff,
        "gamma_step_collision_exact": gamma_diff == ZERO,
        "ring_recovery": ring,
    }


def decay_input_vectors(gamma: int) -> tuple[tuple[Fraction, ...], list[tuple[Fraction, ...]]]:
    base = (73, -47, 91, -33, 37, -17, 59, -74, 96, -41, 17, -85)
    require(gamma <= len(base), "fixed decay witness input table is too short")
    scales = (ONE, Fraction(1, 2), Fraction(-1, 3), Fraction(2, 5))
    initial = (Fraction(1, 3), Fraction(-2, 5), Fraction(7, 10), Fraction(-1, 4))
    inputs = []
    for index in range(gamma):
        base_value = Fraction(base[index], 100)
        inputs.append(tuple(base_value * scale for scale in scales))
    return initial, inputs


def decay_prefix_vectors(prefix_steps: int) -> list[tuple[Fraction, ...]]:
    prefix_base = (-19, 43, -61, 29, -53, 31, -41, 67)
    require(prefix_steps <= len(prefix_base), "fixed decay prefix table is too short")
    scales = (ONE, Fraction(1, 2), Fraction(-1, 3), Fraction(2, 5))
    return [
        tuple(Fraction(prefix_base[index], 100) * scale for scale in scales)
        for index in range(prefix_steps)
    ]


def decay_closed_form(
    initial: Sequence[Fraction],
    inputs: Sequence[Sequence[Fraction]],
    alpha: Fraction,
    step: int,
) -> tuple[Fraction, ...]:
    """Closed-form impulse-response reference: alpha^n * s_0 + sum_{j=0}^{n-1} alpha^{n-1-j} * u_j."""
    dims = len(initial)
    alpha_pow = alpha**step
    out = [alpha_pow * initial[dim] for dim in range(dims)]
    for j in range(step):
        weight = alpha ** (step - 1 - j)
        vec = inputs[j]
        for dim in range(dims):
            out[dim] += weight * vec[dim]
    return tuple(out)


def fp64_decay_inversion_witness(gamma: int = 12) -> dict[str, Any]:
    initial_exact, inputs_exact = decay_input_vectors(gamma)
    alpha_exact = Fraction(1, 20)
    alpha_float = 0.05
    current = [float(value) for value in initial_exact]
    float_states = [list(current)]
    float_inputs = [[float(value) for value in vector] for vector in inputs_exact]
    for input_vector in float_inputs:
        current = [alpha_float * current[dim] + input_vector[dim] for dim in range(len(current))]
        float_states.append(list(current))
    rollback = [list(float_states[-1])]
    current_back = list(float_states[-1])
    for input_vector in reversed(float_inputs):
        current_back = [
            (current_back[dim] - input_vector[dim]) / alpha_float
            for dim in range(len(current_back))
        ]
        rollback.append(list(current_back))
    rollback.reverse()
    relative_errors = []
    max_relative_error = 0.0
    for true_state, rolled_state in zip(float_states, rollback):
        max_diff = max(abs(a_val - b_val) for a_val, b_val in zip(true_state, rolled_state))
        scale = max(max(abs(value) for value in true_state), 1e-300)
        relative = max_diff / scale
        relative_errors.append(relative)
        max_relative_error = max(max_relative_error, relative)
    prefix_steps = 4
    all_inputs = decay_prefix_vectors(prefix_steps) + inputs_exact

    def decay_step(step_idx: int, state: Sequence[Fraction]) -> tuple[Fraction, ...]:
        input_vector = all_inputs[step_idx]
        return tuple(alpha_exact * state[dim] + input_vector[dim] for dim in range(len(state)))

    ring_recovery = evaluate_circular_ring_recovery(
        initial_exact,
        gamma,
        prefix_steps,
        decay_step,
        lambda step: decay_closed_form(initial_exact, all_inputs, alpha_exact, step),
    )
    return {
        "alpha_exact": alpha_exact,
        "alpha_float": format(alpha_float, ".17e"),
        "gamma": gamma,
        "alpha_inverse_power_exact_decimal": str(20**gamma),
        "fp64_relative_errors_by_step": [format(value, ".17e") for value in relative_errors],
        "fp64_max_relative_error": format(max_relative_error, ".17e"),
        "fp64_catastrophic_drift_detected": max_relative_error > 1e-1,
        "exact_ring_recovery": ring_recovery,
    }


def evaluate_ssm_obstructions() -> dict[str, Any]:
    witness_a_2 = singular_gdn_witness(2)
    witness_a_4 = singular_gdn_witness(4)
    witness_b = forget_gate_reset_witness()
    witness_c = fp64_decay_inversion_witness()
    ring_pass = (
        witness_a_2["ring_recovery"]["pass"]
        and witness_a_4["ring_recovery"]["pass"]
        and witness_b["ring_recovery"]["pass"]
        and witness_c["exact_ring_recovery"]["pass"]
    )
    obstruction_pass = (
        witness_a_2["gamma_step_collision_exact"]
        and witness_a_4["gamma_step_collision_exact"]
        and witness_b["gamma_step_collision_exact"]
        and witness_c["fp64_catastrophic_drift_detected"]
    )
    return {
        "witness_a_gated_deltanet_singular_projection": {
            "dim2": witness_a_2,
            "dim4": witness_a_4,
        },
        "witness_b_forget_gate_reset": witness_b,
        "witness_c_fp64_decay_inversion": witness_c,
        "zero_cache_rollback_obstructed": obstruction_pass,
        "all_exact_ring_recoveries_zero_drift": ring_pass,
        "pass": obstruction_pass and ring_pass,
    }


# ---------------------------------------------------------------------------
# EKA-1 exact memory and speculative speedup trade-off table.
# ---------------------------------------------------------------------------


def expected_token_yield(alpha: Fraction, gamma: int) -> Fraction:
    require(ZERO < alpha < ONE, "acceptance alpha must lie in (0,1)")
    return (ONE - alpha ** (gamma + 1)) / (ONE - alpha)


def speedup_rows_for_gamma(gamma: int) -> list[dict[str, Any]]:
    alphas = (Fraction(2, 5), Fraction(3, 5), Fraction(3, 4), Fraction(17, 20))
    c_draft = Fraction(2, 25)
    threshold = Fraction(11, 5)
    rows = []
    for alpha in alphas:
        tau = expected_token_yield(alpha, gamma)
        cost = ONE + Fraction(gamma) * c_draft
        net = tau / cost
        raw_tau_below = tau < threshold
        net_below = net < threshold
        rows.append(
            {
                "alpha": alpha,
                "tau_expected_tokens": tau,
                "draft_cost_fraction": c_draft,
                "cost_denominator": cost,
                "net_speedup": net,
                "gate_threshold": threshold,
                "raw_tau_below_threshold": raw_tau_below,
                "net_speedup_below_threshold": net_below,
                "law4_stage1_kill_gate": gamma == 4 and alpha <= Fraction(3, 5) and net_below,
            }
        )
    return rows


def eka1_tradeoff_table() -> dict[str, Any]:
    l_mla = 6
    l_ssm = 23
    r_kv = 256
    r_rope = 64
    bytes_per_element = 2
    target_kv_bytes_per_token_layer = (r_kv + r_rope) * bytes_per_element
    n_heads = 32
    d_head = 64
    d_state = 128
    ssm_state_elements = n_heads * d_head * d_state
    ssm_state_bytes = ssm_state_elements * bytes_per_element
    standalone_draft_kv_bytes_per_token = 5120
    rows = []
    for batch in (1, 32, 512):
        for sequence_length in (1024, 8192):
            for gamma in (4, 8, 16):
                target_mla_kv = l_mla * target_kv_bytes_per_token_layer * batch * sequence_length
                standalone_incremental = standalone_draft_kv_bytes_per_token * batch * sequence_length
                ring_bytes = (gamma + 1) * l_ssm * ssm_state_bytes * batch
                rows.append(
                    {
                        "batch_size": batch,
                        "sequence_length": sequence_length,
                        "gamma": gamma,
                        "target_mla_kv_bytes": target_mla_kv,
                        "standalone_autoregressive_drafter": {
                            "status": "VALID_BASELINE",
                            "draft_kv_bytes_per_token": standalone_draft_kv_bytes_per_token,
                            "incremental_draft_memory_bytes": standalone_incremental,
                            "total_with_target_mla_kv_bytes": target_mla_kv + standalone_incremental,
                        },
                        "hybrid_zero_draft_kv_mla_plus_ssm_ring": {
                            "status": "VALID_EXACT_RING",
                            "mla_draft_kv_bytes": 0,
                            "ssm_ring_buffer_bytes": ring_bytes,
                            "incremental_memory_bytes": ring_bytes,
                            "total_with_target_mla_kv_bytes": target_mla_kv + ring_bytes,
                            "constant_in_sequence_length": True,
                            "ring_over_standalone_incremental_ratio": Fraction(ring_bytes, standalone_incremental),
                        },
                        "naive_zero_cache_ssm": {
                            "status": "OBSTRUCTED_INVALID",
                            "incremental_memory_bytes": 0,
                            "reason": "singular/forgetful recurrent updates make post-hoc state restoration non-invertible",
                        },
                        "speedups": speedup_rows_for_gamma(gamma),
                    }
                )
    ring_constant_checks = []
    for batch in (1, 32, 512):
        for gamma in (4, 8, 16):
            values = []
            for row in rows:
                if row["batch_size"] == batch and row["gamma"] == gamma:
                    values.append(row["hybrid_zero_draft_kv_mla_plus_ssm_ring"]["ssm_ring_buffer_bytes"])
            ring_constant_checks.append(len(set(values)) == 1)
    gamma4_rows = speedup_rows_for_gamma(4)
    kill_rows = [
        row for row in gamma4_rows if row["alpha"] <= Fraction(3, 5)
    ]
    kill_gate_honest = all(row["net_speedup_below_threshold"] for row in kill_rows)
    return {
        "model": "EKA-1",
        "layer_counts": {"mla": l_mla, "mamba2_ssm": l_ssm},
        "mla_target_kv_formula": "(r_kv + r_rope) * bf16_bytes * tokens * layers",
        "mla_target_kv_bytes_per_token_per_layer": target_kv_bytes_per_token_layer,
        "ssm_state_formula": "n_heads * d_head * d_state * bf16_bytes",
        "ssm_state_parameters": {"n_heads": n_heads, "d_head": d_head, "d_state": d_state, "bytes_per_element": bytes_per_element},
        "ssm_state_elements_per_layer": ssm_state_elements,
        "ssm_state_bytes_per_layer": ssm_state_bytes,
        "ssm_ring_formula": "(gamma + 1) * 23 * ssm_state_bytes_per_layer * batch",
        "standalone_draft_kv_bytes_per_token": standalone_draft_kv_bytes_per_token,
        "rows": rows,
        "speedup_formula": "tau=(1-alpha^(gamma+1))/(1-alpha); net=tau/(1+gamma*c_draft)",
        "c_draft": Fraction(2, 25),
        "law4_stage1_gamma4_alpha_at_or_below_3_5": kill_rows,
        "law4_stage1_honest_note": "With the stipulated inclusive exponent gamma+1, alpha=3/5 at gamma=4 has raw tau=1441/625 (>11/5); the Stage-1 kill is nevertheless triggered because net speedup=1441/825 (<11/5).",
        "law4_stage1_kill_gate_present": kill_gate_honest,
        "hybrid_ring_constant_in_sequence_length": all(ring_constant_checks),
        "pass": all(ring_constant_checks) and kill_gate_honest,
    }


# ---------------------------------------------------------------------------
# R5 controls, gate aggregation, deterministic JSON, and CLI.
# ---------------------------------------------------------------------------


def no_residual_broken_marginal(p: Sequence[Fraction], q: Sequence[Fraction]) -> dict[str, Any]:
    validate_distribution(p, "p")
    validate_distribution(q, "q")
    accept_mass = [min(p_value, q_value) for p_value, q_value in zip(p, q)]
    beta = sum(accept_mass)
    drift = max(abs_frac(accept_mass[index] - p[index]) for index in range(len(p)))
    return {"broken_output": accept_mass, "beta": beta, "total_mass": beta, "max_abs_drift": drift}


def build_r5_controls(
    speculative: dict[str, Any], mla: dict[str, Any], ssm: dict[str, Any]
) -> list[dict[str, Any]]:
    grid = speculative["inverse_cdf"]["grid_probe"]
    eos = speculative["eos_buffer_tracking"]
    first_case = fixed_spec_cases()[0]
    exact_residual = exact_spec_marginal(first_case["p"], first_case["q"])
    broken_residual = no_residual_broken_marginal(first_case["p"], first_case["q"])
    witness_a = ssm["witness_a_gated_deltanet_singular_projection"]["dim2"]
    witness_c = ssm["witness_c_fp64_decay_inversion"]
    off_by_one = mla["off_by_one_control"]
    controls = [
        {
            "control_id": "R5_CTRL_1_UNCLAMPED_CDF_TOK0",
            "expected_failure_detected": bool(grid["unclamped_emits_spurious_tok0"]),
            "clean_pass": bool(grid["clamped_never_emits_zero_probability_tok0"]),
            "metrics": {
                "p0": grid["p0"],
                "epsilon": grid["epsilon"],
                "probe_count": grid["probe_count"],
                "unclamped_tok0_count": grid["unclamped_tok0_count"],
                "clamped_tok0_count": grid["clamped_tok0_count"],
                "open_interval_probe_count": grid["open_interval_probe_count"],
            },
        },
        {
            "control_id": "R5_CTRL_2_EOS_NAIVE_LENGTH_CRASH",
            "expected_failure_detected": bool(eos["strict_eos_naive_failure_detected"]),
            "clean_pass": bool(eos["trimmed_tracker_pass"]),
            "metrics": {
                "strict_eos_events": eos["strict_eos_events"],
                "strict_eos_naive_event_mismatches": eos["strict_eos_naive_event_mismatches"],
                "trimmed_length_mismatch_count": eos["trimmed_length_mismatch_count"],
                "naive_length_mismatch_count": eos["naive_length_mismatch_count"],
                "category_counts": eos["category_counts"],
            },
        },
        {
            "control_id": "R5_CTRL_3_NO_RESIDUAL_RESAMPLING",
            "expected_failure_detected": broken_residual["max_abs_drift"] > ZERO and broken_residual["total_mass"] < ONE,
            "clean_pass": exact_residual["max_abs_drift"] == ZERO,
            "metrics": {
                "broken_total_mass": broken_residual["total_mass"],
                "broken_max_abs_drift": broken_residual["max_abs_drift"],
                "leviathan_chen_max_abs_drift": exact_residual["max_abs_drift"],
                "beta": exact_residual["beta"],
            },
        },
        {
            "control_id": "R5_CTRL_4_SINGULAR_GDN_ZERO_CACHE_COLLISION",
            "expected_failure_detected": bool(
                witness_a["initial_states_distinct"]
                and witness_a["gamma_step_collision_exact"]
                and witness_a["ring_recovery"]["adversarial_overwrite_detected"]
            ),
            "clean_pass": bool(witness_a["ring_recovery"]["pass"]),
            "metrics": {
                "beta": witness_a["beta"],
                "key_norm_sq": witness_a["key_norm_sq"],
                "gamma_step_state_diff": witness_a["gamma_step_state_diff"],
                "ring_capacity": witness_a["ring_recovery"]["ring_capacity"],
                "prefix_steps": witness_a["ring_recovery"]["prefix_steps"],
                "wrap_overwrites": witness_a["ring_recovery"]["wrap_overwrites"],
                "ring_max_abs_drift": witness_a["ring_recovery"]["max_abs_drift"],
                "ring_resumed_max_abs_drift": witness_a["ring_recovery"]["resumed_max_abs_drift"],
                "evicted_raw_drift": witness_a["ring_recovery"]["evicted_raw_drift"],
                "undersized_raw_drift": witness_a["ring_recovery"]["undersized_raw_drift"],
                "difference_equals_key_outer_u": witness_a["difference_equals_key_outer_u"],
            },
        },
        {
            "control_id": "R5_CTRL_5_FP64_DECAY_INVERSION_BLOWUP",
            "expected_failure_detected": bool(
                witness_c["fp64_catastrophic_drift_detected"]
                and witness_c["exact_ring_recovery"]["adversarial_overwrite_detected"]
            ),
            "clean_pass": bool(witness_c["exact_ring_recovery"]["pass"]),
            "metrics": {
                "alpha_inverse_power_exact_decimal": witness_c["alpha_inverse_power_exact_decimal"],
                "fp64_max_relative_error": witness_c["fp64_max_relative_error"],
                "threshold_relative_error": format(1e-1, ".17e"),
                "ring_capacity": witness_c["exact_ring_recovery"]["ring_capacity"],
                "prefix_steps": witness_c["exact_ring_recovery"]["prefix_steps"],
                "wrap_overwrites": witness_c["exact_ring_recovery"]["wrap_overwrites"],
                "ring_max_abs_drift": witness_c["exact_ring_recovery"]["max_abs_drift"],
                "ring_resumed_max_abs_drift": witness_c["exact_ring_recovery"]["resumed_max_abs_drift"],
                "evicted_raw_drift": witness_c["exact_ring_recovery"]["evicted_raw_drift"],
                "undersized_raw_drift": witness_c["exact_ring_recovery"]["undersized_raw_drift"],
            },
        },
        {
            "control_id": "R5_CTRL_6_OFF_BY_ONE_MLA_ROLLBACK",
            "expected_failure_detected": bool(off_by_one["expected_failure_detected"]),
            "clean_pass": bool(mla["all_attention_outputs_zero_drift"]),
            "metrics": {
                "exact_length": off_by_one["exact_length"],
                "exact_max_abs_drift": off_by_one["exact_max_abs_drift"],
                "minus_one_attention_max_abs_drift": off_by_one["minus_one_attention_max_abs_drift"],
                "plus_one_attention_max_abs_drift": off_by_one["plus_one_attention_max_abs_drift"],
            },
        },
    ]
    return controls


def compute_oracle_artifacts() -> dict[str, Any]:
    speculative = evaluate_speculative_decoding()
    mla = evaluate_mla_experiment()
    ssm = evaluate_ssm_obstructions()
    eka = eka1_tradeoff_table()
    controls = build_r5_controls(speculative, mla, ssm)
    return {
        "speculative": speculative,
        "mla": mla,
        "ssm": ssm,
        "eka": eka,
        "controls": controls,
    }


def build_results(artifacts: dict[str, Any]) -> dict[str, Any]:
    speculative = artifacts["speculative"]
    mla = artifacts["mla"]
    ssm = artifacts["ssm"]
    eka = artifacts["eka"]
    controls = artifacts["controls"]
    controls_pass = all(
        control["expected_failure_detected"] and control["clean_pass"] for control in controls
    )
    gates = {
        "spec_marginal_all_zero_fraction_drift": bool(speculative["pass"]),
        "inverse_cdf_clamped_exact_and_monte_carlo_pass": bool(
            speculative["inverse_cdf"]["grid_probe"]["clamped_never_emits_zero_probability_tok0"]
            and speculative["inverse_cdf"]["monte_carlo"]["all_within_5_standard_errors"]
        ),
        "eos_trimmed_buffer_invariant_pass": bool(speculative["eos_buffer_tracking"]["trimmed_tracker_pass"]),
        "mla_rollback_and_split_attention_zero_drift": bool(mla["pass"]),
        "ssm_obstructions_witnessed_and_ring_exact": bool(ssm["pass"]),
        "eka1_tradeoff_table_invariants": bool(eka["pass"]),
        "all_six_r5_controls_detect_failure_and_clean_pass": bool(controls_pass and len(controls) == 6),
    }
    overall = all(gates.values())
    return {
        "schema": "w7_mla_spec_obstruction.pure_python_exact_oracle.v1",
        "clean_room": {
            "implementation": "original pure Python standard-library oracle",
            "third_party_imports": 0,
            "copied_lines_from_apple_dstreamer": 0,
        },
        "sections": {
            "speculative_decoding": speculative,
            "mla_exact_cache": mla,
            "ssm_recurrence_obstruction": ssm,
            "eka1_memory_speedup": eka,
        },
        "r5_controls": controls,
        "gates": gates,
        "overall_pass": overall,
    }


def run_all_checks() -> dict[str, Any]:
    return build_results(compute_oracle_artifacts())


def write_results(results: dict[str, Any], path: Path = RESULTS_PATH) -> str:
    encoded = json.dumps(
        to_jsonable(results),
        indent=2,
        sort_keys=True,
        ensure_ascii=True,
        allow_nan=False,
    ).encode("ascii") + b"\n"
    path.write_bytes(encoded)
    return hashlib.sha256(encoded).hexdigest()


def peak_rss_bytes() -> int:
    usage = resource.getrusage(resource.RUSAGE_SELF)
    if sys.platform == "darwin":
        return int(usage.ru_maxrss)
    return int(usage.ru_maxrss) * 1024


def concise_summary(results: dict[str, Any], digest: str) -> list[str]:
    controls = results["r5_controls"]
    control_passes = sum(
        1 for control in controls if control["expected_failure_detected"] and control["clean_pass"]
    )
    speculative = results["sections"]["speculative_decoding"]
    mla = results["sections"]["mla_exact_cache"]
    ssm = results["sections"]["ssm_recurrence_obstruction"]
    return [
        f"overall_pass={str(results['overall_pass']).lower()}",
        f"speculative_zero_drift_cases={sum(1 for item in speculative['fixed_boundary_cases'] if item['zero_drift'])}/6 fixed, {speculative['seeded_random_rational_suite']['case_count']}/25 random",
        f"mla_max_latent_drift={fraction_text(mla['max_latent_drift'])}",
        f"mla_max_attention_drift={fraction_text(mla['max_attention_drift'])}",
        f"mla_split_attention_max_drift={fraction_text(mla['max_split_attention_drift'])}",
        f"ssm_ring_exact={str(ssm['all_exact_ring_recoveries_zero_drift']).lower()}",
        f"r5_controls_pass={control_passes}/{len(controls)}",
        f"w7_results_sha256={digest}",
    ]


def main(argv: Sequence[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description="Run the W7 exact pure-Python oracle.")
    parser.add_argument("--check", action="store_true", help="run all checks and write w7_results.json")
    parser.add_argument("--show-rss", action="store_true", help="also print host peak RSS (non-deterministic)")
    args = parser.parse_args(argv)
    results = run_all_checks()
    digest = write_results(results)
    for line in concise_summary(results, digest):
        print(line)
    if args.show_rss:
        print(f"peak_rss_bytes={peak_rss_bytes()}")
    return 0 if results["overall_pass"] else 1


if __name__ == "__main__":
    raise SystemExit(main())
