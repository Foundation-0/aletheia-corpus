from __future__ import annotations

import argparse
import math
from pathlib import Path
from typing import Any, Sequence

from neural_geometry.artifact_io import canonical_json_sha256, load_json_object
from neural_geometry.cli_validation import emit_validation_result


FORMAL_METRIC_SCHEMA_VERSION = "sno.formal_metrics.v1"
FORMAL_METRIC_VALIDATION_SCHEMA_VERSION = "sno.formal_metrics_validation.v1"
FORMAL_METRIC_PROTOCOL_SCHEMA_VERSION = "sno.formal_metric_protocol.v1"
FORMAL_METRIC_PROTOCOL_ID = "sno_formal_metrics_v1_reference_contract"
FORMAL_METRIC_EVIDENCE_CLASS = "FORMAL_METRIC_IMPLEMENTATION_CONTRACT"
FORMAL_METRIC_CLAIM_CLASSIFICATION = "formal_metric_implementation_not_sno_validity"
FORMAL_METRIC_IDS = ("PSE_v1", "PS_v1", "SO_v1", "LGD_v1", "LGDisc_v1")
REQUIRED_OBSERVER_FRAME_FIELDS = {
    "system",
    "state",
    "projection",
    "intrinsic_distance_metric",
    "intrinsic_distance_unit",
    "frame_distance_metric",
    "frame_distance_unit",
    "guidance_coordinate_frame",
}
SCALE_POLICIES = {"commensurate_units", "disjoint_calibration_support"}
FORMAL_CALCULATION_INPUT_FIELDS = {
    "expected_distances",
    "observed_distances",
    "evaluation_pair_ids",
    "evaluation_support_id",
    "scale_policy",
    "scale_calibration_id",
    "calibration_pair_ids",
    "calibration_expected_distances",
    "calibration_observed_distances",
    "coverage_observed_support",
    "coverage_declared_support",
    "coverage_method",
    "coverage_support_id",
    "stability_observed_distance_sets",
    "stability_frame_ids",
    "stability_manifest_id",
    "topology_preserved",
    "topology_adapter_id",
    "topology_result_id",
    "topology_result_sha256",
    "local_radius",
    "guidance_vectors",
    "guidance_source_ids",
    "guidance_manifest_id",
    "guidance_orientation_rule",
}


def build_formal_metric_protocol() -> dict[str, Any]:
    return {
        "schema_version": FORMAL_METRIC_PROTOCOL_SCHEMA_VERSION,
        "protocol_id": FORMAL_METRIC_PROTOCOL_ID,
        "metric_schema_version": FORMAL_METRIC_SCHEMA_VERSION,
        "evidence_class": FORMAL_METRIC_EVIDENCE_CLASS,
        "claim_classification": FORMAL_METRIC_CLAIM_CLASSIFICATION,
        "scientific_claim_ready": False,
        "raw_payloads_required": False,
        "support_policy": {
            "pair_weighting": "uniform_over_preregistered_unordered_evaluation_pairs",
            "evaluation_support_identity": "named_pair_membership_and_values_bound_by_canonical_sha256",
            "calibration_support_identity": "named_disjoint_pair_membership_and_values_bound_by_canonical_sha256",
            "stability_support_identity": "named_frame_membership_and_observed_distance_sets_bound_by_canonical_sha256",
            "guidance_support_identity": "named_source_membership_bound_by_canonical_sha256",
            "coverage_support_identity": "named_observed_and_declared_mass_inputs_bound_by_canonical_sha256",
            "epsilon_policy": "max(1e-12_times_median_positive_intrinsic_evaluation_distance,ulp_of_that_median)",
            "complete_case_deletion": False,
            "imputation": False,
            "missing_or_nonfinite_value_policy": "fail_closed",
        },
        "scale_policy": {
            "commensurate_units": "alpha_equals_one",
            "commensurate_calibration_support": "must_be_empty",
            "noncommensurate_units": "alpha_locked_on_named_disjoint_calibration_support",
            "disjoint_calibration_estimator": "sum(d_M*d_F)/sum(d_F^2)",
            "calibration_evaluation_pair_overlap": "must_equal_zero",
            "evaluation_support_scale_fitting": "forbidden",
        },
        "metrics": {
            "PSE_v1": {
                "equation": "mean(abs(d_M - alpha_F * d_F) / (d_M + epsilon_F))",
                "direction": "lower_is_better",
                "unit": "dimensionless_mean_relative_distance_error",
                "range": "[0,+inf)",
            },
            "PS_v1": {
                "equation": "1 - clip(PSE_v1, 0, 1)",
                "direction": "higher_is_better",
                "unit": "dimensionless_bounded_preservation_score",
                "range": "[0,1]",
            },
            "SO_v1": {
                "equation": "MetricFidelity * Coverage * Stability * TopologyPreservation",
                "metric_fidelity": "max(0, Spearman(d_M, alpha_F * d_F))",
                "coverage": "observed_support_mass / declared_support_mass",
                "stability": "minimum_recomputed_PS_over_exact_declared_frame_set_using_shared_evaluation_support_and_scale",
                "topology_preservation": "binary_external_named_adapter_attestation_bound_by_result_id_and_sha256",
                "direction": "higher_is_better",
                "unit": "dimensionless_multiplicative_observability_score",
                "range": "[0,1]",
            },
            "LGD_v1": {
                "equation": "mean_local(abs(d_M - alpha_F * d_F) / (d_M + epsilon_F))",
                "local_support": "global_aggregate_over_all_evaluation_pairs_with_d_M_less_than_or_equal_to_local_radius_in_intrinsic_distance_unit_including_zero_distance_pairs",
                "direction": "lower_is_better",
                "unit": "dimensionless_mean_relative_local_geodesic_error",
                "range": "[0,+inf)",
            },
            "LGDisc_v1": {
                "equation": "1 - squared_norm(mean(unit_oriented_guidance_vectors))",
                "support": "at_least_two_nonzero_vectors_from_exact_declared_source_set_in_one_oriented_coordinate_frame",
                "direction": "lower_is_better",
                "unit": "dimensionless_directional_variance",
                "range": "[0,1]",
            },
        },
        "calculation_binding_policy": {
            "calculation_inputs_embedded": True,
            "calculation_input_sha256": "canonical_json_sha256_over_observer_frame_and_calculation_inputs",
            "validation": "recompute_complete_report_and_require_exact_match",
            "raw_model_payloads_embedded": False,
        },
        "uncertainty_policy": {
            "stage0_output": "point_estimate_with_support_metadata_only",
            "claim_thresholds": "not_defined_in_stage0",
            "required_next_validation": "held_out_resampling_and_replication_in_stage2",
        },
        "limitations": [
            "software semantics and deterministic reference contract only; not scientific metric validation",
            "no v0 metric value may be converted into or promoted as a v1 metric value",
            "the topology component consumes a bound external adapter attestation and does not validate its source report",
            "a high score is frame-relative and does not establish topology, mechanism, behavior alignment, or safety",
        ],
    }


def validate_formal_metric_protocol(payload: dict[str, Any]) -> dict[str, Any]:
    expected = build_formal_metric_protocol()
    expected_sha256 = canonical_json_sha256(expected)
    actual_sha256 = canonical_json_sha256(payload)
    errors = [] if actual_sha256 == expected_sha256 else ["protocol_does_not_match_frozen_v1_contract"]
    return {
        "schema_version": "sno.formal_metric_protocol_validation.v1",
        "evidence_class": "FORMAL_METRIC_PROTOCOL_VALIDATION",
        "claim_classification": "formal_metric_protocol_validation_not_sno_validity",
        "valid": not errors,
        "errors": errors,
        "protocol_id": payload.get("protocol_id"),
        "expected_protocol_sha256": expected_sha256,
        "actual_protocol_sha256": actual_sha256,
    }


def _finite_number(value: object, *, field: str) -> float:
    if isinstance(value, bool) or not isinstance(value, int | float):
        raise ValueError(f"{field} must be numeric")
    try:
        numeric = float(value)
    except OverflowError as error:
        raise ValueError(f"{field} must be representable as a finite float") from error
    if not math.isfinite(numeric):
        raise ValueError(f"{field} must be finite")
    return numeric


def _bounded_score(value: object, *, field: str) -> float:
    numeric = _finite_number(value, field=field)
    if numeric < 0.0 or numeric > 1.0:
        raise ValueError(f"{field} must be in [0, 1]")
    return numeric


def _distance_vectors(
    expected_distances: Sequence[float], observed_distances: Sequence[float]
) -> tuple[list[float], list[float]]:
    if len(expected_distances) != len(observed_distances) or len(expected_distances) < 2:
        raise ValueError("formal distance metrics require equal vectors with at least two preregistered pairs")
    expected = [_finite_number(value, field="expected_distance") for value in expected_distances]
    observed = [_finite_number(value, field="observed_distance") for value in observed_distances]
    if any(value < 0.0 for value in [*expected, *observed]):
        raise ValueError("formal distance metrics require non-negative distances")
    if not any(value > 0.0 for value in expected):
        raise ValueError("formal distance metrics require positive intrinsic-distance support")
    return expected, observed


def _support_ids(values: Sequence[str], *, field: str, expected_count: int) -> list[str]:
    identifiers = list(values)
    if len(identifiers) != expected_count:
        raise ValueError(f"{field} must match the declared distance-vector length")
    if any(
        not isinstance(identifier, str)
        or not identifier.strip()
        or identifier != identifier.strip()
        for identifier in identifiers
    ):
        raise ValueError(f"{field} must contain trimmed non-empty string identifiers")
    if len(set(identifiers)) != len(identifiers):
        raise ValueError(f"{field} identifiers must be unique")
    return identifiers


def _nonempty_identifier(value: object, *, field: str) -> str:
    if not isinstance(value, str) or not value.strip() or value != value.strip():
        raise ValueError(f"{field} must be a trimmed non-empty string identifier")
    return value


def _sha256_identifier(value: object, *, field: str) -> str:
    identifier = _nonempty_identifier(value, field=field)
    if len(identifier) != 64 or any(character not in "0123456789abcdef" for character in identifier):
        raise ValueError(f"{field} must be a lowercase hexadecimal SHA-256 digest")
    return identifier


def formal_calibration_scale(
    calibration_expected_distances: Sequence[float],
    calibration_observed_distances: Sequence[float],
) -> float:
    expected, observed = _distance_vectors(calibration_expected_distances, calibration_observed_distances)
    intrinsic_scale = max(expected)
    frame_scale = max(observed)
    if frame_scale <= 0.0:
        raise ValueError("disjoint calibration support requires positive observed-distance energy")
    scaled_expected = [value / intrinsic_scale for value in expected]
    scaled_observed = [value / frame_scale for value in observed]
    denominator = math.fsum(frame * frame for frame in scaled_observed)
    if denominator <= 0.0:
        raise ValueError("disjoint calibration support requires positive observed-distance energy")
    normalized_alpha = math.fsum(
        intrinsic * frame for intrinsic, frame in zip(scaled_expected, scaled_observed)
    ) / denominator
    alpha = (intrinsic_scale / frame_scale) * normalized_alpha
    if not math.isfinite(alpha) or alpha <= 0.0:
        raise ValueError("disjoint calibration support produced a non-positive or nonfinite scale")
    return alpha


def _formal_epsilon(expected_distances: Sequence[float]) -> float:
    positive = [value for value in expected_distances if value > 0.0]
    median_positive = _median(positive)
    epsilon = max(1e-12 * median_positive, math.ulp(median_positive))
    if not math.isfinite(epsilon) or epsilon <= 0.0:
        raise ValueError("formal distance epsilon must be positive and finite")
    return epsilon


def _scaled_product_ratio(factor: float, value: float, divisor: float) -> float:
    """Evaluate factor * value / divisor without overflowing an avoidable intermediate."""
    if factor == 0.0 or value == 0.0:
        return 0.0
    factor_mantissa, factor_exponent = math.frexp(factor)
    value_mantissa, value_exponent = math.frexp(value)
    divisor_mantissa, divisor_exponent = math.frexp(divisor)
    mantissa = factor_mantissa * value_mantissa / divisor_mantissa
    try:
        return math.ldexp(
            mantissa,
            factor_exponent + value_exponent - divisor_exponent,
        )
    except OverflowError:
        return math.inf


def _relative_distance_errors(
    expected_distances: Sequence[float],
    observed_distances: Sequence[float],
    *,
    scale_fit: float,
    epsilon: float | None = None,
) -> tuple[list[float], float]:
    epsilon_value = _formal_epsilon(expected_distances) if epsilon is None else _finite_number(
        epsilon, field="epsilon"
    )
    if epsilon_value <= 0.0:
        raise ValueError("formal distance epsilon must be positive")
    errors: list[float] = []
    for intrinsic, frame in zip(expected_distances, observed_distances):
        denominator_scale = max(intrinsic, epsilon_value)
        normalized_intrinsic = intrinsic / denominator_scale
        normalized_epsilon = epsilon_value / denominator_scale
        normalized_scaled_frame = _scaled_product_ratio(scale_fit, frame, denominator_scale)
        normalized_denominator = normalized_intrinsic + normalized_epsilon
        if (
            not math.isfinite(normalized_scaled_frame)
            or not math.isfinite(normalized_denominator)
            or normalized_denominator <= 0.0
        ):
            raise ValueError("formal distance calculation produced a nonfinite intermediate")
        error = abs(normalized_intrinsic - normalized_scaled_frame) / normalized_denominator
        if not math.isfinite(error):
            raise ValueError("formal distance calculation produced a nonfinite relative error")
        errors.append(error)
    return errors, epsilon_value


def _median(values: Sequence[float]) -> float:
    ordered = sorted(values)
    midpoint = len(ordered) // 2
    if len(ordered) % 2:
        return ordered[midpoint]
    lower = ordered[midpoint - 1]
    upper = ordered[midpoint]
    return lower + (upper - lower) / 2.0


def _average_ranks(values: Sequence[float]) -> list[float]:
    indexed = sorted(enumerate(values), key=lambda item: item[1])
    ranks = [0.0] * len(values)
    cursor = 0
    while cursor < len(indexed):
        end = cursor + 1
        while end < len(indexed) and indexed[end][1] == indexed[cursor][1]:
            end += 1
        rank = (cursor + 1 + end) / 2.0
        for index in range(cursor, end):
            ranks[indexed[index][0]] = rank
        cursor = end
    return ranks


def _pearson_correlation(left: Sequence[float], right: Sequence[float]) -> float:
    if len(left) != len(right) or len(left) < 2:
        raise ValueError("correlation requires equal vectors with at least two values")
    left_mean = sum(left) / len(left)
    right_mean = sum(right) / len(right)
    left_variance = sum((value - left_mean) ** 2 for value in left)
    right_variance = sum((value - right_mean) ** 2 for value in right)
    if left_variance == 0.0 or right_variance == 0.0:
        raise ValueError("metric fidelity is undefined for constant distance ranks")
    numerator = sum((a - left_mean) * (b - right_mean) for a, b in zip(left, right))
    return numerator / math.sqrt(left_variance * right_variance)


def _spearman_correlation(left: Sequence[float], right: Sequence[float]) -> float:
    return _pearson_correlation(_average_ranks(left), _average_ranks(right))


def formal_projection_shadow(
    expected_distances: Sequence[float],
    observed_distances: Sequence[float],
    *,
    scale_fit: float,
) -> dict[str, float | int]:
    expected, observed = _distance_vectors(expected_distances, observed_distances)
    alpha = _finite_number(scale_fit, field="scale_fit")
    if alpha <= 0.0:
        raise ValueError("scale_fit must be positive")
    errors, epsilon = _relative_distance_errors(expected, observed, scale_fit=alpha)
    pse = math.fsum(error / len(errors) for error in errors)
    if not math.isfinite(pse):
        raise ValueError("PSE_v1 calculation produced a nonfinite mean")
    normalized = min(1.0, max(0.0, pse))
    return {
        "pse": pse,
        "normalized_pse": normalized,
        "ps": 1.0 - normalized,
        "epsilon": epsilon,
        "pair_count": len(errors),
        "positive_intrinsic_pair_count": sum(value > 0.0 for value in expected),
        "max_relative_error": max(errors),
    }


def formal_local_geodesic_distortion(
    expected_distances: Sequence[float],
    observed_distances: Sequence[float],
    *,
    scale_fit: float,
    local_radius: float,
) -> dict[str, float | int]:
    expected, observed = _distance_vectors(expected_distances, observed_distances)
    radius = _finite_number(local_radius, field="local_radius")
    if radius <= 0.0:
        raise ValueError("local_radius must be positive")
    alpha = _finite_number(scale_fit, field="scale_fit")
    if alpha <= 0.0:
        raise ValueError("scale_fit must be positive")
    local_expected: list[float] = []
    local_observed: list[float] = []
    for intrinsic, frame in zip(expected, observed):
        if intrinsic <= radius:
            local_expected.append(intrinsic)
            local_observed.append(frame)
    if not local_expected:
        raise ValueError("LGD_v1 requires at least one intrinsic pair within local_radius")
    errors, epsilon = _relative_distance_errors(
        local_expected,
        local_observed,
        scale_fit=alpha,
        epsilon=_formal_epsilon(expected),
    )
    lgd_value = math.fsum(error / len(errors) for error in errors)
    if not math.isfinite(lgd_value):
        raise ValueError("LGD_v1 calculation produced a nonfinite mean")
    return {
        "value": lgd_value,
        "epsilon": epsilon,
        "local_radius": radius,
        "local_pair_count": len(errors),
        "max_relative_error": max(errors),
    }


def formal_guidance_discordance(
    guidance_vectors: Sequence[Sequence[float]],
) -> dict[str, float | int]:
    if len(guidance_vectors) < 2:
        raise ValueError("LGDisc_v1 requires at least two guidance vectors")
    dimension = len(guidance_vectors[0]) if guidance_vectors else 0
    if dimension < 1 or any(len(vector) != dimension for vector in guidance_vectors):
        raise ValueError("LGDisc_v1 guidance vectors must have one shared non-zero dimension")
    normalized: list[list[float]] = []
    for vector in guidance_vectors:
        numeric = [_finite_number(value, field="guidance_component") for value in vector]
        norm = math.hypot(*numeric)
        if norm == 0.0:
            raise ValueError("LGDisc_v1 guidance vectors must be non-zero")
        if not math.isfinite(norm):
            raise ValueError("LGDisc_v1 guidance-vector norm must be finite")
        normalized.append([value / norm for value in numeric])
    mean_vector = [sum(vector[index] for vector in normalized) / len(normalized) for index in range(dimension)]
    resultant_squared_norm = min(1.0, max(0.0, sum(value * value for value in mean_vector)))
    return {
        "value": 1.0 - resultant_squared_norm,
        "guidance_count": len(normalized),
        "guidance_dimension": dimension,
        "resultant_squared_norm": resultant_squared_norm,
    }


def build_formal_sno_metrics(
    *,
    expected_distances: Sequence[float],
    observed_distances: Sequence[float],
    evaluation_pair_ids: Sequence[str],
    evaluation_support_id: str,
    observer_frame: dict[str, Any],
    scale_policy: str,
    scale_calibration_id: str,
    calibration_pair_ids: Sequence[str],
    calibration_expected_distances: Sequence[float],
    calibration_observed_distances: Sequence[float],
    coverage_observed_support: float,
    coverage_declared_support: float,
    coverage_method: str,
    coverage_support_id: str,
    stability_observed_distance_sets: Sequence[Sequence[float]],
    stability_frame_ids: Sequence[str],
    stability_manifest_id: str,
    topology_preserved: bool,
    topology_adapter_id: str,
    topology_result_id: str,
    topology_result_sha256: str,
    local_radius: float,
    guidance_vectors: Sequence[Sequence[float]],
    guidance_source_ids: Sequence[str],
    guidance_manifest_id: str,
    guidance_orientation_rule: str,
) -> dict[str, Any]:
    if (
        set(observer_frame) != REQUIRED_OBSERVER_FRAME_FIELDS
        or any(
            not isinstance(observer_frame.get(field), str)
            or not observer_frame[field].strip()
            or observer_frame[field] != observer_frame[field].strip()
            for field in REQUIRED_OBSERVER_FRAME_FIELDS
        )
    ):
        raise ValueError("observer_frame must contain exactly the required formal metric fields")
    if not isinstance(scale_policy, str) or scale_policy not in SCALE_POLICIES:
        raise ValueError("unsupported scale_policy")

    expected, observed = _distance_vectors(expected_distances, observed_distances)
    pair_ids = _support_ids(evaluation_pair_ids, field="evaluation_pair_ids", expected_count=len(expected))
    evaluation_id = _nonempty_identifier(evaluation_support_id, field="evaluation_support_id")
    calibration_id = _nonempty_identifier(scale_calibration_id, field="scale_calibration_id")
    calibration_ids = list(calibration_pair_ids)
    calibration_expected = list(calibration_expected_distances)
    calibration_observed = list(calibration_observed_distances)
    calibration_support_sha256: str | None
    if scale_policy == "commensurate_units":
        if observer_frame["intrinsic_distance_unit"] != observer_frame["frame_distance_unit"]:
            raise ValueError("commensurate_units requires matching intrinsic and frame distance units")
        if calibration_id != "commensurate_units_no_calibration":
            raise ValueError("commensurate_units requires the no-calibration sentinel ID")
        if calibration_ids or calibration_expected or calibration_observed:
            raise ValueError("commensurate_units forbids calibration support")
        alpha = 1.0
        calibration_support_sha256 = None
    else:
        if calibration_id == evaluation_id:
            raise ValueError("disjoint calibration support ID must differ from the evaluation support ID")
        calibrated_expected, calibrated_observed = _distance_vectors(
            calibration_expected,
            calibration_observed,
        )
        calibration_ids = _support_ids(
            calibration_ids,
            field="calibration_pair_ids",
            expected_count=len(calibrated_expected),
        )
        if set(pair_ids) & set(calibration_ids):
            raise ValueError("calibration and evaluation pair IDs must be disjoint")
        calibration_expected = calibrated_expected
        calibration_observed = calibrated_observed
        alpha = formal_calibration_scale(calibration_expected, calibration_observed)
        calibration_support_sha256 = canonical_json_sha256(
            {
                "support_id": calibration_id,
                "pair_ids": calibration_ids,
                "expected_distances": calibration_expected,
                "observed_distances": calibration_observed,
            }
        )

    observed_support = _finite_number(coverage_observed_support, field="coverage_observed_support")
    declared_support = _finite_number(coverage_declared_support, field="coverage_declared_support")
    if declared_support <= 0.0 or observed_support < 0.0 or observed_support > declared_support:
        raise ValueError("coverage support requires 0 <= observed <= declared and declared > 0")
    coverage = observed_support / declared_support
    coverage_method_id = _nonempty_identifier(coverage_method, field="coverage_method")
    coverage_id = _nonempty_identifier(coverage_support_id, field="coverage_support_id")
    coverage_support_sha256 = canonical_json_sha256(
        {
            "support_id": coverage_id,
            "coverage_method": coverage_method_id,
            "observed_support": observed_support,
            "declared_support": declared_support,
        }
    )

    if len(stability_observed_distance_sets) < 2:
        raise ValueError("SO_v1 stability requires a base frame and at least one preregistered perturbation")
    stability_ids = _support_ids(
        stability_frame_ids,
        field="stability_frame_ids",
        expected_count=len(stability_observed_distance_sets),
    )
    if stability_ids[0] != "base":
        raise ValueError("stability frame IDs must begin with the base frame")
    stability_manifest = _nonempty_identifier(stability_manifest_id, field="stability_manifest_id")
    stability_observed: list[list[float]] = []
    for stability_distances in stability_observed_distance_sets:
        _, stability_frame_distances = _distance_vectors(expected, stability_distances)
        stability_observed.append(stability_frame_distances)
    if stability_observed[0] != observed:
        raise ValueError("base stability distance set must equal the report observed distances")
    if not isinstance(topology_preserved, bool):
        raise ValueError("topology status and adapter ID are required")
    topology_adapter = _nonempty_identifier(topology_adapter_id, field="topology_adapter_id")
    topology_result = _nonempty_identifier(topology_result_id, field="topology_result_id")
    topology_result_digest = _sha256_identifier(topology_result_sha256, field="topology_result_sha256")
    guidance_ids = _support_ids(
        guidance_source_ids,
        field="guidance_source_ids",
        expected_count=len(guidance_vectors),
    )
    guidance_manifest = _nonempty_identifier(guidance_manifest_id, field="guidance_manifest_id")
    orientation_rule = _nonempty_identifier(guidance_orientation_rule, field="guidance_orientation_rule")

    projection = formal_projection_shadow(expected, observed, scale_fit=alpha)
    correlation = _spearman_correlation(expected, observed)
    stability_scores = [
        float(formal_projection_shadow(expected, frame_distances, scale_fit=alpha)["ps"])
        for frame_distances in stability_observed
    ]
    if stability_scores[0] != float(projection["ps"]):
        raise RuntimeError("internal base stability derivation mismatch")
    metric_fidelity = max(0.0, min(1.0, correlation))
    stability = min(stability_scores)
    topology = 1.0 if topology_preserved else 0.0
    so_components = {
        "metric_fidelity": metric_fidelity,
        "coverage": coverage,
        "stability": stability,
        "topology_preservation": topology,
    }
    so_value = math.prod(so_components.values())
    lgd = formal_local_geodesic_distortion(
        expected,
        observed,
        scale_fit=alpha,
        local_radius=local_radius,
    )
    lgdisc = formal_guidance_discordance(guidance_vectors)
    protocol = build_formal_metric_protocol()
    evaluation_support_sha256 = canonical_json_sha256(
        {
            "support_id": evaluation_id,
            "pair_ids": pair_ids,
            "expected_distances": expected,
            "observed_distances": observed,
        }
    )
    stability_support_sha256 = canonical_json_sha256(
        {
            "manifest_id": stability_manifest,
            "frame_ids": stability_ids,
            "observed_distance_sets": stability_observed,
        }
    )
    guidance_support_sha256 = canonical_json_sha256(
        {"manifest_id": guidance_manifest, "source_ids": guidance_ids}
    )
    calculation_inputs = {
        "expected_distances": expected,
        "observed_distances": observed,
        "evaluation_pair_ids": pair_ids,
        "evaluation_support_id": evaluation_id,
        "scale_policy": scale_policy,
        "scale_calibration_id": calibration_id,
        "calibration_pair_ids": calibration_ids,
        "calibration_expected_distances": calibration_expected,
        "calibration_observed_distances": calibration_observed,
        "coverage_observed_support": observed_support,
        "coverage_declared_support": declared_support,
        "coverage_method": coverage_method_id,
        "coverage_support_id": coverage_id,
        "stability_observed_distance_sets": stability_observed,
        "stability_frame_ids": stability_ids,
        "stability_manifest_id": stability_manifest,
        "topology_preserved": topology_preserved,
        "topology_adapter_id": topology_adapter,
        "topology_result_id": topology_result,
        "topology_result_sha256": topology_result_digest,
        "local_radius": _finite_number(local_radius, field="local_radius"),
        "guidance_vectors": [
            [_finite_number(value, field="guidance_component") for value in vector]
            for vector in guidance_vectors
        ],
        "guidance_source_ids": guidance_ids,
        "guidance_manifest_id": guidance_manifest,
        "guidance_orientation_rule": orientation_rule,
    }
    calculation_input_sha256 = canonical_json_sha256(
        {"observer_frame": observer_frame, "calculation_inputs": calculation_inputs}
    )
    return {
        "schema_version": FORMAL_METRIC_SCHEMA_VERSION,
        "metric_namespace": "formal_sno_metrics_v1",
        "protocol_id": FORMAL_METRIC_PROTOCOL_ID,
        "protocol_sha256": canonical_json_sha256(protocol),
        "evidence_class": FORMAL_METRIC_EVIDENCE_CLASS,
        "claim_classification": FORMAL_METRIC_CLAIM_CLASSIFICATION,
        "scientific_claim_ready": False,
        "raw_payloads_embedded": False,
        "calculation_inputs_embedded": True,
        "calculation_input_sha256": calculation_input_sha256,
        "observer_frame": observer_frame,
        "calculation_inputs": calculation_inputs,
        "measurement_contract": {
            "pair_support": "preregistered_uniform_unordered_evaluation_pairs",
            "pair_count": projection["pair_count"],
            "evaluation_support_id": evaluation_id,
            "evaluation_support_sha256": evaluation_support_sha256,
            "scale_fit": alpha,
            "scale_fit_unit": {
                "numerator": observer_frame["intrinsic_distance_unit"],
                "denominator": observer_frame["frame_distance_unit"],
            },
            "scale_policy": scale_policy,
            "scale_calibration_id": calibration_id,
            "calibration_pair_count": len(calibration_ids),
            "calibration_support_sha256": calibration_support_sha256,
            "calibration_evaluation_overlap_count": 0,
            "evaluation_support_scale_fit": False,
            "coverage_observed_support": observed_support,
            "coverage_declared_support": declared_support,
            "coverage_support_id": coverage_id,
            "coverage_support_sha256": coverage_support_sha256,
            "stability_manifest_id": stability_manifest,
            "stability_support_sha256": stability_support_sha256,
            "topology_adapter_id": topology_adapter,
            "topology_result_id": topology_result,
            "topology_result_sha256": topology_result_digest,
            "guidance_manifest_id": guidance_manifest,
            "guidance_support_sha256": guidance_support_sha256,
            "missingness_policy": "fail_closed_no_deletion_or_imputation",
            "uncertainty_policy": "point_estimate_only_stage2_resampling_required",
        },
        "metrics": {
            "PSE_v1": {
                "value": projection["pse"],
                "direction": "lower_is_better",
                "unit": "dimensionless_mean_relative_distance_error",
                "epsilon": projection["epsilon"],
                "pair_count": projection["pair_count"],
                "positive_intrinsic_pair_count": projection["positive_intrinsic_pair_count"],
                "max_relative_error": projection["max_relative_error"],
            },
            "PS_v1": {
                "value": projection["ps"],
                "direction": "higher_is_better",
                "unit": "dimensionless_bounded_preservation_score",
                "derived_from": "PSE_v1",
                "normalized_pse": projection["normalized_pse"],
                "transform": "1 - clip(PSE_v1, 0, 1)",
            },
            "SO_v1": {
                "value": so_value,
                "direction": "higher_is_better",
                "unit": "dimensionless_multiplicative_observability_score",
                "aggregation": "product_of_all_required_components",
                "components": so_components,
                "distance_correlation": correlation,
                "correlation_method": "spearman_positive_part",
                "coverage_method": coverage_method_id,
                "coverage_observed_support": observed_support,
                "coverage_declared_support": declared_support,
                "coverage_support_id": coverage_id,
                "coverage_support_sha256": coverage_support_sha256,
                "stability_frame_ids": stability_ids,
                "stability_projection_shadow_scores": stability_scores,
                "stability_derivation": "recomputed_PS_v1_from_shared_evaluation_support_and_scale",
                "stability_manifest_id": stability_manifest,
                "stability_support_sha256": stability_support_sha256,
                "topology_adapter_id": topology_adapter,
                "topology_result_id": topology_result,
                "topology_result_sha256": topology_result_digest,
                "topology_evidence_status": "external_named_adapter_attestation_not_derived_in_formal_v1",
            },
            "LGD_v1": {
                "value": lgd["value"],
                "direction": "lower_is_better",
                "unit": "dimensionless_mean_relative_local_geodesic_error",
                "local_radius": lgd["local_radius"],
                "local_radius_unit": observer_frame["intrinsic_distance_unit"],
                "local_support_rule": "global evaluation-pair aggregate where d_M <= local_radius including zero-distance pairs",
                "local_pair_count": lgd["local_pair_count"],
                "epsilon": lgd["epsilon"],
                "max_relative_error": lgd["max_relative_error"],
            },
            "LGDisc_v1": {
                "value": lgdisc["value"],
                "direction": "lower_is_better",
                "unit": "dimensionless_directional_variance",
                "guidance_count": lgdisc["guidance_count"],
                "guidance_dimension": lgdisc["guidance_dimension"],
                "resultant_squared_norm": lgdisc["resultant_squared_norm"],
                "guidance_source_ids": guidance_ids,
                "guidance_manifest_id": guidance_manifest,
                "guidance_support_sha256": guidance_support_sha256,
                "guidance_coordinate_frame": observer_frame["guidance_coordinate_frame"],
                "guidance_orientation_rule": orientation_rule,
            },
        },
        "limitations": [
            "formal v1 software implementation and deterministic reference evidence only",
            "support IDs and hashes bind report membership but do not by themselves prove temporal preregistration",
            "the topology component consumes a bound external adapter attestation and does not validate its source report",
            "does not convert or upgrade canonical v0 proxy values",
            "does not establish SNO validity, topology recovery, behavior alignment, intervention validity, or safety",
        ],
    }


def validate_formal_sno_metrics(payload: dict[str, Any], *, protocol: dict[str, Any]) -> dict[str, Any]:
    errors: list[str] = []
    protocol_validation = validate_formal_metric_protocol(protocol)
    if not protocol_validation["valid"]:
        errors.append("invalid_formal_metric_protocol")
    if payload.get("schema_version") != FORMAL_METRIC_SCHEMA_VERSION:
        errors.append("invalid_schema_version")
    if payload.get("metric_namespace") != "formal_sno_metrics_v1":
        errors.append("invalid_metric_namespace")
    if payload.get("protocol_id") != FORMAL_METRIC_PROTOCOL_ID:
        errors.append("invalid_protocol_id")
    if payload.get("protocol_sha256") != canonical_json_sha256(protocol):
        errors.append("protocol_sha256_mismatch")
    if payload.get("evidence_class") != FORMAL_METRIC_EVIDENCE_CLASS:
        errors.append("invalid_evidence_class")
    if payload.get("claim_classification") != FORMAL_METRIC_CLAIM_CLASSIFICATION:
        errors.append("invalid_claim_classification")
    if payload.get("scientific_claim_ready") is not False:
        errors.append("scientific_claim_ready_must_be_false")
    if payload.get("raw_payloads_embedded") is not False:
        errors.append("raw_payloads_embedded_must_be_false")
    if payload.get("calculation_inputs_embedded") is not True:
        errors.append("calculation_inputs_embedded_must_be_true")
    observer_frame = payload.get("observer_frame")
    if (
        not isinstance(observer_frame, dict)
        or set(observer_frame) != REQUIRED_OBSERVER_FRAME_FIELDS
        or any(
            not isinstance(observer_frame.get(field), str)
            or not observer_frame[field].strip()
            or observer_frame[field] != observer_frame[field].strip()
            for field in REQUIRED_OBSERVER_FRAME_FIELDS
        )
    ):
        errors.append("invalid_observer_frame")
    raw_calculation_inputs = payload.get("calculation_inputs")
    calculation_inputs_is_object = isinstance(raw_calculation_inputs, dict)
    calculation_inputs = raw_calculation_inputs if calculation_inputs_is_object else {}
    if not calculation_inputs_is_object:
        calculation_inputs = {}
        errors.append("missing_calculation_inputs")
    elif set(calculation_inputs) != FORMAL_CALCULATION_INPUT_FIELDS:
        errors.append("invalid_calculation_input_field_coverage")
    if isinstance(observer_frame, dict) and calculation_inputs_is_object:
        expected_calculation_input_sha256 = canonical_json_sha256(
            {"observer_frame": observer_frame, "calculation_inputs": calculation_inputs}
        )
        if payload.get("calculation_input_sha256") != expected_calculation_input_sha256:
            errors.append("calculation_input_sha256_mismatch")
    elif not isinstance(payload.get("calculation_input_sha256"), str):
        errors.append("invalid_calculation_input_sha256")
    contract = payload.get("measurement_contract")
    if not isinstance(contract, dict):
        contract = {}
        errors.append("missing_measurement_contract")
    contract_scale_policy = contract.get("scale_policy")
    if not isinstance(contract_scale_policy, str) or contract_scale_policy not in SCALE_POLICIES:
        errors.append("invalid_scale_policy")
    try:
        scale_fit = _finite_number(contract.get("scale_fit"), field="measurement_contract.scale_fit")
        if scale_fit <= 0.0:
            errors.append("invalid_scale_fit")
        if contract_scale_policy == "commensurate_units" and scale_fit != 1.0:
            errors.append("commensurate_scale_fit_must_equal_one")
    except ValueError:
        errors.append("invalid_scale_fit")
    calibration_id = contract.get("scale_calibration_id")
    if not isinstance(calibration_id, str) or not calibration_id:
        errors.append("invalid_scale_calibration_id")
    elif contract_scale_policy == "commensurate_units" and calibration_id != "commensurate_units_no_calibration":
        errors.append("invalid_commensurate_calibration_sentinel")
    if contract.get("pair_support") != "preregistered_uniform_unordered_evaluation_pairs":
        errors.append("invalid_pair_support")
    if not isinstance(contract.get("pair_count"), int) or contract["pair_count"] < 2:
        errors.append("invalid_pair_count")
    evaluation_support_id = contract.get("evaluation_support_id")
    if not isinstance(evaluation_support_id, str) or not evaluation_support_id:
        errors.append("invalid_evaluation_support_id")
    if not isinstance(contract.get("evaluation_support_sha256"), str):
        errors.append("invalid_evaluation_support_sha256")
    if not isinstance(contract.get("calibration_pair_count"), int) or contract["calibration_pair_count"] < 0:
        errors.append("invalid_calibration_pair_count")
    if contract.get("calibration_evaluation_overlap_count") != 0:
        errors.append("calibration_evaluation_overlap_must_be_zero")
    if contract_scale_policy == "commensurate_units":
        if contract.get("calibration_pair_count") != 0 or contract.get("calibration_support_sha256") is not None:
            errors.append("commensurate_calibration_support_must_be_empty")
    elif not isinstance(contract.get("calibration_support_sha256"), str):
        errors.append("invalid_calibration_support_sha256")
    expected_scale_fit_unit = None
    if isinstance(observer_frame, dict):
        expected_scale_fit_unit = {
            "numerator": observer_frame.get("intrinsic_distance_unit"),
            "denominator": observer_frame.get("frame_distance_unit"),
        }
    if contract.get("scale_fit_unit") != expected_scale_fit_unit:
        errors.append("invalid_scale_fit_unit")
    for support_field in (
        "coverage_support_id",
        "coverage_support_sha256",
        "stability_manifest_id",
        "stability_support_sha256",
        "topology_adapter_id",
        "topology_result_id",
        "topology_result_sha256",
        "guidance_manifest_id",
        "guidance_support_sha256",
    ):
        if not isinstance(contract.get(support_field), str) or not contract[support_field]:
            errors.append(f"invalid_{support_field}")
    try:
        observed_support = _finite_number(
            contract.get("coverage_observed_support"), field="measurement_contract.coverage_observed_support"
        )
        declared_support = _finite_number(
            contract.get("coverage_declared_support"), field="measurement_contract.coverage_declared_support"
        )
        if declared_support <= 0.0 or observed_support < 0.0 or observed_support > declared_support:
            errors.append("invalid_coverage_support")
    except ValueError:
        errors.append("invalid_coverage_support")
    if contract.get("evaluation_support_scale_fit") is not False:
        errors.append("evaluation_support_scale_fit_must_be_false")
    if contract.get("missingness_policy") != "fail_closed_no_deletion_or_imputation":
        errors.append("invalid_missingness_policy")
    if contract.get("uncertainty_policy") != "point_estimate_only_stage2_resampling_required":
        errors.append("invalid_uncertainty_policy")
    metrics = payload.get("metrics")
    if not isinstance(metrics, dict):
        metrics = {}
        errors.append("missing_metrics")
    if set(metrics) != set(FORMAL_METRIC_IDS):
        errors.append("invalid_metric_id_coverage")
    expected_metadata = {
        "PSE_v1": ("lower_is_better", "dimensionless_mean_relative_distance_error"),
        "PS_v1": ("higher_is_better", "dimensionless_bounded_preservation_score"),
        "SO_v1": ("higher_is_better", "dimensionless_multiplicative_observability_score"),
        "LGD_v1": ("lower_is_better", "dimensionless_mean_relative_local_geodesic_error"),
        "LGDisc_v1": ("lower_is_better", "dimensionless_directional_variance"),
    }
    values: dict[str, float] = {}
    for metric_id, (direction, unit) in expected_metadata.items():
        metric = metrics.get(metric_id)
        if not isinstance(metric, dict):
            errors.append(f"invalid_{metric_id}")
            continue
        try:
            value = _finite_number(metric.get("value"), field=f"{metric_id}.value")
        except ValueError:
            errors.append(f"invalid_{metric_id}_value")
            continue
        if value < 0.0 or (metric_id in {"PS_v1", "SO_v1", "LGDisc_v1"} and value > 1.0):
            errors.append(f"invalid_{metric_id}_range")
        if metric.get("direction") != direction:
            errors.append(f"invalid_{metric_id}_direction")
        if metric.get("unit") != unit:
            errors.append(f"invalid_{metric_id}_unit")
        values[metric_id] = value
    if {"PSE_v1", "PS_v1"} <= set(values):
        expected_ps = 1.0 - min(1.0, max(0.0, values["PSE_v1"]))
        if abs(values["PS_v1"] - expected_ps) > 1e-9:
            errors.append("PS_v1_transform_mismatch")
    pse = metrics.get("PSE_v1") if isinstance(metrics.get("PSE_v1"), dict) else {}
    ps = metrics.get("PS_v1") if isinstance(metrics.get("PS_v1"), dict) else {}
    try:
        epsilon = _finite_number(pse.get("epsilon"), field="PSE_v1.epsilon")
        max_relative_error = _finite_number(pse.get("max_relative_error"), field="PSE_v1.max_relative_error")
        pair_count = pse.get("pair_count")
        positive_pair_count = pse.get("positive_intrinsic_pair_count")
        if epsilon <= 0.0 or max_relative_error < 0.0:
            errors.append("PSE_v1_invalid_support_metadata")
        if pair_count != contract.get("pair_count") or not isinstance(pair_count, int):
            errors.append("PSE_v1_pair_count_mismatch")
        if not isinstance(positive_pair_count, int) or not isinstance(pair_count, int) or not 1 <= positive_pair_count <= pair_count:
            errors.append("PSE_v1_invalid_positive_pair_count")
    except (TypeError, ValueError):
        errors.append("PSE_v1_invalid_support_metadata")
    if ps.get("derived_from") != "PSE_v1" or ps.get("transform") != "1 - clip(PSE_v1, 0, 1)":
        errors.append("PS_v1_invalid_derivation_metadata")
    try:
        normalized_pse = _bounded_score(ps.get("normalized_pse"), field="PS_v1.normalized_pse")
        if "PSE_v1" in values and abs(normalized_pse - min(1.0, max(0.0, values["PSE_v1"]))) > 1e-9:
            errors.append("PS_v1_normalized_pse_mismatch")
    except ValueError:
        errors.append("PS_v1_invalid_normalized_pse")
    so = metrics.get("SO_v1") if isinstance(metrics.get("SO_v1"), dict) else {}
    components = so.get("components") if isinstance(so.get("components"), dict) else {}
    if set(components) != {"metric_fidelity", "coverage", "stability", "topology_preservation"}:
        errors.append("SO_v1_component_coverage_mismatch")
    else:
        try:
            component_values = [_bounded_score(value, field=f"SO_v1.{name}") for name, value in components.items()]
            if "SO_v1" in values and abs(values["SO_v1"] - math.prod(component_values)) > 1e-9:
                errors.append("SO_v1_product_mismatch")
            correlation = _finite_number(so.get("distance_correlation"), field="SO_v1.distance_correlation")
            if correlation < -1.0 or correlation > 1.0:
                errors.append("SO_v1_correlation_out_of_range")
            if abs(float(components["metric_fidelity"]) - max(0.0, correlation)) > 1e-9:
                errors.append("SO_v1_metric_fidelity_mismatch")
            stability_scores = so.get("stability_projection_shadow_scores")
            stability_ids = so.get("stability_frame_ids")
            if (
                not isinstance(stability_scores, list)
                or len(stability_scores) < 2
                or not isinstance(stability_ids, list)
                or len(stability_scores) != len(stability_ids)
                or any(not isinstance(frame_id, str) or not frame_id for frame_id in stability_ids)
                or len(set(stability_ids)) != len(stability_ids)
                or stability_ids[0] != "base"
            ):
                errors.append("SO_v1_invalid_stability_support")
            else:
                bounded_stability_scores = [
                    _bounded_score(value, field="SO_v1.stability_projection_shadow_score")
                    for value in stability_scores
                ]
                if abs(float(components["stability"]) - min(bounded_stability_scores)) > 1e-9:
                    errors.append("SO_v1_stability_mismatch")
                if "PS_v1" in values and abs(bounded_stability_scores[0] - values["PS_v1"]) > 1e-9:
                    errors.append("SO_v1_base_stability_mismatch")
            if components.get("topology_preservation") not in {0.0, 1.0}:
                errors.append("SO_v1_topology_component_must_be_binary")
            if so.get("aggregation") != "product_of_all_required_components":
                errors.append("SO_v1_invalid_aggregation")
            if so.get("correlation_method") != "spearman_positive_part":
                errors.append("SO_v1_invalid_correlation_method")
            if not isinstance(so.get("coverage_method"), str) or not so["coverage_method"]:
                errors.append("SO_v1_invalid_coverage_method")
            try:
                so_observed_support = _finite_number(
                    so.get("coverage_observed_support"), field="SO_v1.coverage_observed_support"
                )
                so_declared_support = _finite_number(
                    so.get("coverage_declared_support"), field="SO_v1.coverage_declared_support"
                )
                if (
                    so_declared_support <= 0.0
                    or so_observed_support < 0.0
                    or so_observed_support > so_declared_support
                    or abs(float(components["coverage"]) - so_observed_support / so_declared_support) > 1e-9
                    or so_observed_support != contract.get("coverage_observed_support")
                    or so_declared_support != contract.get("coverage_declared_support")
                ):
                    errors.append("SO_v1_coverage_mismatch")
            except (TypeError, ValueError):
                errors.append("SO_v1_coverage_mismatch")
            if so.get("stability_manifest_id") != contract.get("stability_manifest_id"):
                errors.append("SO_v1_stability_manifest_mismatch")
            if so.get("stability_support_sha256") != contract.get("stability_support_sha256"):
                errors.append("SO_v1_stability_support_sha256_mismatch")
            if so.get("stability_derivation") != "recomputed_PS_v1_from_shared_evaluation_support_and_scale":
                errors.append("SO_v1_invalid_stability_derivation")
            if not isinstance(so.get("topology_adapter_id"), str) or not so["topology_adapter_id"]:
                errors.append("SO_v1_invalid_topology_adapter_id")
            for coverage_field in ("coverage_support_id", "coverage_support_sha256"):
                if so.get(coverage_field) != contract.get(coverage_field):
                    errors.append(f"SO_v1_{coverage_field}_mismatch")
            for topology_field in ("topology_adapter_id", "topology_result_id", "topology_result_sha256"):
                if so.get(topology_field) != contract.get(topology_field):
                    errors.append(f"SO_v1_{topology_field}_mismatch")
            if so.get("topology_evidence_status") != "external_named_adapter_attestation_not_derived_in_formal_v1":
                errors.append("SO_v1_invalid_topology_evidence_status")
        except (TypeError, ValueError):
            errors.append("SO_v1_invalid_components")
    lgd = metrics.get("LGD_v1") if isinstance(metrics.get("LGD_v1"), dict) else {}
    try:
        local_radius = _finite_number(lgd.get("local_radius"), field="LGD_v1.local_radius")
        epsilon = _finite_number(lgd.get("epsilon"), field="LGD_v1.epsilon")
        max_relative_error = _finite_number(lgd.get("max_relative_error"), field="LGD_v1.max_relative_error")
        local_pair_count = lgd.get("local_pair_count")
        if (
            local_radius <= 0.0
            or epsilon <= 0.0
            or max_relative_error < 0.0
            or not isinstance(local_pair_count, int)
            or local_pair_count < 1
            or (isinstance(contract.get("pair_count"), int) and local_pair_count > contract["pair_count"])
        ):
            errors.append("LGD_v1_invalid_support_metadata")
        if not isinstance(observer_frame, dict) or lgd.get("local_radius_unit") != observer_frame.get(
            "intrinsic_distance_unit"
        ):
            errors.append("LGD_v1_local_radius_unit_mismatch")
        if (
            lgd.get("local_support_rule")
            != "global evaluation-pair aggregate where d_M <= local_radius including zero-distance pairs"
        ):
            errors.append("LGD_v1_invalid_local_support_rule")
    except ValueError:
        errors.append("LGD_v1_invalid_support_metadata")
    lgdisc = metrics.get("LGDisc_v1") if isinstance(metrics.get("LGDisc_v1"), dict) else {}
    try:
        resultant = _bounded_score(lgdisc.get("resultant_squared_norm"), field="LGDisc_v1.resultant")
        if "LGDisc_v1" in values and abs(values["LGDisc_v1"] - (1.0 - resultant)) > 1e-9:
            errors.append("LGDisc_v1_directional_variance_mismatch")
        sources = lgdisc.get("guidance_source_ids")
        if (
            not isinstance(sources, list)
            or len(sources) < 2
            or any(not isinstance(source, str) or not source for source in sources)
        ):
            errors.append("LGDisc_v1_invalid_guidance_sources")
        elif len(sources) != lgdisc.get("guidance_count") or len(set(sources)) != len(sources):
            errors.append("LGDisc_v1_invalid_guidance_sources")
        if not isinstance(lgdisc.get("guidance_dimension"), int) or lgdisc["guidance_dimension"] < 1:
            errors.append("LGDisc_v1_invalid_guidance_dimension")
        if not isinstance(observer_frame, dict) or lgdisc.get("guidance_coordinate_frame") != observer_frame.get(
            "guidance_coordinate_frame"
        ):
            errors.append("LGDisc_v1_guidance_frame_mismatch")
        if not isinstance(lgdisc.get("guidance_orientation_rule"), str) or not lgdisc["guidance_orientation_rule"]:
            errors.append("LGDisc_v1_invalid_orientation_rule")
        if lgdisc.get("guidance_manifest_id") != contract.get("guidance_manifest_id"):
            errors.append("LGDisc_v1_guidance_manifest_mismatch")
        if lgdisc.get("guidance_support_sha256") != contract.get("guidance_support_sha256"):
            errors.append("LGDisc_v1_guidance_support_sha256_mismatch")
    except ValueError:
        errors.append("LGDisc_v1_invalid_resultant")

    if isinstance(observer_frame, dict) and calculation_inputs_is_object:
        try:
            recomputed = build_formal_sno_metrics(
                observer_frame=observer_frame,
                **calculation_inputs,
            )
        except (ArithmeticError, KeyError, TypeError, ValueError):
            errors.append("formal_metric_recomputation_failed")
        else:
            if canonical_json_sha256(payload) != canonical_json_sha256(recomputed):
                errors.append("report_does_not_match_recomputed_formal_metrics")
    return {
        "schema_version": FORMAL_METRIC_VALIDATION_SCHEMA_VERSION,
        "evidence_class": "FORMAL_METRIC_IMPLEMENTATION_VALIDATION",
        "claim_classification": "formal_metric_validation_not_sno_validity",
        "valid": not errors,
        "errors": sorted(set(errors)),
        "metric_ids": sorted(metrics),
        "protocol_valid": protocol_validation["valid"],
        "scientific_claim_ready": False,
    }


def validate_main(argv: list[str] | None = None) -> None:
    parser = argparse.ArgumentParser(description="Validate a formal SNO Metrics v1 implementation report.")
    parser.add_argument("--protocol", type=Path, required=True)
    parser.add_argument("--report", type=Path, required=True)
    args = parser.parse_args(argv)
    report = validate_formal_sno_metrics(load_json_object(args.report), protocol=load_json_object(args.protocol))
    emit_validation_result(report)


if __name__ == "__main__":
    validate_main()
