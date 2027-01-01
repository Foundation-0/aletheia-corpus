"""Behavior-manifold geometry helpers for observer-frame alignment.

Implements deterministic Hellinger and Fisher-Rao distances over task-relevant
output distributions, Isomap graph-geodesic distances, and the activation-to-
behavior alignment correlation ``rho_geo``. These are diagnostic geometry
operators; they do not establish behavioral validity or steering safety.
"""

from __future__ import annotations

import heapq
import math
from typing import Any, Sequence

import numpy as np

from neural_geometry.structure_recovery import (
    pearson_correlation,
    spearman_correlation,
)

BEHAVIOR_GEOMETRY_SCHEMA_VERSION = "sno.behavior_geometry.v1"


def normalize_distribution(probabilities: Sequence[float]) -> np.ndarray:
    array = np.asarray(probabilities, dtype=np.float64).reshape(-1)
    if array.size == 0:
        raise ValueError("distribution must be non-empty")
    if not np.isfinite(array).all():
        raise ValueError("distribution must contain only finite values")
    if np.any(array < 0.0):
        raise ValueError("distribution must be nonnegative")
    total = float(np.sum(array))
    if total <= 0.0:
        raise ValueError("distribution must have positive total mass")
    return array / total


def _pair_distributions(
    left: Sequence[float], right: Sequence[float]
) -> tuple[np.ndarray, np.ndarray]:
    p = normalize_distribution(left)
    q = normalize_distribution(right)
    if p.shape != q.shape:
        raise ValueError("distributions must have matching support length")
    return p, q


def hellinger_distance(left: Sequence[float], right: Sequence[float]) -> float:
    """Hellinger distance between two categorical distributions, in [0, 1]."""
    p, q = _pair_distributions(left, right)
    return float(min(1.0, math.sqrt(0.5 * float(np.sum((np.sqrt(p) - np.sqrt(q)) ** 2)))))


def fisher_rao_distance(left: Sequence[float], right: Sequence[float]) -> float:
    """Fisher-Rao distance for categorical distributions, in [0, pi/2]."""
    p, q = _pair_distributions(left, right)
    bhattacharyya = float(np.sum(np.sqrt(p * q)))
    return float(math.acos(max(-1.0, min(1.0, bhattacharyya))))


def behavior_distance_matrix(
    distributions: Sequence[Sequence[float]],
    *,
    metric: str = "hellinger",
) -> np.ndarray:
    if len(distributions) < 2:
        raise ValueError("behavior_distance_matrix requires at least two distributions")
    normalized = [normalize_distribution(item) for item in distributions]
    width = normalized[0].shape[0]
    if any(item.shape[0] != width for item in normalized):
        raise ValueError("all distributions must have matching support length")
    metric_name = str(metric).strip().lower()
    if metric_name not in {"hellinger", "fisher_rao"}:
        raise ValueError("metric must be 'hellinger' or 'fisher_rao'")
    distance = hellinger_distance if metric_name == "hellinger" else fisher_rao_distance
    count = len(normalized)
    matrix = np.zeros((count, count), dtype=np.float64)
    for left in range(count):
        for right in range(left + 1, count):
            # Round only at the matrix boundary so symmetric support configurations
            # do not acquire spurious rank differences from last-bit float noise.
            value = round(distance(normalized[left], normalized[right]), 12)
            matrix[left, right] = value
            matrix[right, left] = value
    return matrix


def _euclidean_distances(points: np.ndarray) -> np.ndarray:
    array = np.asarray(points, dtype=np.float64)
    if array.ndim != 2 or array.shape[0] < 2 or array.shape[1] < 1:
        raise ValueError("points must be an n-by-d array with n >= 2 and d >= 1")
    if not np.isfinite(array).all():
        raise ValueError("points must be finite")
    differences = array[:, None, :] - array[None, :, :]
    return np.sqrt(np.sum(differences * differences, axis=-1))


def isomap_geodesic_distances(
    points: np.ndarray,
    *,
    neighbors: int = 5,
) -> np.ndarray:
    """Return all-pairs shortest-path distances on a symmetric kNN graph.

    Raises if the kNN graph is disconnected rather than silently returning
    infinite or fabricated distances.
    """
    euclidean = _euclidean_distances(points)
    count = euclidean.shape[0]
    k = int(neighbors)
    if k < 1 or k >= count:
        raise ValueError("neighbors must satisfy 1 <= neighbors < n")
    adjacency: list[dict[int, float]] = [dict() for _ in range(count)]
    for node in range(count):
        order = sorted(
            (other for other in range(count) if other != node),
            key=lambda other: (float(euclidean[node, other]), other),
        )
        for other in order[:k]:
            weight = float(euclidean[node, other])
            adjacency[node][other] = min(weight, adjacency[node].get(other, math.inf))
            adjacency[other][node] = min(weight, adjacency[other].get(node, math.inf))

    geodesic = np.full((count, count), math.inf, dtype=np.float64)
    for source in range(count):
        distances = [math.inf] * count
        distances[source] = 0.0
        heap: list[tuple[float, int]] = [(0.0, source)]
        while heap:
            dist, node = heapq.heappop(heap)
            if dist > distances[node] + 1e-15:
                continue
            for neighbor, weight in adjacency[node].items():
                candidate = dist + weight
                if candidate < distances[neighbor] - 1e-15:
                    distances[neighbor] = candidate
                    heapq.heappush(heap, (candidate, neighbor))
        geodesic[source] = np.asarray(distances, dtype=np.float64)
    if not np.isfinite(geodesic).all():
        raise ValueError("kNN graph is disconnected; increase neighbors or provide a connected frame")
    return np.maximum(geodesic, geodesic.T)


def pairwise_values(matrix: np.ndarray) -> list[float]:
    array = np.asarray(matrix, dtype=np.float64)
    if array.ndim != 2 or array.shape[0] != array.shape[1]:
        raise ValueError("expected a square matrix")
    return [
        float(array[left, right])
        for left in range(array.shape[0])
        for right in range(left + 1, array.shape[0])
    ]


def rho_geo(
    activation_points: np.ndarray,
    behavior_distributions: Sequence[Sequence[float]],
    *,
    neighbors: int | None = None,
    behavior_metric: str = "hellinger",
) -> dict[str, Any]:
    """Correlate activation-manifold distances with behavior Hellinger distances.

    ``neighbors`` selects the Isomap geodesic distance on the activation manifold;
    when omitted, pairwise Euclidean activation distances are used.
    """
    activation_matrix = (
        isomap_geodesic_distances(activation_points, neighbors=int(neighbors))
        if neighbors is not None
        else _euclidean_distances(activation_points)
    )
    behavior_matrix = behavior_distance_matrix(
        behavior_distributions, metric=behavior_metric
    )
    if activation_matrix.shape != behavior_matrix.shape:
        raise ValueError("activation points and behavior distributions must have the same count")
    activation_pairs = pairwise_values(activation_matrix)
    behavior_pairs = pairwise_values(behavior_matrix)
    if len(activation_pairs) < 2:
        raise ValueError("rho_geo requires at least three observations")
    return {
        "schema_version": BEHAVIOR_GEOMETRY_SCHEMA_VERSION,
        "pair_count": len(activation_pairs),
        "activation_distance_method": "isomap_geodesic"
        if neighbors is not None
        else "euclidean",
        "neighbors": None if neighbors is None else int(neighbors),
        "behavior_metric": str(behavior_metric),
        "rho_geo": float(spearman_correlation(activation_pairs, behavior_pairs)),
        "pearson": float(pearson_correlation(activation_pairs, behavior_pairs)),
        "activation_distance_min": float(min(activation_pairs)),
        "activation_distance_max": float(max(activation_pairs)),
        "behavior_distance_min": float(min(behavior_pairs)),
        "behavior_distance_max": float(max(behavior_pairs)),
    }
