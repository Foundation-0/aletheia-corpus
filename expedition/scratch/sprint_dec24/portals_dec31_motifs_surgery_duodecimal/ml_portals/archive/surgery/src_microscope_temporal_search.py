"""Constant-context coarse-to-fine temporal search for onset localization in long traces.

Separates global detection (single-pass 256-token scan) from onset localization:
score four coarse strided quadrants in constant context, then zoom into four
contiguous fine windows inside the highest-scoring quadrant (8 calls vs. 16 brute force).
"""

from __future__ import annotations

from dataclasses import dataclass
from typing import Any, Callable, Sequence

import numpy as np


@dataclass(frozen=True)
class TemporalSearchResult:
    """Result of a two-stage constant-context coarse-to-fine temporal scan."""

    peak_score: float
    best_quadrant: int
    best_window: tuple[int, int]
    estimated_center: float
    coarse_scores: list[float]
    fine_scores: list[float] | None
    n_calls: int
    stopped_early: bool

    def to_dict(self) -> dict[str, Any]:
        return {
            "peak_score": round(self.peak_score, 6),
            "best_quadrant": self.best_quadrant,
            "best_window": list(self.best_window),
            "estimated_center": round(self.estimated_center, 3),
            "coarse_scores": [round(s, 6) for s in self.coarse_scores],
            "fine_scores": [round(s, 6) for s in self.fine_scores] if self.fine_scores is not None else None,
            "n_calls": self.n_calls,
            "stopped_early": self.stopped_early,
        }


def strided_window_indices(start: int, length: int, window_size: int = 16) -> list[int]:
    """Return `window_size` evenly spaced token indices spanning `[start, start + length - 1]`."""
    if length < 1 or window_size < 1:
        raise ValueError(f"length ({length}) and window_size ({window_size}) must be >= 1.")
    return np.linspace(start, start + length - 1, int(window_size)).round().astype(int).tolist()


def _slice_along_time(trajectory: Any, indices: Sequence[int]) -> Any:
    """Index time dimension `-2` for either `[T, d]` or `[L, T, d]` NumPy/PyTorch tensors."""
    idx_list = [int(i) for i in indices]
    if trajectory.ndim == 2:
        return trajectory[idx_list, :]
    if trajectory.ndim == 3:
        return trajectory[:, idx_list, :]
    raise ValueError(f"Expected trajectory [T, d] or [L, T, d], got shape {tuple(trajectory.shape)}.")


def _partition_bounds(start: int, end: int, n_parts: int) -> list[tuple[int, int]]:
    edges = np.linspace(start, end, int(n_parts) + 1).round().astype(int).tolist()
    return [(edges[i], max(edges[i] + 1, edges[i + 1])) for i in range(int(n_parts))]


def coarse_to_fine_search(
    trajectory: Any,
    score_window: Callable[[Any], float],
    *,
    n_quadrants: int = 4,
    n_subwindows: int = 4,
    window_size: int = 16,
    early_stop_threshold: float | None = None,
) -> TemporalSearchResult:
    """Pinpoint the onset window of a localized activation anomaly in constant context.

    Parameters
    ----------
    trajectory:
        Activation trajectory of shape `[T, d]` or `[L, T, d]` (NumPy array or PyTorch tensor).
    score_window:
        Callable receiving a fixed-width window slice (`[window_size, d]` or `[L, window_size, d]`)
        and returning a scalar anomaly score.
    early_stop_threshold:
        Optional threshold below which Stage 1 stops early as clean without zooming into Stage 2.
    """
    if trajectory.ndim not in (2, 3):
        raise ValueError(f"Expected trajectory [T, d] or [L, T, d], got shape {tuple(trajectory.shape)}.")
    seq_len = int(trajectory.shape[-2])
    if seq_len < 1:
        raise ValueError("trajectory time length must be >= 1.")

    # Stage 1: score each coarse quadrant with `window_size` evenly strided tokens
    quad_bounds = _partition_bounds(0, seq_len, n_quadrants)
    coarse_scores: list[float] = []
    for q_start, q_end in quad_bounds:
        q_indices = strided_window_indices(q_start, q_end - q_start, window_size=window_size)
        coarse_scores.append(float(score_window(_slice_along_time(trajectory, q_indices))))

    best_q = int(np.argmax(coarse_scores))
    q_start, q_end = quad_bounds[best_q]

    # Optional adaptive early stop when every coarse quadrant looks clean
    if early_stop_threshold is not None and coarse_scores[best_q] < float(early_stop_threshold):
        return TemporalSearchResult(
            peak_score=coarse_scores[best_q],
            best_quadrant=best_q,
            best_window=(q_start, q_end),
            estimated_center=0.5 * (q_start + q_end),
            coarse_scores=coarse_scores,
            fine_scores=None,
            n_calls=len(coarse_scores),
            stopped_early=True,
        )

    # Stage 2: zoom into contiguous fine sub-windows inside the highest-scoring quadrant
    fine_bounds = _partition_bounds(q_start, q_end, n_subwindows)
    fine_scores: list[float] = []
    for f_start, f_end in fine_bounds:
        f_indices = strided_window_indices(f_start, f_end - f_start, window_size=window_size)
        fine_scores.append(float(score_window(_slice_along_time(trajectory, f_indices))))

    best_sub = int(np.argmax(fine_scores))
    win_start, win_end = fine_bounds[best_sub]
    return TemporalSearchResult(
        peak_score=fine_scores[best_sub],
        best_quadrant=best_q,
        best_window=(win_start, win_end),
        estimated_center=0.5 * (win_start + win_end),
        coarse_scores=coarse_scores,
        fine_scores=fine_scores,
        n_calls=len(coarse_scores) + len(fine_scores),
        stopped_early=False,
    )


__all__ = ["TemporalSearchResult", "coarse_to_fine_search", "strided_window_indices"]
