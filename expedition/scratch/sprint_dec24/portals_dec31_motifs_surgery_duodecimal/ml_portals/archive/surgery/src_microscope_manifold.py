"""Unsupervised geometric manifold filter (PCA-64 + unit Mahalanobis + norm consistency).

Fit strictly on unlabeled mixed normal prompts and clean generations before trusting
raw-vector decision-model scores. Never use semantic coherence logits as a noise filter.
"""

from __future__ import annotations

from dataclasses import dataclass
import json
from pathlib import Path
import time
from typing import Any, Sequence

import numpy as np

from microscope.linalg.manifold_math import (
    calibrate_manifold_thresholds,
    normalize_activation_shape,
    score_layer_manifold,
)
from microscope.linalg.ridge import to_numpy_f64

DEFAULT_GATE_METRICS: tuple[str, ...] = ("pca_uncentered", "norm_profile_neg_err")


@dataclass(frozen=True)
class ManifoldReport:
    """In-manifold verification result for a batch of raw residual activations."""

    passed: list[bool]
    scores: dict[str, list[float]]
    metrics_checked: tuple[str, ...]
    threshold_key: str
    score_ms: float

    @property
    def pass_rate(self) -> float:
        return float(np.mean(self.passed)) if self.passed else 0.0

    def to_dict(self) -> dict[str, Any]:
        return {
            "n_items": len(self.passed),
            "n_passed": int(sum(self.passed)),
            "pass_rate": round(self.pass_rate, 6),
            "passed": self.passed,
            "metrics_checked": list(self.metrics_checked),
            "threshold_key": self.threshold_key,
            "scores": self.scores,
            "score_ms": self.score_ms,
        }


@dataclass(frozen=True)
class ManifoldFilter:
    """Per-layer unsupervised PCA and Mahalanobis detector calibrated via out-of-fold CV."""

    layers_stats: list[dict[str, Any]]
    oof_thresholds: dict[str, dict[str, float]]
    n_components: int
    max_mahalanobis_rank: int
    fit_ms: float

    @property
    def n_layers(self) -> int:
        return len(self.layers_stats)

    @classmethod
    def fit(
        cls,
        clean_activations: Any,
        *,
        n_components: int = 64,
        max_mahalanobis_rank: int = 256,
        n_folds: int = 5,
        seed: int = 20261228,
    ) -> ManifoldFilter:
        """Fit strictly unsupervised stats and out-of-fold thresholds on clean activations."""
        t0 = time.perf_counter()
        clean_lkd = normalize_activation_shape(to_numpy_f64(clean_activations))
        stats, thresholds = calibrate_manifold_thresholds(
            clean_lkd,
            n_components=n_components,
            max_mahalanobis_rank=max_mahalanobis_rank,
            n_folds=n_folds,
            seed=seed,
        )
        return cls(
            layers_stats=stats,
            oof_thresholds=thresholds,
            n_components=int(n_components),
            max_mahalanobis_rank=int(max_mahalanobis_rank),
            fit_ms=round((time.perf_counter() - t0) * 1000.0, 3),
        )

    def score(self, activations: Any) -> dict[str, np.ndarray]:
        """Compute all geometric in-manifold scores for `[N, L, K, d]` (or 2D/3D) activations."""
        x_lkd = normalize_activation_shape(to_numpy_f64(activations))
        return score_layer_manifold(self.layers_stats, x_lkd)

    def check(
        self,
        activations: Any,
        *,
        metrics: Sequence[str] = DEFAULT_GATE_METRICS,
        threshold_key: str = "oof_min",
    ) -> ManifoldReport:
        """Flag items that pass every selected out-of-fold geometric threshold."""
        t0 = time.perf_counter()
        raw_scores = self.score(activations)
        checked = tuple(str(m) for m in metrics)
        if not checked:
            raise ValueError("metrics must contain at least one metric name.")

        n_items = len(next(iter(raw_scores.values())))
        passed_mask = np.ones(n_items, dtype=bool)
        for metric in checked:
            if metric not in raw_scores or metric not in self.oof_thresholds:
                raise KeyError(f"Unknown manifold metric {metric!r}.")
            if threshold_key not in self.oof_thresholds[metric]:
                raise KeyError(f"Unknown threshold key {threshold_key!r}.")
            cutoff = float(self.oof_thresholds[metric][threshold_key])
            passed_mask &= raw_scores[metric] >= (cutoff - 1e-12)

        rounded = {k: [round(float(v), 6) for v in vals] for k, vals in raw_scores.items()}
        return ManifoldReport(
            passed=[bool(flag) for flag in passed_mask.tolist()],
            scores=rounded,
            metrics_checked=checked,
            threshold_key=str(threshold_key),
            score_ms=round((time.perf_counter() - t0) * 1000.0, 3),
        )

    def save_npz(self, path: str | Path) -> Path:
        """Persist fitted layer subspaces and out-of-fold thresholds to a compact .npz file."""
        out = Path(path)
        out.parent.mkdir(parents=True, exist_ok=True)
        payload: dict[str, Any] = {
            "meta_json": np.array(
                json.dumps({
                    "n_layers": self.n_layers,
                    "n_components": self.n_components,
                    "max_mahalanobis_rank": self.max_mahalanobis_rank,
                    "fit_ms": self.fit_ms,
                    "oof_thresholds": self.oof_thresholds,
                })
            )
        }
        array_keys = (
            "mu", "vt_c", "vt_m", "eigs_m",
            "mu_u", "mu_unit_dir", "vt_uc", "vt_um", "eigs_um", "vt_raw",
        )
        scalar_keys = ("lam_raw", "lam_unit", "mu_log_norm", "mu_norm")
        for idx, lm in enumerate(self.layers_stats):
            for key in array_keys:
                payload[f"L{idx}_{key}"] = np.ascontiguousarray(lm[key], dtype=np.float64)
            for key in scalar_keys:
                payload[f"L{idx}_{key}"] = np.array([float(lm[key])], dtype=np.float64)
        np.savez(out, **payload)
        return out

    @classmethod
    def load_npz(cls, path: str | Path) -> ManifoldFilter:
        """Reload a previously saved ManifoldFilter without pickle."""
        array_keys = (
            "mu", "vt_c", "vt_m", "eigs_m",
            "mu_u", "mu_unit_dir", "vt_uc", "vt_um", "eigs_um", "vt_raw",
        )
        scalar_keys = ("lam_raw", "lam_unit", "mu_log_norm", "mu_norm")
        with np.load(Path(path), allow_pickle=False) as data:
            meta = json.loads(str(data["meta_json"].item()))
            layers_stats: list[dict[str, Any]] = []
            for idx in range(int(meta["n_layers"])):
                lm: dict[str, Any] = {}
                for key in array_keys:
                    lm[key] = np.ascontiguousarray(data[f"L{idx}_{key}"], dtype=np.float64)
                for key in scalar_keys:
                    lm[key] = float(data[f"L{idx}_{key}"][0])
                layers_stats.append(lm)
        return cls(
            layers_stats=layers_stats,
            oof_thresholds=dict(meta["oof_thresholds"]),
            n_components=int(meta["n_components"]),
            max_mahalanobis_rank=int(meta["max_mahalanobis_rank"]),
            fit_ms=float(meta["fit_ms"]),
        )


__all__ = ["DEFAULT_GATE_METRICS", "ManifoldFilter", "ManifoldReport"]
