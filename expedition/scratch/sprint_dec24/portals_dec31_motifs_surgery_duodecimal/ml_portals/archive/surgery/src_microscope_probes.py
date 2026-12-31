"""Closed-form covariance-regularized linear probes for sub-layer dissection and screening.

Provides three gradient-free float64 activation primitives:
  1. `CovarianceRidgeProbe`: pre-generation linear risk probe regularized by protected covariance.
  2. `DirectionRanker`: covariance-whitened difference-in-means ranking of candidate directions.
  3. `CollateralMonitor`: pre-rollout protected-subspace collateral shift screening.
"""

from __future__ import annotations

from dataclasses import dataclass
import math
from pathlib import Path
import time
from typing import Any, Mapping, Sequence

import numpy as np

from microscope.linalg.ridge import (
    EPS,
    NORM_EPS,
    compute_protected_subspaces,
    l2_normalize_rows,
    solve_protected_ridge,
    solve_whitened_direction,
    to_numpy_f64,
)

_ADVISORY_NOTE = (
    "Advisory activation-space prefilter only: never substitutes for held-out "
    "evaluation of cleanly disk-merged weights under official sampling."
)


def stack_layer_features(
    last: Any,
    *,
    mean: Any | None = None,
    logit_lens: Any | None = None,
) -> np.ndarray:
    """Stack L2-normalized multi-layer features `[N, L, d]` into a single `[N, D]` float64 matrix."""
    h_last = to_numpy_f64(last)
    if h_last.ndim == 2:
        h_last = h_last[:, None, :]
    if h_last.ndim != 3:
        raise ValueError(f"last must be 2D [N, d] or 3D [N, L, d], got {h_last.shape}.")
    h_last = l2_normalize_rows(h_last)
    parts = [h_last[:, i, :] for i in range(h_last.shape[1])]

    if mean is not None:
        h_mean = to_numpy_f64(mean)
        if h_mean.ndim == 2:
            h_mean = h_mean[:, None, :]
        if h_mean.ndim != 3 or h_mean.shape[0] != h_last.shape[0]:
            raise ValueError(f"mean shape {h_mean.shape} does not match batch size {h_last.shape[0]}.")
        h_mean = l2_normalize_rows(h_mean)
        parts.extend(h_mean[:, i, :] for i in range(h_mean.shape[1]))

    if logit_lens is not None:
        ll = to_numpy_f64(logit_lens)
        if ll.ndim == 3:
            ll = ll[:, -1, :]
        elif ll.ndim != 2:
            raise ValueError(f"logit_lens must be 2D [N, d] or 3D [N, K, d], got {ll.shape}.")
        if ll.shape[0] != h_last.shape[0]:
            raise ValueError(f"logit_lens batch size {ll.shape[0]} != last batch size {h_last.shape[0]}.")
        parts.append(l2_normalize_rows(ll))

    return np.concatenate(parts, axis=-1)


@dataclass(frozen=True)
class RiskScoreReport:
    raw_scores: list[float]
    probabilities: list[float]
    flagged_indices: list[int]
    threshold: float
    score_ms: float
    advisory_only: bool = True
    note: str = _ADVISORY_NOTE

    def to_dict(self) -> dict[str, Any]:
        return {
            "raw_scores": self.raw_scores,
            "probabilities": self.probabilities,
            "flagged_indices": self.flagged_indices,
            "n_scored": len(self.probabilities),
            "n_flagged": len(self.flagged_indices),
            "threshold": self.threshold,
            "score_ms": self.score_ms,
            "advisory_only": self.advisory_only,
            "note": self.note,
        }


@dataclass(frozen=True)
class CovarianceRidgeProbe:
    """Closed-form linear probe regularized against a protected-activation covariance matrix."""

    protected_mean: np.ndarray
    weights: np.ndarray
    platt_mid: float
    platt_scale: float
    alpha_protected: float
    ridge_lambda: float
    fit_ms: float
    layers: tuple[int, ...] = ()

    @property
    def feature_dim(self) -> int:
        return int(self.weights.shape[0])

    def score(self, x_eval: Any, *, threshold: float = 0.5) -> RiskScoreReport:
        t0 = time.perf_counter()
        xe = to_numpy_f64(x_eval)
        if xe.ndim == 1:
            xe = xe[None, :]
        if xe.ndim != 2 or xe.shape[1] != self.feature_dim:
            raise ValueError(f"Expected eval matrix [N, {self.feature_dim}], got {xe.shape}.")
        raw = (xe - self.protected_mean) @ self.weights
        logits = np.clip((raw - self.platt_mid) * self.platt_scale, -20.0, 20.0)
        probs = 1.0 / (1.0 + np.exp(-logits))
        flagged = [int(i) for i, p in enumerate(probs) if float(p) >= float(threshold)]
        return RiskScoreReport(
            raw_scores=[round(float(v), 6) for v in raw],
            probabilities=[round(float(p), 6) for p in probs],
            flagged_indices=flagged,
            threshold=float(threshold),
            score_ms=round((time.perf_counter() - t0) * 1000.0, 3),
        )

    def save_npz(self, path: str | Path) -> Path:
        out = Path(path)
        out.parent.mkdir(parents=True, exist_ok=True)
        np.savez(
            out,
            protected_mean=self.protected_mean,
            weights=self.weights,
            platt_mid=np.array([self.platt_mid], dtype=np.float64),
            platt_scale=np.array([self.platt_scale], dtype=np.float64),
            alpha_protected=np.array([self.alpha_protected], dtype=np.float64),
            ridge_lambda=np.array([self.ridge_lambda], dtype=np.float64),
            fit_ms=np.array([self.fit_ms], dtype=np.float64),
            layers=np.array(self.layers, dtype=np.int64),
        )
        return out

    @classmethod
    def load_npz(cls, path: str | Path) -> CovarianceRidgeProbe:
        with np.load(Path(path), allow_pickle=False) as data:
            return cls(
                protected_mean=np.ascontiguousarray(data["protected_mean"], dtype=np.float64),
                weights=np.ascontiguousarray(data["weights"], dtype=np.float64),
                platt_mid=float(data["platt_mid"][0]),
                platt_scale=float(data["platt_scale"][0]),
                alpha_protected=float(data["alpha_protected"][0]),
                ridge_lambda=float(data["ridge_lambda"][0]),
                fit_ms=float(data["fit_ms"][0]),
                layers=tuple(int(x) for x in data["layers"].tolist()),
            )


def fit_covariance_ridge_probe(
    x_cal: Any,
    y_cal: Any,
    x_protected: Any,
    *,
    alpha_protected: float = 4.0,
    ridge_lambda: float = 1.5,
    layers: Sequence[int] = (),
) -> CovarianceRidgeProbe:
    """Fit a closed-form covariance-regularized binary probe on calibration + protected states."""
    t0 = time.perf_counter()
    xc = to_numpy_f64(x_cal)
    xp = to_numpy_f64(x_protected)
    y_arr = np.asarray(y_cal, dtype=np.float64).reshape(-1)
    if y_arr.shape[0] != xc.shape[0]:
        raise ValueError(f"y_cal length {y_arr.shape[0]} != x_cal rows {xc.shape[0]}.")
    if not np.all((y_arr == 0.0) | (y_arr == 1.0)):
        raise ValueError("y_cal must contain binary 0/1 labels.")

    protected_mean = xp.mean(axis=0, keepdims=True)
    xc_c = xc - protected_mean
    xp_c = xp - protected_mean
    y_signed = (2.0 * y_arr - 1.0)[:, None]

    weights = solve_protected_ridge(
        xc_c, y_signed, xp_c, alpha_protected=alpha_protected, ridge_lambda=ridge_lambda
    ).reshape(-1)

    cal_scores = xc_c @ weights
    pos_mean = float(np.mean(cal_scores[y_arr == 1.0])) if np.any(y_arr == 1.0) else 0.5
    neg_mean = float(np.mean(cal_scores[y_arr == 0.0])) if np.any(y_arr == 0.0) else -0.5
    mid = 0.5 * (pos_mean + neg_mean)
    scale = 4.0 / max(abs(pos_mean - neg_mean), 1e-4)

    return CovarianceRidgeProbe(
        protected_mean=protected_mean,
        weights=weights,
        platt_mid=mid,
        platt_scale=scale,
        alpha_protected=float(alpha_protected),
        ridge_lambda=float(ridge_lambda),
        fit_ms=round((time.perf_counter() - t0) * 1000.0, 3),
        layers=tuple(int(l) for l in layers),
    )


@dataclass(frozen=True)
class DirectionRankReport:
    ranked_candidates: list[dict[str, Any]]
    recommended_ids: list[str]
    rank_ms: float
    calibrated_layers: tuple[int, ...]
    advisory_only: bool = True
    note: str = _ADVISORY_NOTE

    def to_dict(self) -> dict[str, Any]:
        return {
            "ranked_candidates": self.ranked_candidates,
            "recommended_ids": self.recommended_ids,
            "n_candidates": len(self.ranked_candidates),
            "calibrated_layers": list(self.calibrated_layers),
            "rank_ms": self.rank_ms,
            "advisory_only": self.advisory_only,
            "note": self.note,
        }


@dataclass(frozen=True)
class DirectionRanker:
    """Ranks candidate feature or circuit directions by covariance-whitened cosine alignment."""

    whitened_by_layer: dict[int, np.ndarray]
    ridge_lambda: float
    fit_ms: float

    @property
    def calibrated_layers(self) -> tuple[int, ...]:
        return tuple(sorted(self.whitened_by_layer.keys()))

    def rank(
        self,
        candidates: Sequence[Mapping[str, Any]],
        *,
        top_k: int | None = None,
        min_score: float = 0.0,
    ) -> DirectionRankReport:
        t0 = time.perf_counter()
        layers = self.calibrated_layers
        if not layers:
            raise ValueError("DirectionRanker has no calibrated layers.")

        scored: list[dict[str, Any]] = []
        for idx, cand in enumerate(candidates):
            cid = str(cand.get("id", f"cand_{idx:03d}"))
            lyr = int(cand["layer"])
            nearest = min(layers, key=lambda d: abs(d - lyr))
            vec = to_numpy_f64(cand["vec"]).reshape(-1)
            ref = self.whitened_by_layer[nearest]
            if vec.shape[0] != ref.shape[0]:
                raise ValueError(f"Candidate {cid!r} dim {vec.shape[0]} != L{nearest} dim {ref.shape[0]}.")
            v_norm = float(np.linalg.norm(vec))
            alignment = abs(float(np.dot(vec / (v_norm + NORM_EPS), ref)))
            row: dict[str, Any] = {
                "id": cid,
                "layer": lyr,
                "matched_calibrated_layer": nearest,
                "whitened_alignment": round(alignment, 6),
                "vec_norm": round(v_norm, 6),
            }
            if "kind" in cand:
                row["kind"] = str(cand["kind"])
            scored.append(row)

        scored.sort(key=lambda r: r["whitened_alignment"], reverse=True)
        for rank_idx, row in enumerate(scored, start=1):
            row["rank"] = rank_idx

        eligible = [r["id"] for r in scored if r["whitened_alignment"] >= float(min_score)]
        if top_k is not None:
            eligible = eligible[: max(0, int(top_k))]

        return DirectionRankReport(
            ranked_candidates=scored,
            recommended_ids=eligible,
            rank_ms=round((time.perf_counter() - t0) * 1000.0, 3),
            calibrated_layers=layers,
        )


def fit_direction_ranker(
    pos_by_layer: Mapping[int, Any],
    neg_by_layer: Mapping[int, Any],
    protected_by_layer: Mapping[int, Any],
    *,
    ridge_lambda: float = 50.0,
) -> DirectionRanker:
    """Fit per-layer covariance-whitened defect directions for candidate ranking."""
    t0 = time.perf_counter()
    shared_layers = sorted(
        {int(k) for k in pos_by_layer}
        & {int(k) for k in neg_by_layer}
        & {int(k) for k in protected_by_layer}
    )
    if not shared_layers:
        raise ValueError("No overlapping layer keys across pos, neg, and protected activations.")

    whitened = {
        lyr: solve_whitened_direction(
            pos_by_layer[lyr],
            neg_by_layer[lyr],
            protected_by_layer[lyr],
            ridge_lambda=ridge_lambda,
        )
        for lyr in shared_layers
    }
    return DirectionRanker(
        whitened_by_layer=whitened,
        ridge_lambda=float(ridge_lambda),
        fit_ms=round((time.perf_counter() - t0) * 1000.0, 3),
    )


@dataclass(frozen=True)
class CollateralReport:
    patch_name: str
    mean_relative_shift: float
    mean_protected_subspace_energy: float
    combined_damage_index: float
    per_pool: dict[str, dict[str, float]]
    rejected: bool
    damage_threshold: float
    score_ms: float
    advisory_only: bool = True
    note: str = _ADVISORY_NOTE

    def to_dict(self) -> dict[str, Any]:
        return {
            "patch_name": self.patch_name,
            "mean_relative_shift": self.mean_relative_shift,
            "mean_protected_subspace_energy": self.mean_protected_subspace_energy,
            "combined_damage_index": self.combined_damage_index,
            "per_pool": self.per_pool,
            "rejected": self.rejected,
            "damage_threshold": self.damage_threshold,
            "score_ms": self.score_ms,
            "advisory_only": self.advisory_only,
            "note": self.note,
        }


@dataclass(frozen=True)
class CollateralMonitor:
    """Measures how strongly `h_patched - h_base` collides with protected activation subspaces."""

    bases_by_pool: dict[str, list[np.ndarray]]
    base_norms_by_pool: dict[str, list[float]]
    top_k_subspace: int
    fit_ms: float

    @property
    def pools(self) -> tuple[str, ...]:
        return tuple(self.bases_by_pool.keys())

    def score_diffs(
        self,
        diff_by_pool: Mapping[str, Any],
        *,
        patch_name: str = "candidate_patch",
        damage_threshold: float = 0.08,
    ) -> CollateralReport:
        t0 = time.perf_counter()
        per_pool: dict[str, dict[str, float]] = {}
        rel_shifts: list[float] = []
        subspace_energies: list[float] = []

        for pool in self.pools:
            if pool not in diff_by_pool:
                raise ValueError(f"Missing required protected pool {pool!r} in diff_by_pool.")
            dh = to_numpy_f64(diff_by_pool[pool])
            if dh.ndim == 2:
                dh = dh[:, None, :]
            n_layers = len(self.bases_by_pool[pool])
            if dh.ndim != 3 or dh.shape[1] != n_layers:
                raise ValueError(f"Pool {pool!r} diff shape {dh.shape} does not match {n_layers} layers.")

            layer_rel, layer_sub = [], []
            for di in range(n_layers):
                d_l = dh[:, di, :]
                dn = np.linalg.norm(d_l, axis=-1)
                layer_rel.append(float(np.mean(dn / max(self.base_norms_by_pool[pool][di], 1e-6))))
                d_hat = d_l / (dn[:, None] + EPS)
                proj = d_hat @ self.bases_by_pool[pool][di].T
                layer_sub.append(float(np.mean(np.sum(proj * proj, axis=-1))))

            p_rel = float(np.mean(layer_rel))
            p_sub = float(np.mean(layer_sub))
            per_pool[pool] = {
                "mean_relative_shift": round(p_rel, 6),
                "mean_protected_subspace_energy": round(p_sub, 6),
            }
            rel_shifts.append(p_rel)
            subspace_energies.append(p_sub)

        mean_rel = float(np.mean(rel_shifts))
        mean_sub = float(np.mean(subspace_energies))
        combined = mean_rel * math.sqrt(max(mean_sub, 1e-6))
        return CollateralReport(
            patch_name=str(patch_name),
            mean_relative_shift=round(mean_rel, 6),
            mean_protected_subspace_energy=round(mean_sub, 6),
            combined_damage_index=round(combined, 6),
            per_pool=per_pool,
            rejected=combined >= float(damage_threshold),
            damage_threshold=float(damage_threshold),
            score_ms=round((time.perf_counter() - t0) * 1000.0, 3),
        )


def fit_collateral_monitor(
    base_protected_by_pool: Mapping[str, Any],
    *,
    top_k_subspace: int = 8,
) -> CollateralMonitor:
    """Fit orthonormal top-k protected subspaces per evaluation pool from base model activations."""
    t0 = time.perf_counter()
    if not base_protected_by_pool:
        raise ValueError("base_protected_by_pool must contain at least one protected pool.")
    if top_k_subspace < 1:
        raise ValueError(f"top_k_subspace must be >= 1, got {top_k_subspace}.")

    bases: dict[str, list[np.ndarray]] = {}
    norms: dict[str, list[float]] = {}
    for pool, raw_acts in base_protected_by_pool.items():
        hb = to_numpy_f64(raw_acts)
        if hb.ndim == 2:
            hb = hb[:, None, :]
        if hb.ndim != 3:
            raise ValueError(f"Pool {pool!r} activations must be 2D or 3D, got {hb.shape}.")
        pool_bases, pool_norms = compute_protected_subspaces(hb, top_k_subspace=top_k_subspace)
        bases[str(pool)] = pool_bases
        norms[str(pool)] = pool_norms

    return CollateralMonitor(
        bases_by_pool=bases,
        base_norms_by_pool=norms,
        top_k_subspace=int(top_k_subspace),
        fit_ms=round((time.perf_counter() - t0) * 1000.0, 3),
    )


def evaluate_patch_collateral(
    *,
    base_protected_by_pool: Mapping[str, Any],
    patch_diffs: Mapping[str, Mapping[str, Any]],
    top_k_subspace: int = 8,
    damage_threshold: float = 0.08,
    include_random_control: bool = True,
    seed: int = 20261228,
) -> dict[str, Any]:
    """Screen candidate patches against protected subspaces and an optional norm-matched noise control."""
    monitor = fit_collateral_monitor(base_protected_by_pool, top_k_subspace=top_k_subspace)
    reports: dict[str, dict[str, Any]] = {}
    passed, rejected = [], []
    highest_energy_patch: str | None = None
    highest_energy = -1.0

    for name, diffs in patch_diffs.items():
        rep = monitor.score_diffs(diffs, patch_name=str(name), damage_threshold=damage_threshold)
        reports[str(name)] = rep.to_dict()
        (rejected if rep.rejected else passed).append(str(name))
        if rep.mean_relative_shift > highest_energy:
            highest_energy = rep.mean_relative_shift
            highest_energy_patch = str(name)

    random_control: dict[str, Any] | None = None
    if include_random_control and highest_energy_patch is not None:
        rng = np.random.default_rng(int(seed))
        ref_diffs = patch_diffs[highest_energy_patch]
        rand_diffs: dict[str, np.ndarray] = {}
        for pool in monitor.pools:
            arr = to_numpy_f64(ref_diffs[pool])
            if arr.ndim == 2:
                arr = arr[:, None, :]
            noise = rng.standard_normal(arr.shape)
            noise_norms = np.linalg.norm(noise, axis=-1, keepdims=True) + NORM_EPS
            target_norms = np.linalg.norm(arr, axis=-1, keepdims=True)
            rand_diffs[pool] = (noise / noise_norms) * target_norms
        random_control = monitor.score_diffs(
            rand_diffs,
            patch_name=f"norm_matched_random_vs_{highest_energy_patch}",
            damage_threshold=damage_threshold,
        ).to_dict()

    return {
        "fit_ms": monitor.fit_ms,
        "pools": list(monitor.pools),
        "top_k_subspace": monitor.top_k_subspace,
        "damage_threshold": float(damage_threshold),
        "passed": passed,
        "rejected": rejected,
        "patches": reports,
        "norm_matched_random_control": random_control,
        "advisory_only": True,
    }


__all__ = [
    "CollateralMonitor",
    "CollateralReport",
    "CovarianceRidgeProbe",
    "DirectionRankReport",
    "DirectionRanker",
    "RiskScoreReport",
    "evaluate_patch_collateral",
    "fit_collateral_monitor",
    "fit_covariance_ridge_probe",
    "fit_direction_ranker",
    "solve_protected_ridge",
    "solve_whitened_direction",
    "stack_layer_features",
]
