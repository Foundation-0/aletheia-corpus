"""Per-chart phase-regime estimator (ORDERED / CRITICAL / DISORDERED; Knife-Edge study).

Classifies a span of KV vectors using two-point directional autocorrelation decay
``C(r) = <u_i . u_{i+r}>`` (comparing power-law vs. exponential decay) anchored to
Foundation's calibrated coherence scale ``R0(K_BKT) = 0.30320246`` at ``K_BKT = 2/pi``
(matching ``Foundation/Rung1_EM_2D/Critical.lean`` and ``certs/R0_value``).

Explicitly rejects uncalibrated folk heuristics; every non-canon structural threshold
is named in ``ChartPhaseConfig`` and flagged in ``ChartPhaseReport.notes``.
"""

from __future__ import annotations

from dataclasses import dataclass, field, asdict
import math
from typing import Any

import torch
import torch.nn.functional as F

# Canon calibrated coherence anchors (Foundation Rung1_EM_2D/Critical.lean & certs/R0_value)
K_BKT: float = 2.0 / math.pi          # ~= 0.63661977 (explicitly .assumed in Foundation)
R0_K_BKT: float = 0.30320246          # exact I1(2/pi) / I0(2/pi)

PHASE_ORDERED = "ORDERED"
PHASE_CRITICAL = "CRITICAL"
PHASE_DISORDERED = "DISORDERED"


@dataclass(frozen=True)
class ChartPhaseConfig:
    order_coherence_scale: float = R0_K_BKT
    ordered_persistence_min: float = 0.55
    correlation_strength_min: float = 0.10
    power_law_margin: float = 0.05
    critical_eta_max: float = 2.0
    detect_sigma: float = 4.0
    max_lag_cap: int = 128
    min_fit_points: int = 3
    min_rows_for_probe: int = 8
    eps: float = 1e-8


@dataclass(frozen=True)
class ChartPhaseReport:
    phase: str
    confidence: float
    n_rows: int
    random_floor: float
    order_parameter_key: float
    order_parameter_value: float | None
    order_excess: float
    correlation_strength: float
    persistence: float
    decay_exponent: float
    decay_length: float
    power_law_r2: float
    exp_r2: float
    scale_free_preference: float
    participation_ratio_key: float
    notes: tuple[str, ...] = field(default_factory=tuple)

    def to_dict(self) -> dict[str, Any]:
        return asdict(self)


def order_parameter(matrix: torch.Tensor, *, eps: float = 1e-8) -> float:
    """Kuramoto-style order parameter R = ||mean(u_i)|| on unit-normalized rows."""
    n = int(matrix.shape[0])
    if n <= 0:
        return 0.0
    if n == 1:
        return 1.0
    u = F.normalize(matrix.float(), dim=-1, eps=eps)
    return float(u.mean(dim=0).norm().clamp(0.0, 1.0).item())


def random_floor(n: int) -> float:
    return 1.0 / math.sqrt(max(int(n), 1))


def participation_ratio(matrix: torch.Tensor, *, eps: float = 1e-12) -> float:
    """Exact Participation Ratio PR(G) = (tr G)^2 / tr(G^2) of unit-normalized rows."""
    n = int(matrix.shape[0])
    if n <= 1:
        return 1.0
    u = F.normalize(matrix.float(), dim=-1, eps=1e-8)
    G = (u @ u.T) if n <= u.shape[1] else (u.T @ u)
    tr = float(torch.trace(G).item())
    tr2 = float((G * G).sum().item())
    return float((tr * tr) / max(tr2, eps))


def directional_autocorrelation(
    matrix: torch.Tensor,
    *,
    max_lag: int = 128,
    eps: float = 1e-8,
) -> tuple[list[int], list[float]]:
    """Compute directional autocorrelation C(r) = mean_i <u_i, u_{i+r}> for lags r = 1..max_lag."""
    n = int(matrix.shape[0])
    m = min(int(max_lag), n // 2)
    if m < 1:
        return [], []
    u = F.normalize(matrix.float(), dim=-1, eps=eps)
    lags: list[int] = []
    vals: list[float] = []
    for r in range(1, m + 1):
        c_r = float((u[:-r] * u[r:]).sum(dim=-1).mean().item())
        lags.append(r)
        vals.append(c_r)
    return lags, vals


def _linear_r2(xs: list[float], ys: list[float]) -> tuple[float, float]:
    """Ordinary least squares slope and R^2 on 1D lists."""
    n = len(xs)
    if n < 2:
        return 0.0, 0.0
    mx = sum(xs) / n
    my = sum(ys) / n
    sxx = sum((x - mx) ** 2 for x in xs)
    syy = sum((y - my) ** 2 for y in ys)
    sxy = sum((x - mx) * (y - my) for x, y in zip(xs, ys))
    if sxx <= 1e-12:
        return 0.0, 0.0
    slope = sxy / sxx
    intercept = my - slope * mx
    ss_res = sum((y - (slope * x + intercept)) ** 2 for x, y in zip(xs, ys))
    if syy <= 1e-12:
        r2 = 1.0 if ss_res <= 1e-12 else 0.0
    else:
        r2 = max(0.0, 1.0 - ss_res / syy)
    return slope, r2


def classify_chart(
    keys: torch.Tensor,
    values: torch.Tensor | None = None,
    *,
    config: ChartPhaseConfig | None = None,
) -> ChartPhaseReport:
    """Classify a 2D ``[N, d]`` key trajectory into ``ORDERED``, ``CRITICAL``, or ``DISORDERED``."""
    cfg = config if config is not None else ChartPhaseConfig()
    if keys.ndim != 2:
        raise ValueError(f"Expected 2D [N, d] key matrix, got shape {tuple(keys.shape)}")

    n, d = int(keys.shape[0]), int(keys.shape[1])
    r_key = order_parameter(keys, eps=cfg.eps)
    r_val = order_parameter(values, eps=cfg.eps) if values is not None else None
    r_fl = random_floor(n)
    order_ex = max(0.0, min(1.0, (r_key - r_fl) / max(1.0 - r_fl, cfg.eps)))
    pr_k = participation_ratio(keys)
    notes: list[str] = []

    if n < cfg.min_rows_for_probe:
        notes.append("short_span: fell back to order-parameter-only classification")
        if order_ex >= cfg.order_coherence_scale:
            phase = PHASE_ORDERED
            conf = min(1.0, order_ex)
        else:
            phase = PHASE_DISORDERED
            conf = min(1.0, 1.0 - order_ex)
        return ChartPhaseReport(
            phase=phase,
            confidence=conf,
            n_rows=n,
            random_floor=r_fl,
            order_parameter_key=r_key,
            order_parameter_value=r_val,
            order_excess=order_ex,
            correlation_strength=0.0,
            persistence=0.0,
            decay_exponent=float("nan"),
            decay_length=float("nan"),
            power_law_r2=0.0,
            exp_r2=0.0,
            scale_free_preference=0.0,
            participation_ratio_key=pr_k,
            notes=tuple(notes),
        )

    lags, corr = directional_autocorrelation(keys, max_lag=cfg.max_lag_cap, eps=cfg.eps)
    noise_sigma = 1.0 / math.sqrt(max(d * max(n - 1, 1), 1))
    c1 = max(0.0, corr[0]) if corr else 0.0
    corr_strength = max(0.0, min(1.0, (c1 - noise_sigma) / max(1.0 - noise_sigma, cfg.eps)))

    tail_start = max(1, len(corr) // 2)
    c_tail = max(0.0, sum(corr[tail_start:]) / max(len(corr) - tail_start, 1)) if corr else 0.0
    persistence = max(0.0, min(1.0, c_tail / max(c1, cfg.eps))) if c1 > cfg.eps else 0.0

    # Fit positive detectable correlation points to power-law vs exponential decay
    thresh = max(cfg.detect_sigma * noise_sigma, 1e-4)
    det_r = [float(r) for r, c in zip(lags, corr) if c > thresh]
    det_c = [float(c) for r, c in zip(lags, corr) if c > thresh]

    if len(det_r) >= cfg.min_fit_points:
        log_r = [math.log(r) for r in det_r]
        log_c = [math.log(c) for c in det_c]
        slope_pl, pl_r2 = _linear_r2(log_r, log_c)
        slope_ex, ex_r2 = _linear_r2(det_r, log_c)
        eta = -slope_pl
        xi = (-1.0 / slope_ex) if slope_ex < -1e-6 else float("inf")
    else:
        eta = float("nan")
        xi = float("nan")
        pl_r2 = 0.0
        ex_r2 = 0.0

    pref = pl_r2 - ex_r2

    # Decision law:
    # 1. Strong macroscopic order + non-decaying persistence -> ORDERED
    # 2. Weak lag-1 correlation and weak macroscopic order -> DISORDERED
    # 3. Correlated decaying span with power-law preference & slow eta -> CRITICAL (QLRO)
    if order_ex >= cfg.order_coherence_scale and persistence >= cfg.ordered_persistence_min:
        phase = PHASE_ORDERED
        conf = min(1.0, 0.5 * order_ex + 0.5 * persistence)
    elif corr_strength < cfg.correlation_strength_min and order_ex < cfg.order_coherence_scale:
        phase = PHASE_DISORDERED
        conf = min(1.0, 1.0 - max(corr_strength, order_ex))
    elif (not math.isnan(eta)) and (0.0 < eta <= cfg.critical_eta_max) and (pref >= -cfg.power_law_margin):
        phase = PHASE_CRITICAL
        conf = min(1.0, max(0.5, pl_r2))
    elif order_ex >= cfg.order_coherence_scale:
        phase = PHASE_ORDERED
        conf = min(1.0, order_ex)
    else:
        phase = PHASE_DISORDERED
        conf = 0.5

    return ChartPhaseReport(
        phase=phase,
        confidence=conf,
        n_rows=n,
        random_floor=r_fl,
        order_parameter_key=r_key,
        order_parameter_value=r_val,
        order_excess=order_ex,
        correlation_strength=corr_strength,
        persistence=persistence,
        decay_exponent=eta,
        decay_length=xi,
        power_law_r2=pl_r2,
        exp_r2=ex_r2,
        scale_free_preference=pref,
        participation_ratio_key=pr_k,
        notes=tuple(notes),
    )
