#!/usr/bin/env python3
"""M1 aletheia-homing-cx shared stdlib core: feature schema + binary metrics.

Pure Python stdlib (math only) so the SAME metric code path is used by the
torch trainer, the pure-stdlib inference CLI, and the zero-dependency test
suite -> live metric reproduction is exact by construction. Zero bare asserts.
Track S254 / EXP-Q122 Stage M1b.
"""
from __future__ import annotations

import math

T_BINS = 20
N_FEATURES = 19
HIDDEN = 64
N_PAIRS = 32
READOUT = 32
HORIZONS = (4, 8, 12, 20)
SEEDS = (42, 137, 2026)
# Fixed z-score clip after train-only mean/std normalization. Several event
# features are ~constant-zero in the train period (std floored to 1e-6) but fire
# on later agent-worker runs; without a clip their z-scores reach 1e4 and
# saturate every tanh/sigmoid. The clip is a fixed constant (no test fitting).
CLIP_Z = 6.0

FEATURE_NAMES = (
    "cum_bytes_log1p", "delta_bytes_log1p", "cum_lines_log1p", "delta_lines_log1p",
    "tool_call_delta", "tool_call_cum_log1p", "write_event_delta", "read_event_delta",
    "shell_event_delta", "unique_line_ratio", "bigram_repeat_ratio", "char_entropy",
    "line_len_mean_log1p", "line_len_std_log1p", "error_token_delta", "json_struct_ratio",
    "bytes_per_line_ratio", "velocity_ratio", "burstiness",
)
FI = {name: i for i, name in enumerate(FEATURE_NAMES)}

OUTCOME_OK = "OK"
OUTCOME_STALL = "STALL_TIMEOUT"
OUTCOME_FAIL = "FAIL_NONZERO"
HOMING_STATES = ("CONVERGING", "ORBITING", "DRIFTING", "UNCERTAIN")


def check(cond: bool, msg: str) -> None:
    if not cond:
        raise RuntimeError(msg)


def auroc(scores, labels) -> float:
    """Mann-Whitney U AUROC with mid-rank tie correction (== sklearn roc_auc_score)."""
    n = len(scores)
    n1 = sum(1 for x in labels if x == 1)
    n0 = n - n1
    if n1 == 0 or n0 == 0:
        return 0.5
    order = sorted(range(n), key=lambda i: scores[i])
    ranks = [0.0] * n
    i = 0
    while i < n:
        j = i
        while j + 1 < n and scores[order[j + 1]] == scores[order[i]]:
            j += 1
        avg = (i + j) / 2.0 + 1.0
        for k in range(i, j + 1):
            ranks[order[k]] = avg
        i = j + 1
    sum_pos = sum(ranks[i] for i in range(n) if labels[i] == 1)
    u = sum_pos - n1 * (n1 + 1) / 2.0
    return float(u / (n1 * n0))


def average_precision(scores, labels) -> float:
    """Step-interpolated PR-AUC with tie grouping (== sklearn average_precision_score)."""
    n = len(scores)
    npos = sum(1 for x in labels if x == 1)
    if npos == 0:
        return 0.0
    order = sorted(range(n), key=lambda i: -scores[i])
    tp = fp = 0
    ap = 0.0
    prev_recall = 0.0
    i = 0
    while i < n:
        j = i
        while j + 1 < n and scores[order[j + 1]] == scores[order[i]]:
            j += 1
        for k in range(i, j + 1):
            if labels[order[k]] == 1:
                tp += 1
            else:
                fp += 1
        recall = tp / npos
        precision = tp / (tp + fp)
        ap += (recall - prev_recall) * precision
        prev_recall = recall
        i = j + 1
    return float(ap)


def f1_at(scores, labels, thr: float) -> float:
    tp = fp = fn = 0
    for s, y in zip(scores, labels):
        p = 1 if s >= thr else 0
        if p == 1 and y == 1:
            tp += 1
        elif p == 1 and y == 0:
            fp += 1
        elif p == 0 and y == 1:
            fn += 1
    if tp == 0:
        return 0.0
    prec = tp / (tp + fp)
    rec = tp / (tp + fn)
    return float(2 * prec * rec / (prec + rec))


def best_f1_threshold(scores, labels) -> tuple:
    """Deterministic max-F1 threshold over observed score values (pred >= thr)."""
    best_thr, best_f1 = 0.5, -1.0
    for thr in sorted(set(scores)):
        f1 = f1_at(scores, labels, thr)
        if f1 > best_f1 + 1e-12:
            best_f1, best_thr = f1, thr
    if best_f1 < 0:
        best_thr, best_f1 = 0.5, f1_at(scores, labels, 0.5)
    return float(best_thr), float(best_f1)


def brier(scores, labels) -> float:
    n = len(scores)
    if n == 0:
        return 0.0
    return float(sum((s - y) ** 2 for s, y in zip(scores, labels)) / n)


def sigmoid(x: float) -> float:
    if x >= 0.0:
        return 1.0 / (1.0 + math.exp(-x))
    e = math.exp(x)
    return e / (1.0 + e)
