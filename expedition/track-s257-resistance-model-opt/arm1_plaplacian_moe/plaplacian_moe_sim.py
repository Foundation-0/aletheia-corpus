#!/usr/bin/env python3
"""EXP-Q125 (Track S257) Arm 1: Fluid p-Laplacian MoE Routing & Physarum Continuous Pruning.

Pure Python standard library ONLY (zero NumPy, zero PyTorch, zero GPU, <100 MiB RAM).
Run:
  PYTHONDONTWRITEBYTECODE=1 python3 -I -B plaplacian_moe_sim.py [--out-dir DIR] [--quick]

Implements:
  1. Exact-Q (fractions.Fraction) oracle via exact_q_oracle.py (Theorems Q1a, Q1b, Q2).
  2. Matched 8-expert top-2 ReLU^2 MoE training across seeds [42, 137, 2026] on:
       (a) Real Track S254 dataset (m6-harness-oracle, group-disjoint splits, train-only features),
       (b) Controlled Zipfian-skewed 8-regime nonlinear classification benchmark (zipf_regime8).
  3. Head-to-head routers (identical param count, init, optimizer, batch order):
       - B0_softmax_naive: standard top-2 softmax (no aux loss)
       - B1_softmax_aux: Switch/GShard top-2 softmax + aux load-balance loss (alpha=0.05)
       - B2_router_bias: DeepSeek-V3 / Ergo sigmoid top-2 + sign-step router_bias (gamma=0.005)
       - M_turbulent_p3: Parameter-free turbulent p=3 back-pressure conductance router
                         R_e(u) = 1 + (E * u_e)^(p-1), IRLS-damped EMA, 0 aux loss, 0 bias step
       - p-sweep: p in {1.5, 2.0, 3.0, 4.0}
  4. Phase 1b (Physarum continuous pruning p->1+): dynamic flux-conductance erosion vs
     one-shot L1 magnitude pruning and random pruning at sparsities {25%, 50%, 75%}.
  5. Mandatory R5 falsification controls:
       - R5_inverted_pressure (sign-flipped back-pressure rewarding congestion)
       - R5_shuffled_labels (permuted training labels -> chance-level held-out F1)
       - R5_random_prune (random 75% pruning -> trails Physarum pruning)
"""
from __future__ import annotations

import argparse
from collections import Counter
import hashlib
import json
import math
import os
import random
import re
import sys
import time

SCRIPT_DIR = os.path.dirname(os.path.abspath(__file__))
if SCRIPT_DIR not in sys.path:
    sys.path.insert(0, SCRIPT_DIR)

import exact_q_oracle  # noqa: E402

SCHEMA_RESULTS = "s257.arm1.results.v1"
SCHEMA_VERDICT = "s257.arm1.verdict.v1"

SEEDS_FULL = (42, 137, 2026)
SEEDS_QUICK = (42,)

N_EXPERTS = 8
TOP_K = 2
HIDDEN_DIM = 16
BATCH_SIZE = 32
BASE_LR = 0.015
WEIGHT_DECAY = 1e-4
ADAM_BETA1 = 0.9
ADAM_BETA2 = 0.999
ADAM_EPS = 1e-8

B1_AUX_ALPHA = 0.05
B2_BIAS_STEP = 0.005
P_SWEEP_VALUES = (1.5, 2.0, 3.0, 4.0)

EPOCHS_M6 = 30
EPOCHS_ZIPF = 25
EPOCHS_QUICK = 8

PRUNE_SPARSITIES = (0.25, 0.50, 0.75)
PHYSARUM_STEPS = 20
PHYSARUM_GAMMA = 0.2
PHYSARUM_ETA = 0.2
PHYSARUM_MU = 1.25

M6_EXPECTED_SHA256 = "2ee7a38bd063ca2a092cd3117157ebfb5bab443e65b245d69edd753b4a7a556b"
M6_LANES = (
    "LANE_ML_QUANT_INFERENCE",
    "LANE_FORMAL_LEAN_MATH",
    "LANE_SYSTEMS_UI_HOOKS",
    "LANE_UPSTREAM_PR_OPS",
    "LANE_EXCAVATION_RESEARCH",
)
M6_VOCAB_TERMS = 43
M6_CUE_CLIP = 5.0
M6_CUE_SCALE = 0.5
TOKEN_RE = re.compile(r"[a-z0-9_]{2,}")

# Kill-gate preregistered thresholds (locked in PREREG_Q125.md)
KG_THRESHOLDS = {
    "kg1_bias_cv_tol": 0.05,
    "kg1_f1_drop_tol": 0.01,
    "kg3_m6_shuffled_f1_max": 0.28,
    "kg3_zipf_shuffled_f1_max": 0.32,
}


def require_ok(cond: bool, msg: str) -> None:
    if not cond:
        raise RuntimeError(msg)


def sha256_bytes(data: bytes) -> str:
    return hashlib.sha256(data).hexdigest()


def sha256_file(path: str) -> str:
    with open(path, "rb") as fh:
        return sha256_bytes(fh.read())


def sanitize_home_path(path: str) -> str:
    home = os.path.expanduser("~")
    abs_p = os.path.abspath(path)
    if abs_p == home:
        return "$HOME"
    prefix = home + os.sep
    if abs_p.startswith(prefix):
        return "$HOME/" + abs_p[len(prefix):]
    return abs_p


def canonical_json_bytes(obj: object) -> bytes:
    text = json.dumps(obj, indent=2, sort_keys=True, allow_nan=False) + "\n"
    return text.encode("utf-8")


def write_json(path: str, obj: object) -> str:
    raw = canonical_json_bytes(obj)
    with open(path, "wb") as fh:
        fh.write(raw)
    return sha256_bytes(raw)


def write_text(path: str, content: str) -> str:
    raw = content.encode("utf-8")
    with open(path, "wb") as fh:
        fh.write(raw)
    return sha256_bytes(raw)


def _sigmoid(x: float) -> float:
    if x >= 0.0:
        z = math.exp(-x)
        return 1.0 / (1.0 + z)
    z = math.exp(x)
    return z / (1.0 + z)


def _softmax(logits: list[float]) -> list[float]:
    m = max(logits)
    exps = [math.exp(v - m) for v in logits]
    inv = 1.0 / sum(exps)
    return [v * inv for v in exps]


def _top2_indices(scores: list[float]) -> tuple[int, int]:
    """Deterministic top-2 indices (strictly higher score wins; ties break to smaller index)."""
    b0 = 0
    s0 = scores[0]
    b1 = 1
    s1 = scores[1]
    if s1 > s0:
        b0, b1 = b1, b0
        s0, s1 = s1, s0
    for idx in range(2, len(scores)):
        v = scores[idx]
        if v > s0:
            b1 = b0
            s1 = s0
            b0 = idx
            s0 = v
        elif v > s1:
            b1 = idx
            s1 = v
    return b0, b1


def _mean_std(vals: list[float]) -> tuple[float, float]:
    require_ok(len(vals) > 0, "Cannot compute mean/std of empty sequence")
    mu = sum(vals) / len(vals)
    var = sum((v - mu) * (v - mu) for v in vals) / len(vals)
    return mu, math.sqrt(var)


def compute_classification_metrics(
    y_true: list[int],
    y_pred: list[int],
    n_classes: int,
) -> dict:
    require_ok(len(y_true) == len(y_pred) and len(y_true) > 0, "Invalid label vectors")
    correct = 0
    tp = [0] * n_classes
    fp = [0] * n_classes
    fn = [0] * n_classes
    for yt, yp in zip(y_true, y_pred):
        if yt == yp:
            correct += 1
            tp[yt] += 1
        else:
            fp[yp] += 1
            fn[yt] += 1
    f1s: list[float] = []
    for c in range(n_classes):
        denom = 2 * tp[c] + fp[c] + fn[c]
        f1s.append((2.0 * tp[c] / denom) if denom > 0 else 0.0)
    return {
        "accuracy": correct / len(y_true),
        "macro_f1": sum(f1s) / n_classes,
        "per_class_f1": f1s,
    }


def compute_load_metrics(counts: list[int]) -> dict:
    n_exp = len(counts)
    total = sum(counts)
    require_ok(total > 0 and n_exp > 0, "Empty routing counts")
    shares = [c / total for c in counts]
    uniform = 1.0 / n_exp
    mean_s = uniform
    var_s = sum((s - mean_s) * (s - mean_s) for s in shares) / n_exp
    cv = math.sqrt(var_s) / mean_s
    max_share = max(shares)
    min_share = min(shares)
    active = sum(1 for s in shares if s >= 0.02)
    ent = 0.0
    for s in shares:
        if s > 0.0:
            ent -= s * math.log(s)
    norm_ent = ent / math.log(n_exp) if n_exp > 1 else 1.0
    phi3 = sum(s * s * s for s in shares)
    return {
        "load_cv": cv,
        "max_expert_share": max_share,
        "min_expert_share": min_share,
        "active_experts": active,
        "routing_entropy_norm": norm_ent,
        "phi3_energy": phi3,
        "expert_shares": shares,
    }


# ---------------------------------------------------------------------------
# Datasets: (A) Real Track S254 m6-harness-oracle, (B) Zipfian 8-regime
# ---------------------------------------------------------------------------

def _default_m6_corpus_path() -> str:
    return os.path.join(
        os.path.expanduser("~"),
        "hf-releases",
        "aletheia-micromodels",
        "m6-harness-oracle",
        "data",
        "oracle_corpus.jsonl",
    )


def _structural_cues(text: str) -> list[float]:
    n_chars = len(text)
    toks = TOKEN_RE.findall(text.lower())
    n_toks = len(toks)
    n_lines = text.count("\n") + 1
    sym_cnt = sum(1 for ch in text if not ch.isalnum() and not ch.isspace())
    up_cnt = sum(1 for ch in text if ch.isupper())
    return [
        math.log1p(n_chars),
        math.log1p(n_toks),
        n_lines / max(1, n_toks),
        sym_cnt / max(1, n_chars),
        up_cnt / max(1, n_chars),
    ]


def load_m6_dataset(corpus_path: str | None = None) -> dict:
    """Load Track S254 m6-harness-oracle group-disjoint corpus with strict train-only features."""
    path = corpus_path or _default_m6_corpus_path()
    require_ok(os.path.isfile(path), f"Missing M6 corpus at {sanitize_home_path(path)}")
    with open(path, "rb") as fh:
        raw = fh.read()
    digest = sha256_bytes(raw)
    require_ok(
        digest == M6_EXPECTED_SHA256,
        f"M6 corpus SHA-256 mismatch: got {digest}, expected {M6_EXPECTED_SHA256}",
    )

    lane_to_id = {name: idx for idx, name in enumerate(M6_LANES)}
    rows = [json.loads(line) for line in raw.decode("utf-8").splitlines() if line.strip()]
    splits_raw: dict[str, list[dict]] = {"train": [], "val": [], "test": []}
    for row in rows:
        sp = row["split"]
        require_ok(sp in splits_raw, f"Unexpected split {sp}")
        require_ok(row["task_lane"] in lane_to_id, f"Unexpected task_lane {row['task_lane']}")
        splits_raw[sp].append(row)

    # Verify strict group-disjoint splits (zero leakage)
    group_sets = {sp: {r["group_id"] for r in splits_raw[sp]} for sp in splits_raw}
    require_ok(not (group_sets["train"] & group_sets["val"]), "Group leak train/val in M6")
    require_ok(not (group_sets["train"] & group_sets["test"]), "Group leak train/test in M6")
    require_ok(not (group_sets["val"] & group_sets["test"]), "Group leak val/test in M6")

    train_rows = splits_raw["train"]
    n_train = len(train_rows)
    n_classes = len(M6_LANES)
    class_counts = [0] * n_classes
    doc_freq: Counter[str] = Counter()
    class_df: dict[str, list[int]] = {}

    for r in train_rows:
        cid = lane_to_id[r["task_lane"]]
        class_counts[cid] += 1
        uniq = set(TOKEN_RE.findall(r["text"].lower()))
        for tok in uniq:
            doc_freq[tok] += 1
            arr = class_df.get(tok)
            if arr is None:
                arr = [0] * n_classes
                class_df[tok] = arr
            arr[cid] += 1

    # Chi-squared class-discriminative vocabulary selection strictly on train
    scored_terms: list[tuple[float, str]] = []
    for tok, df_t in doc_freq.items():
        if df_t < 3 or df_t > n_train - 3:
            continue
        chi2 = 0.0
        obs_arr = class_df[tok]
        for c in range(n_classes):
            n_c = class_counts[c]
            exp_p = (df_t * n_c) / n_train
            exp_a = ((n_train - df_t) * n_c) / n_train
            obs_p = obs_arr[c]
            obs_a = n_c - obs_p
            if exp_p > 0.0:
                d = obs_p - exp_p
                chi2 += (d * d) / exp_p
            if exp_a > 0.0:
                d = obs_a - exp_a
                chi2 += (d * d) / exp_a
        scored_terms.append((chi2, tok))

    scored_terms.sort(key=lambda item: (-item[0], item[1]))
    require_ok(len(scored_terms) >= M6_VOCAB_TERMS, "Insufficient M6 train vocabulary")
    vocab_list = [tok for _, tok in scored_terms[:M6_VOCAB_TERMS]]
    vocab_idx = {tok: i for i, tok in enumerate(vocab_list)}
    idf = [math.log((1.0 + n_train) / (1.0 + doc_freq[tok])) + 1.0 for tok in vocab_list]

    # Fit structural cue scaler strictly on train
    train_cues = [_structural_cues(r["text"]) for r in train_rows]
    n_cues = len(train_cues[0])
    cue_mu: list[float] = []
    cue_sd: list[float] = []
    for j in range(n_cues):
        mu, sd = _mean_std([row_c[j] for row_c in train_cues])
        cue_mu.append(mu)
        cue_sd.append(sd if sd > 1e-6 else 1e-6)

    def _featurize(split_rows: list[dict]) -> tuple[list[list[float]], list[int]]:
        xs: list[list[float]] = []
        ys: list[int] = []
        for r in split_rows:
            counts = Counter(TOKEN_RE.findall(r["text"].lower()))
            vec = [0.0] * M6_VOCAB_TERMS
            norm_sq = 0.0
            for tok, cnt in counts.items():
                j = vocab_idx.get(tok)
                if j is not None:
                    val = (1.0 + math.log(cnt)) * idf[j]
                    vec[j] = val
                    norm_sq += val * val
            if norm_sq > 0.0:
                inv_n = 1.0 / math.sqrt(norm_sq)
                vec = [v * inv_n for v in vec]
            raw_cues = _structural_cues(r["text"])
            for j in range(n_cues):
                z = (raw_cues[j] - cue_mu[j]) / cue_sd[j]
                if z > M6_CUE_CLIP:
                    z = M6_CUE_CLIP
                elif z < -M6_CUE_CLIP:
                    z = -M6_CUE_CLIP
                vec.append(z * M6_CUE_SCALE)
            xs.append(vec)
            ys.append(lane_to_id[r["task_lane"]])
        return xs, ys

    x_tr, y_tr = _featurize(splits_raw["train"])
    x_va, y_va = _featurize(splits_raw["val"])
    x_te, y_te = _featurize(splits_raw["test"])

    return {
        "name": "m6_harness_oracle",
        "source": sanitize_home_path(path),
        "corpus_sha256": digest,
        "d_in": M6_VOCAB_TERMS + n_cues,
        "n_classes": n_classes,
        "class_names": list(M6_LANES),
        "splits": {
            "train": (x_tr, y_tr),
            "val": (x_va, y_va),
            "test": (x_te, y_te),
        },
        "split_sizes": {"train": len(y_tr), "val": len(y_va), "test": len(y_te)},
        "group_disjoint_verified": True,
    }


def _gram_schmidt_3x3(rng: random.Random) -> list[list[float]]:
    """Deterministic 3x3 orthogonal rotation matrix."""
    vecs: list[list[float]] = []
    for _ in range(3):
        while True:
            v = [rng.gauss(0.0, 1.0) for _ in range(3)]
            for u in vecs:
                dot = v[0] * u[0] + v[1] * u[1] + v[2] * u[2]
                v = [v[k] - dot * u[k] for k in range(3)]
            norm = math.sqrt(v[0] * v[0] + v[1] * v[1] + v[2] * v[2])
            if norm > 1e-3:
                vecs.append([v[k] / norm for k in range(3)])
                break
    return vecs


def build_zipf_regime8_dataset(dataset_seed: int = 202601) -> dict:
    """Controlled Zipfian-skewed 8-regime 4-class benchmark stressing MoE expert collapse.

    8 orthogonal 3D subspaces in R^24 (d_in=24), each with its own orthogonal rotation and
    distinct class-quadrant permutation so expert specialization genuinely matters.
    Train split (960) follows Zipf(s=1.35); val (320) and test (480) are regime-balanced.
    """
    rng = random.Random(dataset_seed)
    n_regimes = 8
    d_in = 24
    n_classes = 4
    zipf_s = 1.35

    rotations = [_gram_schmidt_3x3(rng) for _ in range(n_regimes)]
    # Distinct permutation of the 4 quadrants per regime
    perms: list[list[int]] = []
    for r in range(n_regimes):
        p = [0, 1, 2, 3]
        rng.shuffle(p)
        perms.append(p)
    # Regime centroid signs in local coordinates
    offsets = [[(1.3 if ((r >> k) & 1) == 0 else -1.3) for k in range(3)] for r in range(n_regimes)]

    # Exact Zipf counts summing to 960
    raw_weights = [(r + 1) ** (-zipf_s) for r in range(n_regimes)]
    w_sum = sum(raw_weights)
    n_train = 960
    train_regime_counts = [max(16, int(round(n_train * w / w_sum))) for w in raw_weights]
    diff = n_train - sum(train_regime_counts)
    train_regime_counts[0] += diff

    def _sample_regime(r: int, count: int, srng: random.Random) -> tuple[list[list[float]], list[int]]:
        xs: list[list[float]] = []
        ys: list[int] = []
        rot = rotations[r]
        perm = perms[r]
        off = offsets[r]
        base = 3 * r
        for _ in range(count):
            q_id = srng.randrange(4)
            s0 = 1.2 if (q_id & 1) else -1.2
            s1 = 1.2 if (q_id & 2) else -1.2
            u0 = s0 + srng.gauss(0.0, 0.38)
            u1 = s1 + srng.gauss(0.0, 0.38)
            u2 = srng.gauss(0.0, 0.5)
            # Rotate + shift inside regime r's 3D subspace
            vec = [srng.gauss(0.0, 0.12) for _ in range(d_in)]
            for k in range(3):
                vec[base + k] += (
                    rot[k][0] * u0 + rot[k][1] * u1 + rot[k][2] * u2 + off[k]
                )
            label = perm[q_id]
            # 5% irreducible label noise
            if srng.random() < 0.05:
                label = (label + 1 + srng.randrange(n_classes - 1)) % n_classes
            xs.append(vec)
            ys.append(label)
        return xs, ys

    tr_x: list[list[float]] = []
    tr_y: list[int] = []
    va_x: list[list[float]] = []
    va_y: list[int] = []
    te_x: list[list[float]] = []
    te_y: list[int] = []

    tr_rng = random.Random(dataset_seed + 11)
    va_rng = random.Random(dataset_seed + 22)
    te_rng = random.Random(dataset_seed + 33)

    for r in range(n_regimes):
        x_part, y_part = _sample_regime(r, train_regime_counts[r], tr_rng)
        tr_x.extend(x_part)
        tr_y.extend(y_part)
        x_part, y_part = _sample_regime(r, 40, va_rng)
        va_x.extend(x_part)
        va_y.extend(y_part)
        x_part, y_part = _sample_regime(r, 60, te_rng)
        te_x.extend(x_part)
        te_y.extend(y_part)

    # Shuffle train order deterministically
    order = list(range(len(tr_x)))
    tr_rng.shuffle(order)
    tr_x = [tr_x[i] for i in order]
    tr_y = [tr_y[i] for i in order]

    return {
        "name": "zipf_regime8",
        "source": f"synthetic_deterministic(seed={dataset_seed},zipf_s={zipf_s})",
        "corpus_sha256": sha256_bytes(
            json.dumps({"seed": dataset_seed, "counts": train_regime_counts}, sort_keys=True).encode("utf-8")
        ),
        "d_in": d_in,
        "n_classes": n_classes,
        "class_names": ["CLASS_0", "CLASS_1", "CLASS_2", "CLASS_3"],
        "train_regime_counts": train_regime_counts,
        "splits": {
            "train": (tr_x, tr_y),
            "val": (va_x, va_y),
            "test": (te_x, te_y),
        },
        "split_sizes": {"train": len(tr_y), "val": len(va_y), "test": len(te_y)},
        "group_disjoint_verified": True,
    }


# ---------------------------------------------------------------------------
# Pure-Python 8-Expert Top-2 ReLU^2 MoE Model + Matched Routers + Adam
# ---------------------------------------------------------------------------

class MicroMoE:
    """Matched 8-expert top-2 ReLU^2 Mixture-of-Experts with pluggable routers."""

    def __init__(
        self,
        d_in: int,
        n_classes: int,
        seed: int,
        router_kind: str,
        p_exp: float = 3.0,
        n_experts: int = N_EXPERTS,
        hidden_dim: int = HIDDEN_DIM,
    ) -> None:
        self.d_in = d_in
        self.n_classes = n_classes
        self.n_experts = n_experts
        self.hidden_dim = hidden_dim
        self.router_kind = router_kind
        self.p_exp = p_exp

        rng = random.Random(seed)
        r_scale = math.sqrt(2.0 / (d_in + n_experts))
        w1_scale = math.sqrt(2.0 / d_in)
        w2_scale = math.sqrt(1.0 / hidden_dim)

        # Trainable parameters: identical layout and count across ALL router kinds
        self.w_r = [[rng.gauss(0.0, r_scale) for _ in range(d_in)] for _ in range(n_experts)]
        self.b_r = [0.0] * n_experts

        self.w1 = [
            [[rng.gauss(0.0, w1_scale) for _ in range(d_in)] for _ in range(hidden_dim)]
            for _ in range(n_experts)
        ]
        self.b1 = [[0.0] * hidden_dim for _ in range(n_experts)]

        self.w2 = [
            [[rng.gauss(0.0, w2_scale) for _ in range(hidden_dim)] for _ in range(n_classes)]
            for _ in range(n_experts)
        ]
        self.b2 = [[0.0] * n_classes for _ in range(n_experts)]

        # Non-gradient router state (identical E-vector size across routers)
        self.router_bias = [0.0] * n_experts
        self.ema_load = [1.0 / n_experts] * n_experts
        self.wall_resistance = [1.0] * n_experts

        # Optional per-channel conductance mask D_{e,h} for Phase 1b pruning (default 1.0)
        self.channel_conductance = [[1.0] * hidden_dim for _ in range(n_experts)]

    def param_count(self) -> int:
        e = self.n_experts
        d = self.d_in
        h = self.hidden_dim
        c = self.n_classes
        return e * (d + 1) + e * (h * d + h + c * h + c)

    def resistance_factors(self) -> list[float]:
        """Quasi-static conductance multiplier m_e > 0 for sigmoid-based routers."""
        e = self.n_experts
        if self.router_kind == "turbulent":
            return [1.0 / r for r in self.wall_resistance]
        if self.router_kind == "turbulent_prop":
            exp_pow = self.p_exp - 1.0
            return [1.0 / (1.0 + ((e * u) ** exp_pow)) for u in self.ema_load]
        if self.router_kind == "r5_inverted":
            return list(self.wall_resistance)
        return [1.0] * e

    def route_sample(self, x: list[float], mults: list[float]) -> tuple[int, int, float, float, list[float]]:
        """Return (e0, e1, w0, w1, aux_probs_or_sigmoids)."""
        e_cnt = self.n_experts
        d_in = self.d_in
        w_r = self.w_r
        b_r = self.b_r
        logits = [0.0] * e_cnt
        for e in range(e_cnt):
            row = w_r[e]
            acc = b_r[e]
            for i in range(d_in):
                xi = x[i]
                if xi != 0.0:
                    acc += row[i] * xi
            logits[e] = acc

        kind = self.router_kind
        if kind == "softmax_naive" or kind == "softmax_aux":
            probs = _softmax(logits)
            e0, e1 = _top2_indices(probs)
            denom = probs[e0] + probs[e1]
            if denom <= 1e-15:
                w0, w1 = 0.5, 0.5
            else:
                inv = 1.0 / denom
                w0 = probs[e0] * inv
                w1 = probs[e1] * inv
            return e0, e1, w0, w1, probs

        sigs = [_sigmoid(z) for z in logits]
        if kind == "router_bias":
            rb = self.router_bias
            sel = [sigs[e] + rb[e] for e in range(e_cnt)]
            e0, e1 = _top2_indices(sel)
            denom = sigs[e0] + sigs[e1]
            if denom <= 1e-15:
                w0, w1 = 0.5, 0.5
            else:
                inv = 1.0 / denom
                w0 = sigs[e0] * inv
                w1 = sigs[e1] * inv
            return e0, e1, w0, w1, sigs

        if kind == "turbulent" or kind == "turbulent_prop" or kind == "r5_inverted":
            g = [sigs[e] * mults[e] for e in range(e_cnt)]
            e0, e1 = _top2_indices(g)
            denom = g[e0] + g[e1]
            if denom <= 1e-15:
                w0, w1 = 0.5, 0.5
            else:
                inv = 1.0 / denom
                w0 = g[e0] * inv
                w1 = g[e1] * inv
            return e0, e1, w0, w1, sigs

        raise ValueError(f"Unknown router_kind: {kind}")

    def forward_expert(self, e: int, x: list[float]) -> tuple[list[float], list[float], list[float]]:
        """Forward single expert e; returns (raw_relu, gated_h, out_logits)."""
        d_in = self.d_in
        h_dim = self.hidden_dim
        c_dim = self.n_classes
        w1_e = self.w1[e]
        b1_e = self.b1[e]
        cond_e = self.channel_conductance[e]
        raw_r = [0.0] * h_dim
        h_vec = [0.0] * h_dim
        for h in range(h_dim):
            row = w1_e[h]
            acc = b1_e[h]
            for i in range(d_in):
                xi = x[i]
                if xi != 0.0:
                    acc += row[i] * xi
            if acc > 0.0:
                raw_r[h] = acc
                h_vec[h] = acc * acc * cond_e[h]
        w2_e = self.w2[e]
        b2_e = self.b2[e]
        out = [0.0] * c_dim
        for c in range(c_dim):
            row2 = w2_e[c]
            acc2 = b2_e[c]
            for h in range(h_dim):
                hh = h_vec[h]
                if hh != 0.0:
                    acc2 += row2[h] * hh
            out[c] = acc2
        return raw_r, h_vec, out

    def forward_logits(self, x: list[float], mults: list[float] | None = None) -> tuple[list[float], int, int]:
        m = mults if mults is not None else self.resistance_factors()
        e0, e1, w0, w1, _ = self.route_sample(x, m)
        _, _, y0 = self.forward_expert(e0, x)
        _, _, y1 = self.forward_expert(e1, x)
        logits = [w0 * y0[c] + w1 * y1[c] for c in range(self.n_classes)]
        return logits, e0, e1

    def evaluate(self, xs: list[list[float]], ys: list[int]) -> dict:
        mults = self.resistance_factors()
        counts = [0] * self.n_experts
        preds: list[int] = []
        total_loss = 0.0
        for x, y in zip(xs, ys):
            logits, e0, e1 = self.forward_logits(x, mults)
            counts[e0] += 1
            counts[e1] += 1
            probs = _softmax(logits)
            p_y = probs[y]
            total_loss -= math.log(p_y if p_y > 1e-15 else 1e-15)
            best_c = 0
            best_v = logits[0]
            for c in range(1, self.n_classes):
                if logits[c] > best_v:
                    best_v = logits[c]
                    best_c = c
            preds.append(best_c)
        cls_m = compute_classification_metrics(ys, preds, self.n_classes)
        load_m = compute_load_metrics(counts)
        return {
            "accuracy": cls_m["accuracy"],
            "macro_f1": cls_m["macro_f1"],
            "ce_loss": total_loss / len(ys),
            "load_cv": load_m["load_cv"],
            "max_expert_share": load_m["max_expert_share"],
            "min_expert_share": load_m["min_expert_share"],
            "active_experts": load_m["active_experts"],
            "routing_entropy_norm": load_m["routing_entropy_norm"],
            "phi3_energy": load_m["phi3_energy"],
            "expert_shares": load_m["expert_shares"],
        }


def _zero_like_model(model: MicroMoE) -> tuple:
    e_cnt, d_in, h_dim, c_dim = model.n_experts, model.d_in, model.hidden_dim, model.n_classes
    gw_r = [[0.0] * d_in for _ in range(e_cnt)]
    gb_r = [0.0] * e_cnt
    gw1 = [[[0.0] * d_in for _ in range(h_dim)] for _ in range(e_cnt)]
    gb1 = [[0.0] * h_dim for _ in range(e_cnt)]
    gw2 = [[[0.0] * h_dim for _ in range(c_dim)] for _ in range(e_cnt)]
    gb2 = [[0.0] * c_dim for _ in range(e_cnt)]
    return gw_r, gb_r, gw1, gb1, gw2, gb2


def compute_batch_gradients(
    model: MicroMoE,
    batch_x: list[list[float]],
    batch_y: list[int],
    aux_alpha: float = B1_AUX_ALPHA,
) -> tuple[float, tuple, list[int]]:
    """Exact mini-batch forward + backward; returns (ce_loss, grads, expert_counts)."""
    bsz = len(batch_x)
    require_ok(bsz > 0, "Empty batch")
    inv_b = 1.0 / bsz
    e_cnt = model.n_experts
    d_in = model.d_in
    h_dim = model.hidden_dim
    c_dim = model.n_classes
    kind = model.router_kind

    mults = model.resistance_factors()
    gw_r, gb_r, gw1, gb1, gw2, gb2 = _zero_like_model(model)
    counts = [0] * e_cnt
    total_ce = 0.0
    aux_cache: list[tuple[list[float], list[float]]] = []

    for x, y in zip(batch_x, batch_y):
        e0, e1, w0, w1, aux_v = model.route_sample(x, mults)
        counts[e0] += 1
        counts[e1] += 1
        if kind == "softmax_aux":
            aux_cache.append((x, aux_v))

        r0, h0, y0 = model.forward_expert(e0, x)
        r1, h1, y1 = model.forward_expert(e1, x)
        logits = [w0 * y0[c] + w1 * y1[c] for c in range(c_dim)]
        probs = _softmax(logits)
        p_y = probs[y]
        total_ce -= math.log(p_y if p_y > 1e-15 else 1e-15)

        do = [probs[c] * inv_b for c in range(c_dim)]
        do[y] -= inv_b

        # Gradient w.r.t. top-2 weights
        gw0 = 0.0
        gw1_s = 0.0
        for c in range(c_dim):
            doc = do[c]
            gw0 += doc * y0[c]
            gw1_s += doc * y1[c]

        mean_gw = w0 * gw0 + w1 * gw1_s
        if kind == "softmax_naive" or kind == "softmax_aux":
            dz0 = w0 * (gw0 - mean_gw)
            dz1 = w1 * (gw1_s - mean_gw)
        else:
            # Exact for router_bias, turbulent, and r5_inverted: w_e * (1 - s_e) * (gw_e - sum w_j gw_j)
            dz0 = w0 * (1.0 - aux_v[e0]) * (gw0 - mean_gw)
            dz1 = w1 * (1.0 - aux_v[e1]) * (gw1_s - mean_gw)

        gb_r[e0] += dz0
        gb_r[e1] += dz1
        gwr0 = gw_r[e0]
        gwr1 = gw_r[e1]
        for i in range(d_in):
            xi = x[i]
            if xi != 0.0:
                gwr0[i] += dz0 * xi
                gwr1[i] += dz1 * xi

        # Backprop through both active experts
        for e_id, w_e, r_vec, h_vec in ((e0, w0, r0, h0), (e1, w1, r1, h1)):
            w2_e = model.w2[e_id]
            gw2_e = gw2[e_id]
            gb2_e = gb2[e_id]
            gw1_e = gw1[e_id]
            gb1_e = gb1[e_id]
            cond_e = model.channel_conductance[e_id]

            dy = [w_e * do[c] for c in range(c_dim)]
            dh = [0.0] * h_dim
            for c in range(c_dim):
                dyc = dy[c]
                gb2_e[c] += dyc
                gw2_ec = gw2_e[c]
                w2_ec = w2_e[c]
                for h in range(h_dim):
                    hh = h_vec[h]
                    if hh != 0.0:
                        gw2_ec[h] += dyc * hh
                    if r_vec[h] > 0.0:
                        dh[h] += w2_ec[h] * dyc

            for h in range(h_dim):
                rh = r_vec[h]
                if rh > 0.0:
                    da = dh[h] * (2.0 * rh * cond_e[h])
                    gb1_e[h] += da
                    gw1_eh = gw1_e[h]
                    for i in range(d_in):
                        xi = x[i]
                        if xi != 0.0:
                            gw1_eh[i] += da * xi

    # Switch/GShard auxiliary load-balancing loss gradient (B1_softmax_aux ONLY)
    if kind == "softmax_aux":
        total_assign = TOP_K * bsz
        f_vec = [cnt / total_assign for cnt in counts]
        coeff = aux_alpha * e_cnt * inv_b
        for x, probs in aux_cache:
            dot_pf = 0.0
            for e in range(e_cnt):
                dot_pf += probs[e] * f_vec[e]
            for e in range(e_cnt):
                dz_aux = coeff * probs[e] * (f_vec[e] - dot_pf)
                gb_r[e] += dz_aux
                gwr_e = gw_r[e]
                for i in range(d_in):
                    xi = x[i]
                    if xi != 0.0:
                        gwr_e[i] += dz_aux * xi

    return total_ce * inv_b, (gw_r, gb_r, gw1, gb1, gw2, gb2), counts


def _adam_update_1d(
    param: list[float],
    grad: list[float],
    m: list[float],
    v: list[float],
    lr: float,
    wd: float,
    bc1: float,
    bc2: float,
) -> None:
    b1 = ADAM_BETA1
    b2 = ADAM_BETA2
    om1 = 1.0 - b1
    om2 = 1.0 - b2
    eps = ADAM_EPS
    for i in range(len(param)):
        g = grad[i]
        if wd != 0.0:
            g += wd * param[i]
        mi = b1 * m[i] + om1 * g
        vi = b2 * v[i] + om2 * g * g
        m[i] = mi
        v[i] = vi
        param[i] -= lr * (mi * bc1) / (math.sqrt(vi * bc2) + eps)


def train_moe(
    dataset: dict,
    seed: int,
    router_kind: str,
    p_exp: float = 3.0,
    epochs: int = EPOCHS_M6,
    shuffle_labels: bool = False,
) -> tuple[MicroMoE, dict]:
    """Train matched MicroMoE and evaluate on val and held-out test splits."""
    x_tr, y_tr_orig = dataset["splits"]["train"]
    x_va, y_va = dataset["splits"]["val"]
    x_te, y_te = dataset["splits"]["test"]

    if shuffle_labels:
        shuf_rng = random.Random(seed * 7919 + 31337)
        y_tr = list(y_tr_orig)
        shuf_rng.shuffle(y_tr)
    else:
        y_tr = y_tr_orig

    model = MicroMoE(
        d_in=dataset["d_in"],
        n_classes=dataset["n_classes"],
        seed=seed,
        router_kind=router_kind,
        p_exp=p_exp,
    )

    # Adam moment buffers
    m_state = _zero_like_model(model)
    v_state = _zero_like_model(model)
    mw_r, mb_r, mw1, mb1, mw2, mb2 = m_state
    vw_r, vb_r, vw1, vb1, vw2, vb2 = v_state

    n_train = len(x_tr)
    e_cnt = model.n_experts
    step = 0
    total_steps = max(1, epochs * ((n_train + BATCH_SIZE - 1) // BATCH_SIZE))
    # IRLS stability-damped step h_p <= 1 / (E * max(1, p - 1))
    h_wall = 1.0 / (e_cnt * max(1.0, p_exp - 1.0))
    eta_u = 0.25 / max(1.0, p_exp - 1.0)

    batch_rng = random.Random(seed * 10007 + 991)
    last_epoch_counts = [0] * e_cnt

    for ep in range(epochs):
        order = list(range(n_train))
        batch_rng.shuffle(order)
        ep_counts = [0] * e_cnt

        for start in range(0, n_train, BATCH_SIZE):
            idx_slice = order[start:start + BATCH_SIZE]
            bx = [x_tr[i] for i in idx_slice]
            by = [y_tr[i] for i in idx_slice]

            _, grads, counts = compute_batch_gradients(model, bx, by, aux_alpha=B1_AUX_ALPHA)
            gw_r, gb_r, gw1, gb1, gw2, gb2 = grads

            for e in range(e_cnt):
                ep_counts[e] += counts[e]

            step += 1
            # Matched cosine LR schedule across ALL routers
            cos_mult = 0.1 + 0.9 * 0.5 * (1.0 + math.cos(math.pi * (step - 1) / total_steps))
            lr = BASE_LR * cos_mult
            bc1 = 1.0 / (1.0 - (ADAM_BETA1 ** step))
            bc2 = 1.0 / (1.0 - (ADAM_BETA2 ** step))

            _adam_update_1d(model.b_r, gb_r, mb_r, vb_r, lr, 0.0, bc1, bc2)
            for e in range(e_cnt):
                _adam_update_1d(model.w_r[e], gw_r[e], mw_r[e], vw_r[e], lr, WEIGHT_DECAY, bc1, bc2)
                _adam_update_1d(model.b1[e], gb1[e], mb1[e], vb1[e], lr, 0.0, bc1, bc2)
                _adam_update_1d(model.b2[e], gb2[e], mb2[e], vb2[e], lr, 0.0, bc1, bc2)
                for h in range(model.hidden_dim):
                    _adam_update_1d(model.w1[e][h], gw1[e][h], mw1[e][h], vw1[e][h], lr, WEIGHT_DECAY, bc1, bc2)
                for c in range(model.n_classes):
                    _adam_update_1d(model.w2[e][c], gw2[e][c], mw2[e][c], vw2[e][c], lr, WEIGHT_DECAY, bc1, bc2)

            # Router online load-balance state updates (non-gradient, matched mini-batch statistics)
            total_assign = TOP_K * len(bx)
            f_batch = [cnt / total_assign for cnt in counts]
            if router_kind == "router_bias":
                target = 1.0 / e_cnt
                for e in range(e_cnt):
                    err = target - f_batch[e]
                    if err > 0.0:
                        model.router_bias[e] += B2_BIAS_STEP
                    elif err < 0.0:
                        model.router_bias[e] -= B2_BIAS_STEP
            elif router_kind == "turbulent" or router_kind == "r5_inverted":
                step_h = h_wall * cos_mult
                exp_pow = p_exp - 1.0
                for e in range(e_cnt):
                    ratio = 0.5 * (1.0 + ((e_cnt * f_batch[e]) ** exp_pow))
                    model.wall_resistance[e] *= ratio ** step_h
                log_gm = sum(math.log(r if r > 1e-12 else 1e-12) for r in model.wall_resistance) / e_cnt
                gm = math.exp(log_gm)
                for e in range(e_cnt):
                    r_norm = model.wall_resistance[e] / gm
                    if r_norm < 1e-3:
                        r_norm = 1e-3
                    elif r_norm > 1e3:
                        r_norm = 1e3
                    model.wall_resistance[e] = r_norm
            elif router_kind == "turbulent_prop":
                om = 1.0 - eta_u
                for e in range(e_cnt):
                    model.ema_load[e] = om * model.ema_load[e] + eta_u * f_batch[e]

        last_epoch_counts = ep_counts

    train_load = compute_load_metrics(last_epoch_counts)
    val_eval = model.evaluate(x_va, y_va)
    test_eval = model.evaluate(x_te, y_te)

    record = {
        "seed": seed,
        "router_kind": router_kind,
        "p_exp": p_exp,
        "shuffle_labels": shuffle_labels,
        "param_count": model.param_count(),
        "train_load_cv": train_load["load_cv"],
        "train_max_expert_share": train_load["max_expert_share"],
        "train_active_experts": train_load["active_experts"],
        "val_macro_f1": val_eval["macro_f1"],
        "val_accuracy": val_eval["accuracy"],
        "val_ce_loss": val_eval["ce_loss"],
        "test_macro_f1": test_eval["macro_f1"],
        "test_accuracy": test_eval["accuracy"],
        "test_ce_loss": test_eval["ce_loss"],
        "test_load_cv": test_eval["load_cv"],
        "test_max_expert_share": test_eval["max_expert_share"],
        "test_min_expert_share": test_eval["min_expert_share"],
        "test_active_experts": test_eval["active_experts"],
        "test_routing_entropy_norm": test_eval["routing_entropy_norm"],
        "test_phi3_energy": test_eval["phi3_energy"],
        "test_expert_shares": test_eval["expert_shares"],
    }
    return model, record


# ---------------------------------------------------------------------------
# Phase 1b: Physarum Continuous Pruning (p -> 1+) vs L1 Magnitude & Random
# ---------------------------------------------------------------------------

def _channel_flux_train(model: MicroMoE, x_tr: list[list[float]], y_tr: list[int]) -> list[list[float]]:
    """Measure routed activation-gradient energy flux |h_{e,h} * dL/dh_{e,h}| strictly on train."""
    e_cnt = model.n_experts
    h_dim = model.hidden_dim
    c_dim = model.n_classes
    flux = [[0.0] * h_dim for _ in range(e_cnt)]
    mults = model.resistance_factors()
    inv_n = 1.0 / len(x_tr)

    for x, y in zip(x_tr, y_tr):
        e0, e1, w0, w1, _ = model.route_sample(x, mults)
        _, h0, y0 = model.forward_expert(e0, x)
        _, h1, y1 = model.forward_expert(e1, x)
        logits = [w0 * y0[c] + w1 * y1[c] for c in range(c_dim)]
        probs = _softmax(logits)
        do = list(probs)
        do[y] -= 1.0

        for e_id, w_e, h_vec in ((e0, w0, h0), (e1, w1, h1)):
            w2_e = model.w2[e_id]
            fl_e = flux[e_id]
            dy = [w_e * do[c] for c in range(c_dim)]
            for h in range(h_dim):
                hh = h_vec[h]
                if hh != 0.0:
                    dh = 0.0
                    for c in range(c_dim):
                        dh += w2_e[c][h] * dy[c]
                    # Taylor first-order loss energy flux: |h * dL/dh|
                    fl_e[h] += abs(hh * dh) * inv_n
    return flux


def run_physarum_pruning_benchmark(
    model: MicroMoE,
    dataset: dict,
    seed: int,
    physarum_steps: int = PHYSARUM_STEPS,
) -> dict:
    """Compare Physarum continuous conductance erosion vs one-shot L1 magnitude & random pruning."""
    x_tr, y_tr = dataset["splits"]["train"]
    x_te, y_te = dataset["splits"]["test"]
    e_cnt = model.n_experts
    h_dim = model.hidden_dim
    n_channels = e_cnt * h_dim

    # Save pristine conductance
    saved_cond = [list(row) for row in model.channel_conductance]

    # 0% unpruned baseline
    model.channel_conductance = [[1.0] * h_dim for _ in range(e_cnt)]
    base_eval = model.evaluate(x_te, y_te)

    # 1. Physarum continuous conductance dynamics on TRAIN split ONLY
    cond = [[1.0] * h_dim for _ in range(e_cnt)]
    om_g = 1.0 - PHYSARUM_GAMMA
    for _ in range(physarum_steps):
        model.channel_conductance = [list(row) for row in cond]
        flux = _channel_flux_train(model, x_tr, y_tr)
        total_f = sum(sum(row) for row in flux)
        mean_f = (total_f / n_channels) if total_f > 0.0 else 1.0
        inv_mf = 1.0 / (mean_f + 1e-12)
        for e in range(e_cnt):
            for h in range(h_dim):
                norm_q = flux[e][h] * inv_mf
                d_new = om_g * cond[e][h] + PHYSARUM_ETA * (norm_q ** PHYSARUM_MU)
                if d_new < 1e-9:
                    d_new = 1e-9
                elif d_new > 10.0:
                    d_new = 10.0
                cond[e][h] = d_new

    phys_scores: list[tuple[float, int, int]] = []
    for e in range(e_cnt):
        for h in range(h_dim):
            phys_scores.append((cond[e][h], e, h))
    phys_scores.sort(key=lambda t: (t[0], t[1], t[2]))

    # 2. One-shot static L1 magnitude scores
    mag_scores: list[tuple[float, int, int]] = []
    for e in range(e_cnt):
        for h in range(h_dim):
            l1 = sum(abs(v) for v in model.w1[e][h]) + abs(model.b1[e][h])
            l1 += sum(abs(model.w2[e][c][h]) for c in range(model.n_classes))
            mag_scores.append((l1, e, h))
    mag_scores.sort(key=lambda t: (t[0], t[1], t[2]))

    # 3. Seeded random pruning ranking (R5 control)
    prng = random.Random(seed * 1009 + 17)
    rand_pairs = [(e, h) for e in range(e_cnt) for h in range(h_dim)]
    prng.shuffle(rand_pairs)
    rand_scores = [(float(idx), e, h) for idx, (e, h) in enumerate(rand_pairs)]

    methods = {
        "M_physarum_prune": phys_scores,
        "B0_magnitude_prune": mag_scores,
        "B1_random_prune": rand_scores,
    }

    out: dict[str, dict] = {
        "unpruned": {
            "test_macro_f1": base_eval["macro_f1"],
            "test_accuracy": base_eval["accuracy"],
        }
    }
    for m_name, ranking in methods.items():
        sp_map: dict[str, dict] = {}
        for sp in PRUNE_SPARSITIES:
            n_zero = int(round(sp * n_channels))
            mask = [[1.0] * h_dim for _ in range(e_cnt)]
            for idx in range(n_zero):
                _, e_id, h_id = ranking[idx]
                mask[e_id][h_id] = 0.0
            model.channel_conductance = mask
            ev = model.evaluate(x_te, y_te)
            sp_key = f"{int(round(sp * 100))}pct"
            sp_map[sp_key] = {
                "sparsity": sp,
                "zeroed_channels": n_zero,
                "total_channels": n_channels,
                "test_macro_f1": ev["macro_f1"],
                "test_accuracy": ev["accuracy"],
                "test_ce_loss": ev["ce_loss"],
            }
        out[m_name] = sp_map

    # Restore pristine conductance
    model.channel_conductance = saved_cond
    return out


# ---------------------------------------------------------------------------
# Aggregation, Strict Verdict Derivation, and Report Rendering
# ---------------------------------------------------------------------------

def _aggregate_router_runs(runs: list[dict]) -> dict:
    keys = (
        "train_load_cv",
        "train_max_expert_share",
        "train_active_experts",
        "val_macro_f1",
        "val_accuracy",
        "test_macro_f1",
        "test_accuracy",
        "test_ce_loss",
        "test_load_cv",
        "test_max_expert_share",
        "test_active_experts",
        "test_routing_entropy_norm",
        "test_phi3_energy",
    )
    summary: dict[str, object] = {
        "n_seeds": len(runs),
        "param_count": runs[0]["param_count"],
        "router_kind": runs[0]["router_kind"],
        "p_exp": runs[0]["p_exp"],
    }
    for k in keys:
        vals = [float(r[k]) for r in runs]
        mu, sd = _mean_std(vals)
        summary[f"{k}_mean"] = mu
        summary[f"{k}_std"] = sd
    return summary


def _aggregate_pruning_runs(prune_runs: list[dict]) -> dict:
    unp_f1, unp_f1_sd = _mean_std([r["unpruned"]["test_macro_f1"] for r in prune_runs])
    unp_acc, unp_acc_sd = _mean_std([r["unpruned"]["test_accuracy"] for r in prune_runs])
    agg: dict[str, object] = {
        "n_seeds": len(prune_runs),
        "unpruned": {
            "test_macro_f1_mean": unp_f1,
            "test_macro_f1_std": unp_f1_sd,
            "test_accuracy_mean": unp_acc,
            "test_accuracy_std": unp_acc_sd,
        },
    }
    for method in ("M_physarum_prune", "B0_magnitude_prune", "B1_random_prune"):
        m_agg: dict[str, object] = {}
        f1_across_sp: list[float] = []
        acc_across_sp: list[float] = []
        for sp in PRUNE_SPARSITIES:
            sp_key = f"{int(round(sp * 100))}pct"
            f1_mu, f1_sd = _mean_std([r[method][sp_key]["test_macro_f1"] for r in prune_runs])
            acc_mu, acc_sd = _mean_std([r[method][sp_key]["test_accuracy"] for r in prune_runs])
            m_agg[sp_key] = {
                "test_macro_f1_mean": f1_mu,
                "test_macro_f1_std": f1_sd,
                "test_accuracy_mean": acc_mu,
                "test_accuracy_std": acc_sd,
            }
            f1_across_sp.append(f1_mu)
            acc_across_sp.append(acc_mu)
        m_agg["mean_sparsity_test_macro_f1"] = sum(f1_across_sp) / len(f1_across_sp)
        m_agg["mean_sparsity_test_accuracy"] = sum(acc_across_sp) / len(acc_across_sp)
        agg[method] = m_agg
    return agg


def run_benchmark_suite(
    dataset: dict,
    seeds: tuple[int, ...],
    epochs: int,
    physarum_steps: int,
) -> dict:
    """Run all matched routers, p-sweep, R5 controls, and Phase 1b pruning on one dataset."""
    router_specs = [
        ("B0_softmax_naive", "softmax_naive", 3.0, False),
        ("B1_softmax_aux", "softmax_aux", 3.0, False),
        ("B2_router_bias", "router_bias", 3.0, False),
        ("M_turbulent_p3", "turbulent", 3.0, False),
        ("M_turb_p3_prop", "turbulent_prop", 3.0, False),
        ("M_turbulent_p1.5", "turbulent", 1.5, False),
        ("M_turbulent_p2.0", "turbulent", 2.0, False),
        ("M_turbulent_p4.0", "turbulent", 4.0, False),
        ("R5_inverted_pressure", "r5_inverted", 3.0, False),
        ("R5_shuffled_labels", "turbulent", 3.0, True),
    ]

    per_router_runs: dict[str, list[dict]] = {name: [] for name, _, _, _ in router_specs}
    prune_runs_turb: list[dict] = []
    prune_runs_b0: list[dict] = []
    expected_params: int | None = None

    for seed in seeds:
        for arm_name, r_kind, p_val, shuf in router_specs:
            model, rec = train_moe(
                dataset=dataset,
                seed=seed,
                router_kind=r_kind,
                p_exp=p_val,
                epochs=epochs,
                shuffle_labels=shuf,
            )
            if expected_params is None:
                expected_params = rec["param_count"]
            else:
                require_ok(
                    rec["param_count"] == expected_params,
                    f"Parameter count mismatch on {arm_name}: {rec['param_count']} vs {expected_params}",
                )
            per_router_runs[arm_name].append(rec)

            if arm_name == "M_turbulent_p3":
                prune_runs_turb.append(
                    run_physarum_pruning_benchmark(model, dataset, seed, physarum_steps=physarum_steps)
                )
            elif arm_name == "B0_softmax_naive":
                prune_runs_b0.append(
                    run_physarum_pruning_benchmark(model, dataset, seed, physarum_steps=physarum_steps)
                )

    summary = {name: _aggregate_router_runs(runs) for name, runs in per_router_runs.items()}
    # Reuse exact M_turbulent_p3 entry for p=3.0 in p-sweep map
    p_sweep_summary = {
        "p1.5": summary["M_turbulent_p1.5"],
        "p2.0": summary["M_turbulent_p2.0"],
        "p3.0": summary["M_turbulent_p3"],
        "p4.0": summary["M_turbulent_p4.0"],
    }

    return {
        "dataset": {
            "name": dataset["name"],
            "source": dataset["source"],
            "corpus_sha256": dataset["corpus_sha256"],
            "d_in": dataset["d_in"],
            "n_classes": dataset["n_classes"],
            "split_sizes": dataset["split_sizes"],
            "group_disjoint_verified": dataset["group_disjoint_verified"],
        },
        "config": {
            "seeds": list(seeds),
            "epochs": epochs,
            "n_experts": N_EXPERTS,
            "top_k": TOP_K,
            "hidden_dim": HIDDEN_DIM,
            "batch_size": BATCH_SIZE,
            "base_lr": BASE_LR,
            "weight_decay": WEIGHT_DECAY,
            "b1_aux_alpha": B1_AUX_ALPHA,
            "b2_bias_step": B2_BIAS_STEP,
            "param_count_matched": expected_params,
        },
        "routers_summary": summary,
        "p_sweep_summary": p_sweep_summary,
        "routers_per_seed": per_router_runs,
        "phase1b_pruning_on_M_turbulent_p3": {
            "summary": _aggregate_pruning_runs(prune_runs_turb),
            "per_seed": prune_runs_turb,
        },
        "phase1b_pruning_on_B0_softmax_naive": {
            "summary": _aggregate_pruning_runs(prune_runs_b0),
            "per_seed": prune_runs_b0,
        },
    }


def derive_verdict(
    results: dict,
    results_sha256: str,
    prereg_sha256: str,
    interpose_sha256: str,
) -> dict:
    """Strictly derive every kill gate and overall verdict from ARM1_RESULTS.json (zero hardcoding)."""
    require_ok(results.get("schema") == SCHEMA_RESULTS, "Unexpected results schema")

    # KG-0: Exact-Q Oracle
    eq = results["exact_q_oracle"]
    kg0_checks = {
        "q1a_turbulent_p3_relaxation": bool(eq["q1a_turbulent_p3_relaxation"]["passed"]),
        "q1b_turbulent_p3_discrete_tokens": bool(eq["q1b_turbulent_p3_discrete_tokens"]["passed"]),
        "q1c_integral_wall_resistance": bool(eq["q1c_integral_wall_resistance"]["passed"]),
        "q2_physarum_conductance_erosion": bool(eq["q2_physarum_conductance_erosion"]["passed"]),
        "exact_q_all_passed": bool(eq["all_passed"]),
    }
    kg0_pass = all(kg0_checks.values())

    bms = results["benchmarks"]
    m6 = bms["m6_harness_oracle"]
    zp = bms["zipf_regime8"]

    # KG-1: Arm 1a Turbulent p=3 Routing
    kg1_detail: dict[str, dict] = {}
    for b_key, b_data in (("m6_harness_oracle", m6), ("zipf_regime8", zp)):
        rs = b_data["routers_summary"]
        b0 = rs["B0_softmax_naive"]
        b1 = rs["B1_softmax_aux"]
        b2 = rs["B2_router_bias"]
        mt = rs["M_turbulent_p3"]
        mp15 = rs["M_turbulent_p1.5"]
        mp40 = rs["M_turbulent_p4.0"]

        lower_test_cv_vs_b0 = mt["test_load_cv_mean"] < b0["test_load_cv_mean"]
        lower_train_cv_vs_b0 = mt["train_load_cv_mean"] < b0["train_load_cv_mean"]
        cv_le_b2_tol = mt["test_load_cv_mean"] <= b2["test_load_cv_mean"] + KG_THRESHOLDS["kg1_bias_cv_tol"]
        f1_ge_b0_tol = mt["test_macro_f1_mean"] >= b0["test_macro_f1_mean"] - KG_THRESHOLDS["kg1_f1_drop_tol"]
        p_regime_cv_drop = mt["test_load_cv_mean"] < mp15["test_load_cv_mean"]

        all_ok = (
            lower_test_cv_vs_b0
            and lower_train_cv_vs_b0
            and cv_le_b2_tol
            and f1_ge_b0_tol
            and p_regime_cv_drop
        )
        kg1_detail[b_key] = {
            "lower_test_cv_vs_b0": lower_test_cv_vs_b0,
            "lower_train_cv_vs_b0": lower_train_cv_vs_b0,
            "test_cv_le_b2_plus_tol": cv_le_b2_tol,
            "test_f1_ge_b0_minus_tol": f1_ge_b0_tol,
            "p3_lower_cv_than_p1_5": p_regime_cv_drop,
            "delta_test_cv_vs_b0": mt["test_load_cv_mean"] - b0["test_load_cv_mean"],
            "delta_test_cv_vs_b1": mt["test_load_cv_mean"] - b1["test_load_cv_mean"],
            "delta_test_cv_vs_b2": mt["test_load_cv_mean"] - b2["test_load_cv_mean"],
            "delta_test_f1_vs_b0": mt["test_macro_f1_mean"] - b0["test_macro_f1_mean"],
            "delta_test_f1_vs_b1": mt["test_macro_f1_mean"] - b1["test_macro_f1_mean"],
            "delta_test_f1_vs_b2": mt["test_macro_f1_mean"] - b2["test_macro_f1_mean"],
            "p4_test_load_cv": mp40["test_load_cv_mean"],
            "passed": all_ok,
        }

    kg1_m6_ok = kg1_detail["m6_harness_oracle"]["passed"]
    kg1_zp_ok = kg1_detail["zipf_regime8"]["passed"]
    if kg1_m6_ok and kg1_zp_ok:
        kg1_status = "PASS"
    elif (
        kg1_detail["m6_harness_oracle"]["lower_test_cv_vs_b0"]
        or kg1_detail["zipf_regime8"]["lower_test_cv_vs_b0"]
    ):
        kg1_status = "PARTIAL"
    else:
        kg1_status = "FALSIFIED"

    # KG-2: Arm 1b Physarum Continuous Pruning
    kg2_detail: dict[str, dict] = {}
    for b_key, b_data in (("m6_harness_oracle", m6), ("zipf_regime8", zp)):
        ps = b_data["phase1b_pruning_on_M_turbulent_p3"]["summary"]
        p_phys = ps["M_physarum_prune"]
        p_mag = ps["B0_magnitude_prune"]
        p_rnd = ps["B1_random_prune"]

        beats_rnd_75 = p_phys["75pct"]["test_macro_f1_mean"] > p_rnd["75pct"]["test_macro_f1_mean"]
        ge_mag_mean = p_phys["mean_sparsity_test_macro_f1"] >= p_mag["mean_sparsity_test_macro_f1"]
        ge_mag_75 = p_phys["75pct"]["test_macro_f1_mean"] >= p_mag["75pct"]["test_macro_f1_mean"]
        kg2_detail[b_key] = {
            "physarum_beats_random_75pct": beats_rnd_75,
            "physarum_ge_magnitude_mean": ge_mag_mean,
            "physarum_ge_magnitude_75pct": ge_mag_75,
            "delta_mean_f1_vs_magnitude": (
                p_phys["mean_sparsity_test_macro_f1"] - p_mag["mean_sparsity_test_macro_f1"]
            ),
            "delta_75pct_f1_vs_magnitude": (
                p_phys["75pct"]["test_macro_f1_mean"] - p_mag["75pct"]["test_macro_f1_mean"]
            ),
            "delta_75pct_f1_vs_random": (
                p_phys["75pct"]["test_macro_f1_mean"] - p_rnd["75pct"]["test_macro_f1_mean"]
            ),
            "passed": bool(beats_rnd_75 and ge_mag_mean),
        }

    kg2_m6_ok = kg2_detail["m6_harness_oracle"]["passed"]
    kg2_zp_ok = kg2_detail["zipf_regime8"]["passed"]
    if kg2_m6_ok and kg2_zp_ok:
        kg2_status = "PASS"
    elif (
        kg2_detail["m6_harness_oracle"]["physarum_beats_random_75pct"]
        and kg2_detail["zipf_regime8"]["physarum_beats_random_75pct"]
    ):
        kg2_status = "PARTIAL"
    else:
        kg2_status = "FALSIFIED"

    # KG-3: Mandatory R5 Falsification Controls
    m6_rs = m6["routers_summary"]
    zp_rs = zp["routers_summary"]
    m6_ps = m6["phase1b_pruning_on_M_turbulent_p3"]["summary"]
    zp_ps = zp["phase1b_pruning_on_M_turbulent_p3"]["summary"]

    r5_checks = {
        "m6_inverted_worsens_test_cv": (
            m6_rs["R5_inverted_pressure"]["test_load_cv_mean"]
            > m6_rs["M_turbulent_p3"]["test_load_cv_mean"]
        ),
        "m6_inverted_worsens_max_share": (
            m6_rs["R5_inverted_pressure"]["test_max_expert_share_mean"]
            > m6_rs["M_turbulent_p3"]["test_max_expert_share_mean"]
        ),
        "zipf_inverted_worsens_test_cv": (
            zp_rs["R5_inverted_pressure"]["test_load_cv_mean"]
            > zp_rs["M_turbulent_p3"]["test_load_cv_mean"]
        ),
        "zipf_inverted_worsens_max_share": (
            zp_rs["R5_inverted_pressure"]["test_max_expert_share_mean"]
            > zp_rs["M_turbulent_p3"]["test_max_expert_share_mean"]
        ),
        "m6_shuffled_labels_chance_f1": (
            m6_rs["R5_shuffled_labels"]["test_macro_f1_mean"]
            <= KG_THRESHOLDS["kg3_m6_shuffled_f1_max"]
        ),
        "zipf_shuffled_labels_chance_f1": (
            zp_rs["R5_shuffled_labels"]["test_macro_f1_mean"]
            <= KG_THRESHOLDS["kg3_zipf_shuffled_f1_max"]
        ),
        "m6_random_prune_trails_physarum_75pct": (
            m6_ps["B1_random_prune"]["75pct"]["test_macro_f1_mean"]
            < m6_ps["M_physarum_prune"]["75pct"]["test_macro_f1_mean"]
        ),
        "zipf_random_prune_trails_physarum_75pct": (
            zp_ps["B1_random_prune"]["75pct"]["test_macro_f1_mean"]
            < zp_ps["M_physarum_prune"]["75pct"]["test_macro_f1_mean"]
        ),
    }
    kg3_pass = all(r5_checks.values())

    # Honest overall Arm 1 verdict
    if kg0_pass and kg3_pass and kg1_status == "PASS" and kg2_status == "PASS":
        overall = "PASS"
    elif kg0_pass and kg3_pass and (kg1_status in ("PASS", "PARTIAL") or kg2_status in ("PASS", "PARTIAL")):
        overall = "PARTIAL"
    else:
        overall = "FALSIFIED"

    return {
        "schema": SCHEMA_VERDICT,
        "experiment": "EXP-Q125",
        "track": "Track S257",
        "arm": "Arm 1: Fluid p-Laplacian MoE Routing & Physarum Continuous Pruning",
        "novelty_tag": "N0",
        "novelty_note": (
            "N0 synthesis/empirical characterization pending blinded non-Claude external "
            "multi-architecture verification; prior art explicitly credited in PREREG_Q125.md."
        ),
        "overall_verdict": overall,
        "provenance": {
            "prereg_sha256": prereg_sha256,
            "interpose_sha256": interpose_sha256,
            "results_sha256": results_sha256,
        },
        "thresholds": dict(KG_THRESHOLDS),
        "kill_gates": {
            "KG_0_exact_q_oracle": {
                "status": "PASS" if kg0_pass else "FALSIFIED",
                "passed": kg0_pass,
                "checks": kg0_checks,
            },
            "KG_1_arm1a_turbulent_routing": {
                "status": kg1_status,
                "passed": kg1_status == "PASS",
                "benchmarks": kg1_detail,
            },
            "KG_2_arm1b_physarum_pruning": {
                "status": kg2_status,
                "passed": kg2_status == "PASS",
                "benchmarks": kg2_detail,
            },
            "KG_3_r5_falsification_controls": {
                "status": "PASS" if kg3_pass else "FALSIFIED",
                "passed": kg3_pass,
                "checks": r5_checks,
            },
            "KG_4_arm2_impedance_quant": {
                "status": "PENDING_ARM2",
                "passed": False,
            },
            "KG_5_arm3_physarum_es": {
                "status": "PENDING_ARM3",
                "passed": False,
            },
        },
    }


def render_report(results: dict, verdict: dict) -> str:
    """Render ARM1_REPORT.md with every numeric table value derived strictly from JSON."""
    lines: list[str] = []
    lines.append("# EXP-Q125 (Track S257) Arm 1 Report: Fluid $p$-Laplacian MoE Routing & *Physarum* Continuous Pruning")
    lines.append("")
    lines.append(f"- **Overall Arm 1 Verdict:** `{verdict['overall_verdict']}`")
    lines.append(f"- **Novelty Tag:** `{verdict['novelty_tag']}` ({verdict['novelty_note']})")
    lines.append(f"- **PREREG SHA-256:** `{verdict['provenance']['prereg_sha256']}`")
    lines.append(f"- **INTERPOSE SHA-256:** `{verdict['provenance']['interpose_sha256']}`")
    lines.append(f"- **ARM1_RESULTS SHA-256:** `{verdict['provenance']['results_sha256']}`")
    lines.append("")

    # Kill-gate table
    lines.append("## 1. Kill-Gate Summary (Strictly Derived from `ARM1_RESULTS.json`)")
    lines.append("")
    lines.append("| Kill Gate | Status | Passed |")
    lines.append("|---|---|---|")
    for kg_name in sorted(verdict["kill_gates"].keys()):
        kg_obj = verdict["kill_gates"][kg_name]
        lines.append(f"| `{kg_name}` | `{kg_obj['status']}` | `{kg_obj['passed']}` |")
    lines.append("")

    # Exact-Q oracle summary
    eq = results["exact_q_oracle"]
    q1b = eq["q1b_turbulent_p3_discrete_tokens"]
    q2_par = eq["q2_physarum_conductance_erosion"]["coupled_parallel_competition"]
    lines.append("## 2. Exact-$\\mathbb{Q}$ (`fractions.Fraction`) Oracle Verification")
    lines.append("")
    lines.append(f"- **All Exact-$\\mathbb{{Q}}$ Theorems Passed:** `{eq['all_passed']}`")
    lines.append(
        f"- **Theorem Q1a (Turbulent $p=3$ Relaxation + R5 Inversion):** "
        f"`{eq['q1a_turbulent_p3_relaxation']['passed']}` "
        f"({len(eq['q1a_turbulent_p3_relaxation']['cases'])} exact rational cases)"
    )
    lines.append(
        f"- **Theorem Q1b (Discrete 32-Token Top-2 Stream):** `{q1b['passed']}` — "
        f"max share `{q1b['naive_max_share']}` (naive, {q1b['active_experts']['naive']}/8 active) "
        f"-> `{q1b['turbulent_p3_max_share']}` (turbulent $p=3$, {q1b['active_experts']['turbulent_p3']}/8 active); "
        f"R5 inverted `{q1b['r5_inverted_max_share']}` ({q1b['active_experts']['r5_inverted']}/8 active)"
    )
    lines.append(
        f"- **Theorem Q1c (Integral Turbulent Wall Resistance Fixed Point & Contraction):** "
        f"`{eq['q1c_integral_wall_resistance']['passed']}` "
        f"(`fixed_point_exact={eq['q1c_integral_wall_resistance']['fixed_point_exact_at_uniform']}`, "
        f"`strict_overload_reduced={eq['q1c_integral_wall_resistance']['strict_overload_reduced']}`)"
    )
    lines.append(
        f"- **Theorem Q2 (*Physarum* Decay & Parallel Competition):** "
        f"`{eq['q2_physarum_conductance_erosion']['passed']}` — "
        f"exact closed-form geometric zero-flux collapse ($\\mu \\in \\{{1, 2\\}}$) and "
        f"coupled parallel selection (`shortest_share_monotone={q2_par['shortest_share_strictly_increasing']}`)"
    )
    lines.append("")

    # Benchmarks
    for b_key, title in (
        ("m6_harness_oracle", "3. Benchmark A — Real Track S254 Dataset (`m6_harness_oracle`, 5-class `task_lane`)"),
        ("zipf_regime8", "4. Benchmark B — Controlled Zipfian-Skewed Multi-Regime (`zipf_regime8`, 4-class)"),
    ):
        bm = results["benchmarks"][b_key]
        cfg = bm["config"]
        ds = bm["dataset"]
        rs = bm["routers_summary"]
        lines.append(f"## {title}")
        lines.append("")
        lines.append(
            f"- **Splits:** train={ds['split_sizes']['train']}, val={ds['split_sizes']['val']}, "
            f"test={ds['split_sizes']['test']} | `d_in={ds['d_in']}`, `C={ds['n_classes']}`, "
            f"matched params=`{cfg['param_count_matched']}`, seeds=`{cfg['seeds']}`, epochs=`{cfg['epochs']}`"
        )
        lines.append("")
        lines.append("### Router Comparison (3-Seed Mean ± Std)")
        lines.append("")
        lines.append(
            "| Router | Test Macro-F1 | Test Acc | Test Load CV | Train Load CV | Max Share | Active Exp (/8) | Norm Entropy |"
        )
        lines.append("|---|---|---|---|---|---|---|---|")
        order = (
            "B0_softmax_naive",
            "B1_softmax_aux",
            "B2_router_bias",
            "M_turbulent_p3",
            "M_turb_p3_prop",
            "M_turbulent_p1.5",
            "M_turbulent_p2.0",
            "M_turbulent_p4.0",
            "R5_inverted_pressure",
            "R5_shuffled_labels",
        )
        for name in order:
            r = rs[name]
            lines.append(
                f"| `{name}` | {r['test_macro_f1_mean']:.4f} ± {r['test_macro_f1_std']:.4f} | "
                f"{r['test_accuracy_mean']:.4f} ± {r['test_accuracy_std']:.4f} | "
                f"{r['test_load_cv_mean']:.4f} ± {r['test_load_cv_std']:.4f} | "
                f"{r['train_load_cv_mean']:.4f} ± {r['train_load_cv_std']:.4f} | "
                f"{r['test_max_expert_share_mean']:.4f} | "
                f"{r['test_active_experts_mean']:.2f} | "
                f"{r['test_routing_entropy_norm_mean']:.4f} |"
            )
        lines.append("")

        ps = bm["phase1b_pruning_on_M_turbulent_p3"]["summary"]
        lines.append("### Phase 1b — *Physarum* Continuous Pruning vs Magnitude & Random (on Trained `M_turbulent_p3`)")
        lines.append("")
        lines.append(
            f"- **Unpruned (0% sparsity):** Test Macro-F1 = `{ps['unpruned']['test_macro_f1_mean']:.4f}`, "
            f"Test Acc = `{ps['unpruned']['test_accuracy_mean']:.4f}`"
        )
        lines.append("")
        lines.append("| Pruning Method | 25% Sparsity F1 | 50% Sparsity F1 | 75% Sparsity F1 | Mean F1 (25–75%) | 75% Sparsity Acc |")
        lines.append("|---|---|---|---|---|---|")
        for m_name in ("M_physarum_prune", "B0_magnitude_prune", "B1_random_prune"):
            pm = ps[m_name]
            lines.append(
                f"| `{m_name}` | "
                f"{pm['25pct']['test_macro_f1_mean']:.4f} ± {pm['25pct']['test_macro_f1_std']:.4f} | "
                f"{pm['50pct']['test_macro_f1_mean']:.4f} ± {pm['50pct']['test_macro_f1_std']:.4f} | "
                f"{pm['75pct']['test_macro_f1_mean']:.4f} ± {pm['75pct']['test_macro_f1_std']:.4f} | "
                f"{pm['mean_sparsity_test_macro_f1']:.4f} | "
                f"{pm['75pct']['test_accuracy_mean']:.4f} |"
            )
        lines.append("")

    # R5 Controls table
    lines.append("## 5. Mandatory R5 Falsification Controls (`KG_3`)")
    lines.append("")
    lines.append("| R5 Check | Triggered / Passed |")
    lines.append("|---|---|")
    r5_map = verdict["kill_gates"]["KG_3_r5_falsification_controls"]["checks"]
    for k in sorted(r5_map.keys()):
        lines.append(f"| `{k}` | `{r5_map[k]}` |")
    lines.append("")
    return "\n".join(lines)


def run_arm1(
    out_dir: str,
    quick: bool = False,
    m6_corpus_path: str | None = None,
) -> tuple[dict, dict]:
    """Execute full (or quick smoke) Arm 1 benchmark and write JSON + Verdict + Report."""
    t0 = time.perf_counter()
    os.makedirs(out_dir, exist_ok=True)
    track_dir = os.path.dirname(os.path.abspath(out_dir))
    prereg_path = os.path.join(track_dir, "PREREG_Q125.md")
    interpose_path = os.path.join(track_dir, "INTERPOSE_Q125.json")
    require_ok(os.path.isfile(prereg_path), f"Missing PREREG_Q125.md at {sanitize_home_path(prereg_path)}")
    require_ok(os.path.isfile(interpose_path), f"Missing INTERPOSE_Q125.json at {sanitize_home_path(interpose_path)}")
    prereg_sha = sha256_file(prereg_path)
    interpose_sha = sha256_file(interpose_path)

    eq_report = exact_q_oracle.run_exact_q_oracle()
    m6_ds = load_m6_dataset(m6_corpus_path)
    zipf_ds = build_zipf_regime8_dataset()

    seeds = SEEDS_QUICK if quick else SEEDS_FULL
    ep_m6 = EPOCHS_QUICK if quick else EPOCHS_M6
    ep_zipf = EPOCHS_QUICK if quick else EPOCHS_ZIPF
    p_steps = 8 if quick else PHYSARUM_STEPS

    m6_res = run_benchmark_suite(m6_ds, seeds=seeds, epochs=ep_m6, physarum_steps=p_steps)
    zipf_res = run_benchmark_suite(zipf_ds, seeds=seeds, epochs=ep_zipf, physarum_steps=p_steps)
    elapsed_s = time.perf_counter() - t0

    results = {
        "schema": SCHEMA_RESULTS,
        "experiment": "EXP-Q125",
        "track": "Track S257",
        "mode": "quick" if quick else "full",
        "elapsed_seconds": round(elapsed_s, 3),
        "prereg_sha256": prereg_sha,
        "interpose_sha256": interpose_sha,
        "exact_q_oracle": eq_report,
        "benchmarks": {
            "m6_harness_oracle": m6_res,
            "zipf_regime8": zipf_res,
        },
    }

    res_path = os.path.join(out_dir, "ARM1_RESULTS.json")
    res_sha = write_json(res_path, results)

    verdict = derive_verdict(
        results=results,
        results_sha256=res_sha,
        prereg_sha256=prereg_sha,
        interpose_sha256=interpose_sha,
    )
    verdict_path = os.path.join(out_dir, "ARM1_VERDICT.json")
    write_json(verdict_path, verdict)

    report_md = render_report(results, verdict)
    report_path = os.path.join(out_dir, "ARM1_REPORT.md")
    write_text(report_path, report_md)

    return results, verdict


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description="EXP-Q125 Arm 1 p-Laplacian MoE & Physarum Pruning")
    parser.add_argument("--out-dir", default=SCRIPT_DIR, help="Output directory for JSON/MD artifacts")
    parser.add_argument("--quick", action="store_true", help="Fast 1-seed smoke run")
    parser.add_argument("--m6-corpus", default=None, help="Optional override path to oracle_corpus.jsonl")
    args = parser.parse_args(argv)

    results, verdict = run_arm1(out_dir=args.out_dir, quick=args.quick, m6_corpus_path=args.m6_corpus)
    print(
        f"EXP-Q125 Arm 1 ({results['mode']}) done in {results['elapsed_seconds']:.2f}s | "
        f"verdict={verdict['overall_verdict']} | "
        f"KG0={verdict['kill_gates']['KG_0_exact_q_oracle']['status']} "
        f"KG1={verdict['kill_gates']['KG_1_arm1a_turbulent_routing']['status']} "
        f"KG2={verdict['kill_gates']['KG_2_arm1b_physarum_pruning']['status']} "
        f"KG3={verdict['kill_gates']['KG_3_r5_falsification_controls']['status']}"
    )
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
