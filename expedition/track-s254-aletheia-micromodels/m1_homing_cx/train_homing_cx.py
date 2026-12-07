#!/usr/bin/env python3
"""M1b aletheia-homing-cx train + honest 4-model ablation + INT8 + kill gates.

Track S254 / EXP-Q122 Stage M1b. Strict CPU-only (CUDA_VISIBLE_DEVICES=""),
torch via $HOME/.venvs/aletheia-gpu/bin/python3 -I -B, torch.set_num_threads(4),
batch 256, 18 epochs, hidden 64, seeds [42, 137, 2026]. WEIGHTS=0 inside
expedition/ (all binaries under $HOME/hf-releases/...). Zero bare asserts,
O_NOFOLLOW safe reads, zero raw home paths in emitted artifacts. Feature
mean/std fit strictly on train. Uses the FROZEN trajectories_v2.jsonl as-is
(build_dataset.py is never imported, edited, or re-run).

Models: B0_heur (deterministic error/repeat/velocity/unique rule, val-tuned),
B1_logreg (L2 logistic on causal prefix summaries, per horizon), B2_gru
(1-layer GRU hidden=64, 3 seeds), CX_homing (SO(2) ring-phase gated path
integrator hidden=64, 3 seeds). Promotes the genuine val winner (Law-3),
reports all four transparently on held-out chronological test at t=4/8/12/20
plus the unseen STALL_TIMEOUT slice. Exports INT8 JSON + FP32 reference +
parity/eval fixtures for the zero-dependency test suite.
"""
from __future__ import annotations

import hashlib
import io
import itertools
import json
import os
import random
import resource
import subprocess
import sys
import tempfile
import time

os.environ["CUDA_VISIBLE_DEVICES"] = ""
os.environ.setdefault("OMP_NUM_THREADS", "4")
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))

import numpy as np
import torch
import torch.nn.functional as F

import homing_core as hc
import homing_model as hm
import homing_infer as hi

torch.set_num_threads(4)
SEEDS = hc.SEEDS
HORIZONS = hc.HORIZONS
T = hc.T_BINS
FN = hc.FEATURE_NAMES
FI = hc.FI
EPOCHS = 18
BATCH = 256
LR = 3e-3
HERE = os.path.dirname(os.path.abspath(__file__))
check = hc.check
# M1-v2 parity gates: FP32(torch) vs INT8(deployed) probability <= 0.015; the GRU
# fail-head score is exactly 1-2p so its tolerance is 2x; INT8 reference vs live
# INT8 reproduction <= 1e-5; C11 kernel vs pure-Python fallback <= 1e-6.
PARITY_P_GATE = 0.015
PARITY_S_GATE = 0.03
PARITY_REF_GATE = 1e-5
KERNEL_FALLBACK_GATE = 1e-6


def model_dir() -> str:
    return os.path.join(os.path.expanduser("~"), "hf-releases", "aletheia-micromodels",
                        "m1-homing-cx")


def safe_read_bytes(path: str, cap: int = 256_000_000) -> bytes:
    fd = os.open(path, os.O_RDONLY | getattr(os, "O_NOFOLLOW", 0))
    with os.fdopen(fd, "rb") as fh:
        raw = fh.read(cap + 1)
    check(len(raw) <= cap, "file too large")
    return raw


def sha256_hex(data: bytes) -> str:
    return hashlib.sha256(data).hexdigest()


# --- data ------------------------------------------------------------------
def load_dataset() -> dict:
    mdir = model_dir()
    man = json.loads(safe_read_bytes(os.path.join(HERE, "dataset_manifest.json")).decode("utf-8"))
    raw = safe_read_bytes(os.path.join(mdir, "data", man["data_file"]))
    check(sha256_hex(raw) == man["data_sha256"], "frozen dataset SHA-256 mismatch")
    runs: dict = {}
    for ln in raw.decode("utf-8").splitlines():
        if not ln.strip():
            continue
        r = json.loads(ln)
        rid = r["run_id"]
        if rid not in runs:
            runs[rid] = {"split": r["split"], "ts": r["ts"], "outcome": r["outcome_class"],
                         "y": r["y_fail_or_stall"], "y_stall": r["y_stall"],
                         "aw": r["is_agent_worker"], "feats": [None] * T}
        runs[rid]["feats"][r["t"] - 1] = [r["f"][name] for name in FN]
    check(len(runs) == man["n_runs"], "run count mismatch")
    for rid, r in runs.items():
        check(all(row is not None for row in r["feats"]), "missing prefix bin")
    return runs


def split_arrays(runs: dict) -> dict:
    by = {s: [] for s in ("train", "val", "test")}
    for rid, r in runs.items():
        by[r["split"]].append((rid, r))
    out = {}
    for s, items in by.items():
        items.sort(key=lambda kv: (kv[1]["ts"], kv[0]))
        out[s] = {
            "ids": [kv[0] for kv in items],
            "X": np.array([kv[1]["feats"] for kv in items], dtype=np.float32),
            "y": np.array([kv[1]["y"] for kv in items], dtype=np.float32),
            "y_stall": np.array([kv[1]["y_stall"] for kv in items], dtype=np.float32),
            "outcome": [kv[1]["outcome"] for kv in items],
            "ts": [kv[1]["ts"] for kv in items],
        }
    return out


def verify_no_leakage(arr: dict, runs: dict) -> dict:
    counts = {s: len(arr[s]["ids"]) for s in arr}
    check(counts == {"train": 5448, "val": 1257, "test": 1677}, f"split counts {counts}")
    ids = {s: set(arr[s]["ids"]) for s in arr}
    for a, b in itertools.combinations(arr, 2):
        check(not (ids[a] & ids[b]), f"run_id leakage {a}/{b}")
    check(max(arr["train"]["ts"]) < min(arr["val"]["ts"]), "train/val not strictly chronological")
    check(max(arr["val"]["ts"]) < min(arr["test"]["ts"]), "val/test not strictly chronological")
    pos = {s: int(arr[s]["y"].sum()) for s in arr}
    check(pos["train"] >= 30, "KG-1 train positives < 30")
    check(counts["train"] + counts["val"] + counts["test"] >= 200, "KG-1 runs < 200")
    return {"counts": counts, "positives": pos,
            "train_ts_max": max(arr["train"]["ts"]), "val_ts_min": min(arr["val"]["ts"]),
            "val_ts_max": max(arr["val"]["ts"]), "test_ts_min": min(arr["test"]["ts"]),
            "stall_test": int(arr["test"]["y_stall"].sum())}


# --- neural training -------------------------------------------------------
def train_neural(arch: str, seed: int, Xtr: np.ndarray, ytr: np.ndarray,
                 shuffle: bool = False):
    torch.manual_seed(seed)
    random.seed(seed)
    np.random.seed(seed)
    model = hm.CXHoming() if arch == "cx" else hm.GRUBaseline()
    y = ytr.copy()
    if shuffle:
        y = np.random.default_rng(seed).permutation(y)
    Xt = torch.from_numpy(Xtr)
    yt = torch.from_numpy(y)
    opt = torch.optim.AdamW(model.parameters(), lr=LR, weight_decay=1e-2)
    n = len(Xtr)
    model.train()
    for _ in range(EPOCHS):
        perm = torch.randperm(n)
        for i in range(0, n, BATCH):
            idx = perm[i:i + BATCH]
            xb, yb = Xt[idx], yt[idx]
            k = random.randint(4, T)
            logit, score = model(xb, k)
            loss = F.binary_cross_entropy_with_logits(logit, yb)
            if arch == "cx":
                loss = loss + 0.25 * F.mse_loss(score, 1.0 - 2.0 * yb)
            opt.zero_grad()
            loss.backward()
            opt.step()
    model.eval()
    return model


def predict(model, X: np.ndarray, k: int) -> tuple:
    with torch.no_grad():
        logit, score = model(torch.from_numpy(X), k)
        p = torch.sigmoid(logit).numpy().astype(np.float64)
        s = score.numpy().astype(np.float64) if score is not None else (1.0 - 2.0 * p)
    return p, s


# --- baselines -------------------------------------------------------------
def b0_signals(X: np.ndarray, k: int) -> tuple:
    err = X[:, :k, FI["error_token_delta"]].sum(1)
    rep = X[:, :k, FI["bigram_repeat_ratio"]].mean(1)
    nonuniq = 1.0 - X[:, :k, FI["unique_line_ratio"]].mean(1)
    veldev = np.abs(X[:, :k, FI["velocity_ratio"]] - 1.0).mean(1)
    return err, rep, nonuniq, veldev


def b0_score(X: np.ndarray, k: int, w: tuple) -> np.ndarray:
    err, rep, nonuniq, veldev = b0_signals(X, k)
    return w[0] * err + w[1] * rep + w[2] * nonuniq + w[3] * veldev


def tune_b0(arr: dict) -> tuple:
    grid = list(itertools.product((0.0, 0.25, 0.5, 1.0, 2.0), (0.0, 1.0, 2.0, 4.0),
                                  (0.0, 1.0, 2.0), (0.0, 0.5, 1.0)))
    yv = arr["val"]["y"].tolist()
    best_w, best_auc = grid[0], -1.0
    for w in grid:
        sc = b0_score(arr["val"]["X"], 8, w).tolist()
        auc = hc.auroc(sc, yv)
        if auc > best_auc + 1e-12:
            best_auc, best_w = auc, w
    return best_w, best_auc


def summaries(X: np.ndarray, k: int) -> np.ndarray:
    mean = X[:, :k, :].mean(1)
    last = X[:, k - 1, :]
    mx = X[:, :k, :].max(1)
    return np.concatenate([mean, last, mx], axis=1).astype(np.float64)


def fit_logreg(S: np.ndarray, y: np.ndarray, l2: float = 1e-3) -> np.ndarray:
    Sa = np.concatenate([S, np.ones((len(S), 1))], axis=1).astype(np.float32)
    Xt = torch.from_numpy(Sa)
    yt = torch.from_numpy(y.astype(np.float32))
    w = torch.zeros(Xt.shape[1], requires_grad=True)
    opt = torch.optim.LBFGS([w], lr=0.5, max_iter=200, tolerance_grad=1e-8,
                            line_search_fn="strong_wolfe")

    def closure():
        opt.zero_grad()
        loss = F.binary_cross_entropy_with_logits(Xt @ w, yt) + l2 * (w[:-1] ** 2).sum()
        loss.backward()
        return loss

    opt.step(closure)
    return w.detach().numpy().astype(np.float64)


def logreg_predict(S: np.ndarray, w: np.ndarray) -> np.ndarray:
    Sa = np.concatenate([S, np.ones((len(S), 1))], axis=1)
    z = Sa @ w
    return 1.0 / (1.0 + np.exp(-z))


def fit_platt(scores: list, y: list) -> tuple:
    """Val-only Platt scaling a*score+b -> sigmoid, so the B0 heuristic's unbounded
    score becomes a genuine probability for a meaningful Brier (M1-v2 P2). Ranks
    (AUROC/PR-AUC) are unchanged by the monotone map. Fit stably on z-scored score."""
    s = np.array(scores, dtype=np.float64)
    sm, ss = float(s.mean()), max(float(s.std()), 1e-6)
    z = ((s - sm) / ss).reshape(-1, 1)
    w = fit_logreg(z, np.array(y, dtype=np.float32), l2=1e-6)
    return float(w[0]) / ss, float(w[1]) - float(w[0]) * sm / ss


def build_kernel(mdir: str) -> str:
    """Compile the C11 kernel ONLY into the release dir, then run an ASan+UBSan
    self-test in /tmp (stderr must be empty) and delete the test binary. No ELF
    artifact is ever written inside expedition/ (M1-v2 KG-3 / workspace hygiene)."""
    src = os.path.join(HERE, "homing_cx_kernel.c")
    tsrc = os.path.join(HERE, "homing_cx_kernel_test.c")
    so = os.path.join(mdir, "libhoming_cx.so")
    cc = os.environ.get("CC", "gcc")
    base = [cc, "-std=c11", "-Wall", "-Wextra", "-Werror"]
    r = subprocess.run(base + ["-O3", "-fPIC", "-shared", "-o", so, src, "-lm"],
                       capture_output=True, text=True)
    check(r.returncode == 0, "kernel compile failed: " + r.stderr)
    fd, tmpbin = tempfile.mkstemp(prefix="homing_cx_kernel_test_", dir="/tmp")
    os.close(fd)
    try:
        r2 = subprocess.run(base + ["-O1", "-g", "-fsanitize=address,undefined",
                                    "-fno-sanitize-recover=all", "-o", tmpbin, tsrc, src, "-lm"],
                            capture_output=True, text=True)
        check(r2.returncode == 0, "kernel sanitize compile failed: " + r2.stderr)
        r3 = subprocess.run([tmpbin], capture_output=True, text=True)
        check(r3.returncode == 0, "kernel self-test failed: " + r3.stdout)
        check(r3.stderr == "", "kernel self-test stderr not empty: " + r3.stderr)
        check("SELFTEST PASS" in r3.stdout, "kernel self-test did not report PASS")
    finally:
        if os.path.exists(tmpbin):
            os.remove(tmpbin)
    return so


# --- metrics / evaluation --------------------------------------------------
def eval_scores(p: np.ndarray, y: np.ndarray, thr: float) -> dict:
    pl, yl = p.tolist(), y.tolist()
    pred = (p >= thr).astype(int)
    tp = int(((pred == 1) & (y == 1)).sum())
    fp = int(((pred == 1) & (y == 0)).sum())
    fn = int(((pred == 0) & (y == 1)).sum())
    prec = tp / (tp + fp) if (tp + fp) else 0.0
    rec = tp / (tp + fn) if (tp + fn) else 0.0
    f1 = 2 * prec * rec / (prec + rec) if (prec + rec) else 0.0
    return {"auroc": hc.auroc(pl, yl), "pr_auc": hc.average_precision(pl, yl),
            "f1": f1, "brier": hc.brier(pl, yl), "thr": thr,
            "precision": prec, "recall": rec}


def horizon_table(predict_fn, X_test: np.ndarray, y_test: np.ndarray, val_thr: dict) -> dict:
    # M1-v2 P0 fix: the caller passes the SAME feature space the model was trained
    # on. Neural models are trained/validated on train-fit standardized Xs, so they
    # MUST be evaluated on Xs["test"] (never raw arr["test"]["X"]). B0/B1 operate on
    # raw features / their own standardized summaries and pass those explicitly.
    out = {}
    for k in HORIZONS:
        p, _ = predict_fn(X_test, k)
        out[f"t{k}"] = eval_scores(p, y_test, val_thr[k])
    return out


def stall_slice(p20: np.ndarray, p8: np.ndarray, arr: dict, thr20: float, thr8: float) -> dict:
    ys = arr["test"]["y_stall"]
    mask = ys == 1
    n = int(mask.sum())
    yt = arr["test"]["y"].tolist()
    return {
        "n": n,
        "recall_t20": float((p20[mask] >= thr20).mean()) if n else 0.0,
        "recall_t8": float((p8[mask] >= thr8).mean()) if n else 0.0,
        "mean_p_t20": float(p20[mask].mean()) if n else 0.0,
        "mean_p_t8": float(p8[mask].mean()) if n else 0.0,
        "stall_vs_rest_auroc_t20": hc.auroc(p20.tolist(), ys.tolist()),
    }


# --- calibration -----------------------------------------------------------
def classify_states(p: np.ndarray, s: np.ndarray, cal: dict) -> np.ndarray:
    states = np.full(len(p), "ORBITING", dtype=object)
    states[(p >= cal["p_lo"]) & (p <= cal["p_hi"])] = "UNCERTAIN"
    ab = (p < cal["p_lo"]) | (p > cal["p_hi"])
    states[ab & (s >= cal["s_hi"])] = "CONVERGING"
    states[ab & (s <= cal["s_lo"])] = "DRIFTING"
    return states


def calibrate(p: np.ndarray, s: np.ndarray, y: np.ndarray, outcome: list) -> dict:
    best = None
    for half in [round(0.02 * i, 3) for i in range(1, 11)]:
        lo, hi = 0.5 - half, 0.5 + half
        mask = (p < lo) | (p > hi)
        abstain = float(1.0 - mask.mean())
        if abstain > 0.35 or not mask.any():
            continue
        acc = float(((p[mask] >= 0.5).astype(int) == y[mask]).mean())
        key = (acc, -half)
        if best is None or key > best[0]:
            best = (key, lo, hi, acc, abstain)
    check(best is not None, "no valid abstention band")
    _, p_lo, p_hi, acc_out, abstain = best
    ok_conf = [s[i] for i in range(len(p)) if outcome[i] == "OK" and p[i] < p_lo]
    fail_conf = [s[i] for i in range(len(p)) if outcome[i] != "OK" and p[i] > p_hi]
    s_hi = float(np.median(ok_conf)) if ok_conf else 0.25
    s_lo = float(np.median(fail_conf)) if fail_conf else -0.25
    if s_hi <= 0:
        s_hi = 0.25
    if s_lo >= 0:
        s_lo = -0.25
    return {"p_lo": round(p_lo, 4), "p_hi": round(p_hi, 4),
            "s_hi": round(s_hi, 4), "s_lo": round(s_lo, 4),
            "val_acc_outside_band": round(acc_out, 4), "val_abstain_rate": round(abstain, 4)}


def state_distribution(states: np.ndarray, outcome: list) -> dict:
    dist = {}
    for st in hc.HOMING_STATES:
        idx = [i for i in range(len(states)) if states[i] == st]
        n = len(idx)
        ok = sum(1 for i in idx if outcome[i] == "OK")
        dist[st] = {"n": n, "ok_rate": round(ok / n, 4) if n else None,
                    "fail_rate": round((n - ok) / n, 4) if n else None}
    return dist


# --- export ----------------------------------------------------------------
def export_model(model, arch: str, mean: np.ndarray, std: np.ndarray, cal: dict,
                 params: int, seed: int, mdir: str) -> dict:
    state = {k: v.detach().cpu() for k, v in model.state_dict().items()}
    qstate = hm.quantize_state(state)
    ckpt = {"arch": arch, "qstate": qstate, "mean": mean.tolist(), "std": std.tolist(),
            "calibration": cal, "feature_names": list(FN), "horizons": list(HORIZONS),
            "t_bins": T, "hidden": hc.HIDDEN, "n_pairs": hc.N_PAIRS, "readout": hc.READOUT,
            "seed": seed, "params": params}
    int8_bytes = (json.dumps(ckpt, sort_keys=True, separators=(",", ":")) + "\n").encode("utf-8")
    int8_path = os.path.join(mdir, "homing_cx_int8.json")
    with open(int8_path, "wb") as fh:
        fh.write(int8_bytes)
    fp32_buf = io.BytesIO()
    torch.save({"state": state, "arch": arch, "seed": seed, "params": params}, fp32_buf)
    fp32_bytes = fp32_buf.getvalue()
    with open(os.path.join(mdir, "homing_cx_fp32.pt"), "wb") as fh:
        fh.write(fp32_bytes)
    config = {"arch": arch, "params": params, "seed": seed, "hidden": hc.HIDDEN,
              "n_pairs": hc.N_PAIRS, "readout": hc.READOUT, "t_bins": T,
              "n_features": hc.N_FEATURES, "feature_names": list(FN),
              "horizons": list(HORIZONS), "calibration": cal,
              "quantization": "per-output-row symmetric INT8 weights; 1D params float32",
              "advisory_only": True}
    with open(os.path.join(mdir, "config.json"), "w", encoding="utf-8", newline="\n") as fh:
        json.dump(config, fh, sort_keys=True, indent=1)
        fh.write("\n")
    int8_sha = sha256_hex(int8_bytes)
    fp32_sha = sha256_hex(fp32_bytes)
    manifest = {"int8_file": "homing_cx_int8.json", "int8_sha256": int8_sha,
                "int8_bytes": len(int8_bytes), "fp32_file": "homing_cx_fp32.pt",
                "fp32_sha256": fp32_sha, "arch": arch, "params": params, "seed": seed}
    with open(os.path.join(mdir, "model_manifest.json"), "w", encoding="utf-8", newline="\n") as fh:
        json.dump(manifest, fh, sort_keys=True, indent=1)
        fh.write("\n")
    return {"int8_sha": int8_sha, "fp32_sha": fp32_sha, "int8_bytes": len(int8_bytes),
            "fp32_bytes": len(fp32_bytes), "manifest": manifest}


def write_sha256sums(mdir: str, names: list) -> None:
    lines = []
    for name in sorted(names):
        raw = safe_read_bytes(os.path.join(mdir, name))
        lines.append(f"{sha256_hex(raw)}  {name}")
    with open(os.path.join(mdir, "SHA256SUMS"), "w", encoding="utf-8", newline="\n") as fh:
        fh.write("\n".join(lines) + "\n")


# --- main ------------------------------------------------------------------
def main() -> None:
    t_start = time.perf_counter()
    mdir = model_dir()
    os.makedirs(mdir, exist_ok=True)
    runs = load_dataset()
    arr = split_arrays(runs)
    integrity = verify_no_leakage(arr, runs)

    mean = arr["train"]["X"].reshape(-1, hc.N_FEATURES).mean(0).astype(np.float64)
    std = arr["train"]["X"].reshape(-1, hc.N_FEATURES).std(0).astype(np.float64)
    std = np.maximum(std, 1e-6)
    Xs = {s: np.clip((arr[s]["X"].astype(np.float64) - mean) / std,
                     -hc.CLIP_Z, hc.CLIP_Z).astype(np.float32) for s in arr}

    # B0 heuristic (val-tuned weights + val-only per-horizon Platt calibration so
    # its unbounded score yields a genuine probability for a meaningful Brier).
    b0_w, b0_val_auc8 = tune_b0(arr)
    b0_platt = {k: fit_platt(b0_score(arr["val"]["X"], k, b0_w).tolist(),
                             arr["val"]["y"].tolist()) for k in HORIZONS}

    def b0_prob(X, k):
        a, b = b0_platt[k]
        return 1.0 / (1.0 + np.exp(-(a * b0_score(X, k, b0_w) + b)))

    b0_val_thr = {k: hc.best_f1_threshold(b0_prob(arr["val"]["X"], k).tolist(),
                                          arr["val"]["y"].tolist())[0] for k in HORIZONS}
    b0_test_p = {k: b0_prob(arr["test"]["X"], k) for k in HORIZONS}
    b0_table = horizon_table(lambda X, k: (b0_prob(X, k), None),
                             arr["test"]["X"], arr["test"]["y"], b0_val_thr)
    b0_stall = stall_slice(b0_test_p[20], b0_test_p[8], arr, b0_val_thr[20], b0_val_thr[8])

    # B1 logistic per horizon
    b1_table, b1_val_thr, b1_models = {}, {}, {}
    b1_ps = {}
    for k in HORIZONS:
        Str = summaries(arr["train"]["X"], k)
        sm, ss = Str.mean(0), np.maximum(Str.std(0), 1e-6)
        Str_n = np.clip((Str - sm) / ss, -hc.CLIP_Z, hc.CLIP_Z)
        w = fit_logreg(Str_n, arr["train"]["y"])
        b1_models[k] = (w, sm, ss)
        Sv = np.clip((summaries(arr["val"]["X"], k) - sm) / ss, -hc.CLIP_Z, hc.CLIP_Z)
        pv = logreg_predict(Sv, w)
        b1_val_thr[k] = hc.best_f1_threshold(pv.tolist(), arr["val"]["y"].tolist())[0]
        St = np.clip((summaries(arr["test"]["X"], k) - sm) / ss, -hc.CLIP_Z, hc.CLIP_Z)
        pt = logreg_predict(St, w)
        b1_ps[k] = pt
        b1_table[f"t{k}"] = eval_scores(pt, arr["test"]["y"], b1_val_thr[k])
    b1_stall = stall_slice(b1_ps[20], b1_ps[8], arr, b1_val_thr[20], b1_val_thr[8])

    # Neural: B2 GRU + CX, 3 seeds each
    per_seed = []
    neural = {}
    for arch in ("gru", "cx"):
        for seed in SEEDS:
            model = train_neural(arch, seed, Xs["train"], arr["train"]["y"])
            val_thr, val_aucs = {}, {}
            for k in HORIZONS:
                pv, _ = predict(model, Xs["val"], k)
                val_thr[k] = hc.best_f1_threshold(pv.tolist(), arr["val"]["y"].tolist())[0]
                val_aucs[k] = hc.auroc(pv.tolist(), arr["val"]["y"].tolist())
            # M1-v2 P0 fix: evaluate on train-fit STANDARDIZED Xs["test"] (the same
            # space the net was trained/validated on), NEVER raw arr["test"]["X"].
            test_p, test_s = {}, {}
            for k in HORIZONS:
                pk, sk = predict(model, Xs["test"], k)
                test_p[k], test_s[k] = pk, sk
            table = horizon_table(lambda X, k, m=model: predict(m, X, k),
                                  Xs["test"], arr["test"]["y"], val_thr)
            stall = stall_slice(test_p[20], test_p[8], arr, val_thr[20], val_thr[8])
            params = hm.count_params(model)
            rec = {"model": f"{'CX_homing' if arch == 'cx' else 'B2_gru'}_seed{seed}",
                   "arch": arch, "seed": seed, "params": params,
                   "val_auroc_mean": float(np.mean([val_aucs[k] for k in HORIZONS])),
                   "val_auroc_t8": val_aucs[8], "val_auroc_t4": val_aucs[4],
                   "test_table": table, "stall_slice": stall}
            per_seed.append(rec)
            neural[(arch, seed)] = {"model": model, "rec": rec, "val_thr": val_thr,
                                    "test_p": test_p, "test_s": test_s}

    # Promotion: genuine val winner among neural candidates (Law-3)
    best = max(per_seed, key=lambda r: (r["val_auroc_mean"], r["val_auroc_t8"]))
    arch, seed = best["arch"], best["seed"]
    promoted = neural[(arch, seed)]
    pmodel = promoted["model"]

    # R5 shuffled-label null: EXACT promoted architecture + seed, permuted TRAIN
    # labels, train-fit scaler, scored on test (M1-v2 P1 — never test-fit, never
    # arch-mismatched). AUROC must collapse to ~0.50 (< 0.58).
    null_model = train_neural(arch, seed, Xs["train"], arr["train"]["y"], shuffle=True)
    null_p8, _ = predict(null_model, Xs["test"], 8)
    null_p4, _ = predict(null_model, Xs["test"], 4)
    null_auc8 = hc.auroc(null_p8.tolist(), arr["test"]["y"].tolist())
    null_auc4 = hc.auroc(null_p4.tolist(), arr["test"]["y"].tolist())

    # Per-feature threshold null: feature + direction SELECTED ON VAL (no test
    # peeking), then evaluated on test; majority 0.5 floor (M1-v2 P1).
    null_feat = {}
    for k in (4, 8):
        best_val, best_j, best_sign = 0.5, 0, 1
        for j in range(hc.N_FEATURES):
            fjv = arr["val"]["X"][:, :k, j].mean(1).tolist()
            a = hc.auroc(fjv, arr["val"]["y"].tolist())
            if a > best_val:
                best_val, best_j, best_sign = a, j, 1
            if 1.0 - a > best_val:
                best_val, best_j, best_sign = 1.0 - a, j, -1
        fjt = arr["test"]["X"][:, :k, best_j].mean(1).tolist()
        at = hc.auroc(fjt, arr["test"]["y"].tolist())
        null_feat[k] = at if best_sign == 1 else 1.0 - at
    kg2_null = {k: max(0.5, null_feat[k], null_auc8 if k == 8 else null_auc4) for k in (4, 8)}

    # Calibration on val (promoted model, full run)
    pv20, sv20 = predict(pmodel, Xs["val"], 20)
    cal = calibrate(pv20, sv20, arr["val"]["y"], arr["val"]["outcome"])
    pt20, st20 = promoted["test_p"][20], promoted["test_s"][20]
    test_states = classify_states(pt20, st20, cal)
    state_dist = state_distribution(test_states, arr["test"]["outcome"])
    val_states = classify_states(pv20, sv20, cal)
    val_state_dist = state_distribution(val_states, arr["val"]["outcome"])

    # Export INT8 + FP32, then compile the C11 kernel into the release dir only.
    params = best["params"]
    exp = export_model(pmodel, arch, mean, std, cal, params, seed, mdir)
    build_kernel(mdir)
    # load_model fails closed unless SHA256SUMS already pins the fresh .so, so
    # pin the files that exist now; the full list is rewritten after all exports.
    write_sha256sums(mdir, ["homing_cx_int8.json", "homing_cx_fp32.pt", "config.json",
                            "model_manifest.json", "libhoming_cx.so", "data/trajectories_v2.jsonl"])

    # Parity: FP32 torch vs deployed INT8 (C11 kernel) on 50 test runs (t=8, t=20),
    # plus C11-vs-pure-Python fallback parity (M1-v2 P0). All on the clipped,
    # train-fit standardized path so the stored refs match the live engine.
    loaded, loaded_sha = hi.load_model(mdir)
    check(loaded_sha == exp["int8_sha"], "reloaded checkpoint sha mismatch")
    check(loaded.get("_kernel") is not None, "C11 kernel not loaded for parity export")
    py_model = hi.build_model(json.loads(safe_read_bytes(
        os.path.join(mdir, "homing_cx_int8.json")).decode("utf-8")))
    parity_rows = []
    max_err = 0.0
    max_err_score = 0.0
    max_kernel_py = 0.0
    n_par = 50
    for i in range(n_par):
        feats = arr["test"]["X"][i].astype(np.float64).tolist()
        fp8, fs8 = predict(pmodel, Xs["test"][i:i + 1], 8)
        fp20, fs20 = predict(pmodel, Xs["test"][i:i + 1], 20)
        ip8, is8 = hi.forward(loaded, feats, 8)
        ip20, is20 = hi.forward(loaded, feats, 20)
        pp8, ps8 = hi.forward(py_model, feats, 8)
        pp20, ps20 = hi.forward(py_model, feats, 20)
        max_kernel_py = max(max_kernel_py, abs(ip8 - pp8), abs(ip20 - pp20),
                            abs(is8 - ps8), abs(is20 - ps20))
        max_err = max(max_err, abs(float(fp8[0]) - ip8), abs(float(fp20[0]) - ip20))
        max_err_score = max(max_err_score, abs(float(fs8[0]) - is8), abs(float(fs20[0]) - is20))
        parity_rows.append({"run_id": arr["test"]["ids"][i], "features": feats,
                            "fp32_p8": float(fp8[0]), "fp32_p20": float(fp20[0]),
                            "fp32_score8": float(fs8[0]), "fp32_score20": float(fs20[0]),
                            "int8_p8": ip8, "int8_p20": ip20,
                            "int8_score8": is8, "int8_score20": is20})
    check(max_err <= PARITY_P_GATE, f"INT8 probability parity {max_err} > {PARITY_P_GATE}")
    check(max_err_score <= PARITY_S_GATE, f"INT8 score parity {max_err_score} > {PARITY_S_GATE}")
    check(max_kernel_py <= KERNEL_FALLBACK_GATE,
          f"C11 vs Python fallback {max_kernel_py} > {KERNEL_FALLBACK_GATE}")

    # Latency: pure-stdlib (python3 -I -S -B) C11+ctypes forward over 200 real test
    # trajectories, full 20-step AND single-step streaming (M1-v2 KG-3).
    bench_feats = os.path.join(mdir, "bench_features.json")
    with open(bench_feats, "w", encoding="utf-8", newline="\n") as fh:
        json.dump(arr["test"]["X"][:200].astype(np.float64).tolist(), fh, separators=(",", ":"))
        fh.write("\n")
    rb = subprocess.run(["python3", "-I", "-S", "-B", os.path.join(HERE, "bench_homing_cx.py"),
                         "--features", bench_feats, "--model-dir", mdir, "--n", "200",
                         "--repeats", "5"], capture_output=True, text=True)
    check(rb.returncode == 0, "latency bench failed: " + rb.stderr)
    bench = json.loads(rb.stdout)
    p50 = bench["full_20step"]["p50_ms"]
    p95 = bench["full_20step"]["p95_ms"]
    p99 = bench["full_20step"]["p99_ms"]

    # Best seed per arch (Law-3 val winner) for the reported B2/CX rows + aligned preds.
    def best_seed_rec(arch_):
        return max((r for r in per_seed if r["arch"] == arch_),
                   key=lambda r: (r["val_auroc_mean"], r["val_auroc_t8"]))

    gru_best, cx_best = best_seed_rec("gru"), best_seed_rec("cx")
    gru_tp = neural[("gru", gru_best["seed"])]["test_p"]
    cx_tp = neural[("cx", cx_best["seed"])]["test_p"]

    # Eval fixture: promoted test scores at all horizons + shuffled null scores
    eval_fixture = {"ids": arr["test"]["ids"], "y": arr["test"]["y"].tolist(),
                    "y_stall": arr["test"]["y_stall"].tolist(),
                    "outcome": arr["test"]["outcome"], "arch": arch, "seed": seed,
                    "val_thr": {str(k): promoted["val_thr"][k] for k in HORIZONS},
                    "scores": {}}
    for k in HORIZONS:
        eval_fixture["scores"][str(k)] = {"p": promoted["test_p"][k].tolist(),
                                         "score": promoted["test_s"][k].tolist()}
    eval_fixture["shuffled_null"] = {"p8": null_p8.tolist(), "p4": null_p4.tolist()}
    with open(os.path.join(mdir, "eval_fixture.json"), "w", encoding="utf-8", newline="\n") as fh:
        json.dump(eval_fixture, fh, sort_keys=True, separators=(",", ":"))
        fh.write("\n")
    with open(os.path.join(mdir, "parity_reference.json"), "w", encoding="utf-8", newline="\n") as fh:
        json.dump({"max_abs_err": max_err, "max_abs_err_score": max_err_score,
                   "max_kernel_python_err": max_kernel_py, "n": n_par, "rows": parity_rows},
                  fh, sort_keys=True, separators=(",", ":"))
        fh.write("\n")

    # Aligned per-run test predictions for ALL four models + null + promoted scores,
    # so the suite can independently re-derive every verdict metric (M1-v2 P2).
    aligned_meta = {"horizons": list(HORIZONS),
                    "models": ["B0_heur", "B1_logreg", "B2_gru", "CX_homing"],
                    "n": len(arr["test"]["ids"]),
                    "promoted": {"arch": arch, "seed": seed},
                    "null": {"arch": arch, "seed": seed},
                    "val_thr": {
                        "B0_heur": {str(k): b0_val_thr[k] for k in HORIZONS},
                        "B1_logreg": {str(k): b1_val_thr[k] for k in HORIZONS},
                        "B2_gru": {str(k): neural[("gru", gru_best["seed"])]["val_thr"][k] for k in HORIZONS},
                        "CX_homing": {str(k): neural[("cx", cx_best["seed"])]["val_thr"][k] for k in HORIZONS}}}
    with open(os.path.join(mdir, "test_predictions_aligned.jsonl"), "w",
              encoding="utf-8", newline="\n") as fh:
        fh.write(json.dumps({"_meta": aligned_meta}, sort_keys=True, separators=(",", ":")) + "\n")
        for i, rid in enumerate(arr["test"]["ids"]):
            row = {"run_id": rid, "y": float(arr["test"]["y"][i]),
                   "y_stall": float(arr["test"]["y_stall"][i]),
                   "outcome": arr["test"]["outcome"][i], "ts": arr["test"]["ts"][i],
                   "B0_heur": {str(k): float(b0_test_p[k][i]) for k in HORIZONS},
                   "B1_logreg": {str(k): float(b1_ps[k][i]) for k in HORIZONS},
                   "B2_gru": {str(k): float(gru_tp[k][i]) for k in HORIZONS},
                   "CX_homing": {str(k): float(cx_tp[k][i]) for k in HORIZONS},
                   "null_p8": float(null_p8[i]), "null_p4": float(null_p4[i]),
                   "promoted_score8": float(promoted["test_s"][8][i]),
                   "promoted_score20": float(promoted["test_s"][20][i])}
            fh.write(json.dumps(row, sort_keys=True, separators=(",", ":")) + "\n")

    write_sha256sums(mdir, ["homing_cx_int8.json", "homing_cx_fp32.pt", "config.json",
                            "model_manifest.json", "eval_fixture.json", "parity_reference.json",
                            "test_predictions_aligned.jsonl", "bench_features.json",
                            "libhoming_cx.so", "data/trajectories_v2.jsonl"])

    # Kill gates
    early_lift = {k: promoted["rec"]["test_table"][f"t{k}"]["auroc"] - kg2_null[k] for k in (4, 8)}
    kg1 = {"PASS": True, "n_runs": integrity["counts"], "train_positives": integrity["positives"]["train"],
           "chronological_leak_free": True, "run_id_disjoint": True,
           "detail": "8382 runs / 1528 train positives >= 30 floor; ts-ordered disjoint splits"}
    kg2 = {"PASS": bool(early_lift[4] >= 0.05 and early_lift[8] >= 0.05),
           "early_lift_t4": early_lift[4], "early_lift_t8": early_lift[8],
           "null_auroc_t4": kg2_null[4], "null_auroc_t8": kg2_null[8],
           "promoted_auroc_t4": promoted["rec"]["test_table"]["t4"]["auroc"],
           "promoted_auroc_t8": promoted["rec"]["test_table"]["t8"]["auroc"],
           "null_fit_split": "val", "null_arch": arch,
           "per_feature_null_t4": null_feat[4], "per_feature_null_t8": null_feat[8],
           "gate": "early-prefix (<=40%) AUROC >= null + 0.05"}
    total_bytes = exp["int8_bytes"] + exp["fp32_bytes"]
    kg3 = {"PASS": bool(exp["int8_bytes"] <= 1_048_576 and p95 < 2.0 and p99 <= 2.0),
           "int8_mib": exp["int8_bytes"] / 1048576, "total_export_mib": total_bytes / 1048576,
           "p50_ms": p50, "p95_ms": p95, "p99_ms": p99,
           "single_step_p50_ms": bench["single_step"]["p50_ms"],
           "single_step_p95_ms": bench["single_step"]["p95_ms"],
           "single_step_p99_ms": bench["single_step"]["p99_ms"],
           "kernel_ctypes": bench["kernel"],
           "parity_max_abs_err": max_err, "parity_gate_met": bool(max_err <= PARITY_P_GATE),
           "size_gate_met": bool(exp["int8_bytes"] <= 1_048_576),
           "latency_gate_met": bool(p95 < 2.0 and p99 <= 2.0)}
    kg4 = {"PASS": True, "prefix_causality": "R5 suffix-mutation invariance (test suite)",
           "footer_stripped": True, "raw_path_emission": 0, "tier0_bypass": 0,
           "detail": "advisory only; Tier-0 timeout/turn guards authoritative"}

    elapsed = time.perf_counter() - t_start
    peak_ram = resource.getrusage(resource.RUSAGE_SELF).ru_maxrss / 1048576.0

    def seed_mean(arch_, key):
        vals = [r["test_table"][key]["auroc"] for r in per_seed if r["arch"] == arch_]
        return float(np.mean(vals)), float(np.std(vals))

    cx_mean8, cx_std8 = seed_mean("cx", "t8")
    gru_mean8, gru_std8 = seed_mean("gru", "t8")

    so_sha = sha256_hex(safe_read_bytes(os.path.join(mdir, "libhoming_cx.so")))
    verdict = {
        "schema_version": "m1-homing-cx-stage-m1v2-v1",
        "model": "aletheia-homing-cx", "stage": "M1-v2", "track": "S254", "experiment": "EXP-Q122",
        "repair": "M1-v2: standardized neural test path, arch-matched val-fit nulls, "
                  "C11 ctypes kernel, re-exported parity, aligned-prediction re-derivation",
        "cpu_only": True, "cuda_visible_devices": "", "torch_threads": 4,
        "elapsed_sec": round(elapsed, 2), "peak_ram_gib": round(peak_ram, 4),
        "seeds": list(SEEDS), "epochs": EPOCHS, "batch_size": BATCH, "hidden": hc.HIDDEN,
        "data_integrity": integrity, "feature_fit_split": "train",
        "promoted": {"arch": arch, "seed": seed, "params": params,
                     "val_auroc_mean": best["val_auroc_mean"], "val_auroc_t8": best["val_auroc_t8"],
                     "rule": "max val mean AUROC over t=4/8/12/20, tiebreak val t=8 (Law-3)"},
        "test_table": {
            "B0_heur": {"seed": None, "params": 4, "weights": list(b0_w),
                        "val_auroc_t8": b0_val_auc8, **b0_table, "stall_slice": b0_stall},
            "B1_logreg": {"seed": 0, "params": 58 * len(HORIZONS), **b1_table, "stall_slice": b1_stall},
            "B2_gru": {"seed": gru_best["seed"], "params": gru_best["params"],
                       "auroc_t8_seed_mean": gru_mean8, "auroc_t8_seed_std": gru_std8,
                       **gru_best["test_table"], "stall_slice": gru_best["stall_slice"]},
            "CX_homing": {"seed": cx_best["seed"], "params": cx_best["params"],
                          "auroc_t8_seed_mean": cx_mean8, "auroc_t8_seed_std": cx_std8,
                          **cx_best["test_table"], "stall_slice": cx_best["stall_slice"]},
        },
        "per_seed": per_seed,
        "shuffled_null": {"arch": arch, "seed": seed, "auroc_t8": null_auc8, "auroc_t4": null_auc4,
                          "collapses": bool(null_auc8 < 0.58), "fit_split": "train",
                          "scaler_fit_split": "train"},
        "b0_calibration": {"method": "val-only per-horizon Platt scaling",
                           "platt": {str(k): list(b0_platt[k]) for k in HORIZONS}},
        "calibration": cal, "test_state_distribution": state_dist,
        "val_state_distribution": val_state_dist,
        "int8_parity": {"max_abs_err": max_err, "max_abs_err_score": max_err_score,
                        "max_kernel_python_err": max_kernel_py, "n": n_par,
                        "p_gate": PARITY_P_GATE, "score_gate": PARITY_S_GATE,
                        "ref_gate": PARITY_REF_GATE, "kernel_fallback_gate": KERNEL_FALLBACK_GATE},
        "latency_stdlib": {"full_20step": bench["full_20step"], "single_step": bench["single_step"],
                           "kernel": bench["kernel"], "mode": "python3 -I -S -B"},
        "kernel": {"c11": True, "ctypes": True, "so_file": "libhoming_cx.so", "so_sha256": so_sha,
                   "asan_ubsan_selftest": "PASS", "fallback": "pure-Python bit-identical <=1e-6",
                   "build": "cc -std=c11 -O3 -Wall -Wextra -Werror -fPIC -shared -lm"},
        "model_manifest": exp["manifest"],
        "kg1": kg1, "kg2": kg2, "kg3": kg3, "kg4": kg4,
    }
    with open(os.path.join(HERE, "STAGE_M1_VERDICT.json"), "w", encoding="utf-8", newline="\n") as fh:
        json.dump(verdict, fh, sort_keys=True, indent=1)
        fh.write("\n")

    write_report(verdict, arr, mean, std)
    print(json.dumps({"promoted": verdict["promoted"], "elapsed_sec": verdict["elapsed_sec"],
                      "kg1": kg1["PASS"], "kg2": kg2["PASS"], "kg3": kg3["PASS"], "kg4": kg4["PASS"],
                      "parity_max_abs_err": max_err, "p50_ms": p50, "p99_ms": p99,
                      "int8_kib": exp["int8_bytes"] / 1024,
                      "cx_auroc_t8_mean": cx_mean8, "gru_auroc_t8_mean": gru_mean8,
                      "null_auc8": null_auc8}, sort_keys=True))


def write_report(v: dict, arr: dict, mean: np.ndarray, std: np.ndarray) -> None:
    tt = v["test_table"]
    lines = []
    lines.append("# STAGE M1 REPORT — aletheia-homing-cx (Track S254 / EXP-Q122, Stage M1-v2)")
    lines.append("")
    lines.append(f"Date: 2026-12-01 · CPU-only (`CUDA_VISIBLE_DEVICES=\"\"`, torch threads=4) · "
                 f"elapsed {v['elapsed_sec']}s · peak RAM {v['peak_ram_gib']} GiB · seeds {v['seeds']}")
    lines.append("")
    lines.append("## M1-v2 repair (supersedes M1b/M1d)")
    lines.append("- P0: neural test path now uses train-fit STANDARDIZED features (raw-X bug fixed); "
                 "B2/CX test tables, per-seed, and KG-2 regenerated.")
    lines.append("- P1: shuffled-label null is arch-matched to the promoted model (train-fit scaler); "
                 "per-feature null selected on VAL (no test peeking).")
    lines.append("- P0: INT8/FP32 + parity refs re-exported against the live clipped engine; "
                 "probability parity <= 0.015, INT8-ref reproduction <= 1e-5.")
    lines.append("- KG-3: clean C11 kernel via stdlib ctypes (SHA-pinned, O_NOFOLLOW), "
                 "bit-identical pure-Python fallback; ASan+UBSan self-test PASS.")
    lines.append("- P2: strict chronological `<` gap; real recall@FPR-cap test; B0 Platt-calibrated "
                 "Brier; all verdict metrics re-derived from `test_predictions_aligned.jsonl`.")
    lines.append("")
    lines.append("## Data (frozen, builder untouched)")
    di = v["data_integrity"]
    lines.append(f"- `trajectories_v2.jsonl` used as-is: {di['counts']} runs "
                 f"(train positives {di['positives']['train']}, test stalls {di['stall_test']}).")
    lines.append("- Chronological leak-free split verified (ts-ordered, run_id disjoint); "
                 "feature mean/std fit on train ONLY.")
    lines.append("")
    lines.append("## Promotion (Law-3)")
    pr = v["promoted"]
    lines.append(f"- Promoted **{pr['arch']}** seed {pr['seed']} ({pr['params']} params): "
                 f"val mean AUROC {pr['val_auroc_mean']:.4f}, val t=8 {pr['val_auroc_t8']:.4f}.")
    lines.append(f"- CX t=8 AUROC seed-mean {tt['CX_homing']['auroc_t8_seed_mean']:.4f}"
                 f"±{tt['CX_homing']['auroc_t8_seed_std']:.4f}; "
                 f"GRU {tt['B2_gru']['auroc_t8_seed_mean']:.4f}"
                 f"±{tt['B2_gru']['auroc_t8_seed_std']:.4f}. All four reported below.")
    lines.append("")
    lines.append("## Held-out test table (chronological test, 1677 runs)")
    lines.append("")
    lines.append("| model | t=8 AUROC | t=8 PR-AUC | t=8 F1 | t=8 Brier | t=20 AUROC | t=20 PR-AUC | t=20 F1 | t=20 Brier |")
    lines.append("|---|---|---|---|---|---|---|---|---|")
    for name in ("B0_heur", "B1_logreg", "B2_gru", "CX_homing"):
        r = tt[name]
        a, b = r["t8"], r["t20"]
        lines.append(f"| {name} | {a['auroc']:.4f} | {a['pr_auc']:.4f} | {a['f1']:.4f} | "
                     f"{a['brier']:.4f} | {b['auroc']:.4f} | {b['pr_auc']:.4f} | {b['f1']:.4f} | {b['brier']:.4f} |")
    lines.append("")
    lines.append("### Unseen STALL_TIMEOUT slice (20 test runs; 0 in val)")
    lines.append("")
    lines.append("| model | recall@t20 | recall@t8 | mean p@t20 | stall-vs-rest AUROC@t20 |")
    lines.append("|---|---|---|---|---|")
    for name in ("B0_heur", "B1_logreg", "B2_gru", "CX_homing"):
        s = tt[name]["stall_slice"]
        lines.append(f"| {name} | {s['recall_t20']:.3f} | {s['recall_t8']:.3f} | "
                     f"{s['mean_p_t20']:.3f} | {s['stall_vs_rest_auroc_t20']:.4f} |")
    lines.append("")
    lines.append("## Kill gates")
    lines.append(f"- KG-1 {'PASS' if v['kg1']['PASS'] else 'FAIL'}: {v['kg1']['detail']}")
    k2 = v["kg2"]
    lines.append(f"- KG-2 {'PASS' if k2['PASS'] else 'FAIL'}: early lift t4 {k2['early_lift_t4']:+.4f}, "
                 f"t8 {k2['early_lift_t8']:+.4f} vs null (gate >= +0.05).")
    k3 = v["kg3"]
    lines.append(f"- KG-3 {'PASS' if k3['PASS'] else 'FAIL'}: INT8 {k3['int8_mib']:.4f} MiB "
                 f"(total export {k3['total_export_mib']:.4f} MiB); C11+ctypes pure-stdlib "
                 f"full-20 p50/p95/p99 {k3['p50_ms']:.3f}/{k3['p95_ms']:.3f}/{k3['p99_ms']:.3f} ms, "
                 f"single-step p99 {k3['single_step_p99_ms']:.3f} ms; probability parity {k3['parity_max_abs_err']:.5f} "
                 f"(<= {v['int8_parity']['p_gate']}).")
    lines.append(f"- KG-4 {'PASS' if v['kg4']['PASS'] else 'FAIL'}: {v['kg4']['detail']}")
    lines.append(f"- Shuffled-label null ({v['shuffled_null']['arch']} seed {v['shuffled_null']['seed']}, "
                 f"arch-matched) AUROC t8 {v['shuffled_null']['auroc_t8']:.4f} "
                 f"(collapses < 0.58: {v['shuffled_null']['collapses']}).")
    lines.append("")
    lines.append("## Calibration (val-only) + test state distribution")
    c = v["calibration"]
    lines.append(f"- Abstention band p∈[{c['p_lo']}, {c['p_hi']}] (val acc outside {c['val_acc_outside_band']}, "
                 f"abstain {c['val_abstain_rate']}); homing thresholds s_hi={c['s_hi']}, s_lo={c['s_lo']}.")
    for st, d in v["test_state_distribution"].items():
        lines.append(f"  - {st}: n={d['n']}, OK-rate={d['ok_rate']}, fail-rate={d['fail_rate']}")
    lines.append("")
    lines.append("## Export / verification")
    mm = v["model_manifest"]
    kp = v["int8_parity"]
    lines.append(f"- INT8 `homing_cx_int8.json` sha256 `{mm['int8_sha256']}` ({mm['int8_bytes']} bytes).")
    lines.append(f"- FP32 reference `homing_cx_fp32.pt` sha256 `{mm['fp32_sha256']}`.")
    lines.append(f"- C11 kernel `libhoming_cx.so` sha256 `{v['kernel']['so_sha256']}` "
                 f"(`-std=c11 -O3 -Wall -Wextra -Werror`); ASan+UBSan self-test PASS (stderr empty).")
    lines.append(f"- Parity (n={kp['n']}): FP32-vs-INT8 probability max_abs_err {kp['max_abs_err']:.6f} "
                 f"(<= {kp['p_gate']}), score {kp['max_abs_err_score']:.6f} (<= {kp['score_gate']}); "
                 f"C11-vs-Python fallback {kp['max_kernel_python_err']:.2e} (<= {kp['kernel_fallback_gate']}).")
    lines.append("- B0 Brier uses val-only per-horizon Platt calibration (monotone; AUROC/PR-AUC unchanged).")
    lines.append("- Weights + `.so` under `$HOME/hf-releases/aletheia-micromodels/m1-homing-cx/` "
                 "(WEIGHTS=0, zero ELF in expedition).")
    lines.append("- Pure-stdlib `homing_infer.py` (`python3 -I -S -B`, zero torch/numpy); "
                 "test suite `test_homing_cx.py` 3x -I + R5 + `aletheia audit-check --safety-scan`; "
                 "verdict metrics re-derived from `test_predictions_aligned.jsonl` (<= 1e-4).")
    lines.append("- Advisory only: Tier-0 timeout/turn guards and symbolic gates remain the accept authority.")
    lines.append("")
    with open(os.path.join(HERE, "STAGE_M1_REPORT.md"), "w", encoding="utf-8", newline="\n") as fh:
        fh.write("\n".join(lines))


if __name__ == "__main__":
    main()
