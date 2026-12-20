#!/usr/bin/env python3
"""LPI-206 Track 3 — 4-Probe Mathematical Interpretability Tomography Suite.

Unifies muat (quotient-section errors E_obs/E_rep/E_sel), JEPA-PRH 2610.39302 +
the-platonic-manifold (O(k) Gram/Procrustes identification), NeDO SO(d) chirality
(det M(XQ^T) = det(Q) det M(X)), Yang-Poggio 2510.02670 (bi-Lipschitz breakdown
kappa), HasFullNorm/FERN/inky (holospheric radial-vs-angular decomposition +
dyadic singular-value filtration entropy) into four exact diagnostic operators
with matched null controls, measured live on real cached local models:

  Pair A (post-training): Qwen2.5-1.5B        vs Qwen2.5-1.5B-Instruct
  Pair B (quantization):  Qwen2.5-0.5B (FP32) vs Qwen2.5-0.5B-Siliquant-A16-...

R4 constraints honored: zero bare `assert` (all checks raise RuntimeError via
`check`), deterministic (fixed seeds), no network (HF_HUB_OFFLINE=1, local
snapshot paths only), no downloads, no training, CPU-only forward passes.
Runs cleanly under: python3 -I -B / -I -O -B / -I -B -W error.

Exact operators (no metaphor):
  P1  M_l = Xp^T Yp / N in a shared top-k PCA subspace; chirality sign
      s_l = sign(det M_l); Procrustes Q* over O(k) vs constrained SO(k)
      residuals res_O, res_SO; linear CKA (Gram-only, O(k)-blind).
      Nulls: row-permutation, random O(k) (CKA invariant EXACTLY, det flips
      iff det Q_r = -1), injected reflection diag(-1,1,...) (must be detected).
  P2  Behavioral target b_i = logit(" yes") - logit(" no") at last position.
      E_obs  = LOO nearest-neighbor predictor RMSE of b in h_l space
               (empirical behavioral fiber diameter).
      E_rep  = held-out dual-ridge linear-probe RMSE (representation floor).
      E_sel(r) = held-out rank-r PCA-readout RMSE (selection cost).
      Nulls: scrambled targets / scrambled rows (R^2 must collapse to ~0).
  P3  kappa_l = max_ij r_ij * max_ij 1/r_ij with
      r_ij = ||h_{l+1}^i - h_{l+1}^j|| / ||h_l^i - h_l^j||  (bi-Lipschitz
      distortion of the layer map on the prompt cloud).
      Null: mismatched-pairing permutation of layer l+1 indices.
      Quantization-concentration test: Spearman(kappa_l, drift_l) vs 500
      seeded layer-label permutations (empirical p-value).
  P4  Residual update Dh_l = h_{l+1} - h_l decomposed into radial
      (parallel to h_l) vs angular (orthogonal) energy fractions on S^{d-1};
      dyadic singular-value filtration entropy H_l = -sum_k p_k ln p_k with
      p_k = energy mass in octave bin floor(log2 sigma).
      Nulls: column-shuffle, matched-Frobenius Gaussian; exactness proof:
      left-orthogonal invariance of singular values (|dH| < 1e-10).
"""

import os
import sys

# --- offline / determinism environment (set before any hub import) -----------
os.environ["HF_HUB_OFFLINE"] = "1"
os.environ["TRANSFORMERS_OFFLINE"] = "1"
os.environ["HF_DATASETS_OFFLINE"] = "1"
os.environ["CUDA_VISIBLE_DEVICES"] = ""
os.environ["TOKENIZERS_PARALLELISM"] = "false"

import glob
import json
import math
import time
import warnings

import numpy as np
import torch

SEED = 206
HERE = os.path.dirname(os.path.abspath(__file__))
RESULTS_PATH = os.path.join(HERE, "t3_interp_results.json")
SNAP_ROOT = os.path.expanduser("~/.cache/huggingface/hub")
SILIQ_05 = os.path.expanduser(
    "~/hf-releases/Qwen2.5-0.5B-Siliquant-A16-BlockH4-QuadLPT-4.5bpw"
)
K_SUBSPACE = 16          # Probe-1 shared PCA subspace dimension
RIDGE_ALPHA_REL = 1e-2  # ridge alpha relative to mean diagonal of XtX
RANK_LIST = [2, 4, 8]    # Probe-2 rank-r readout ladder
N_PERM_NULL = 500        # Probe-3 layer-label permutation null count
N_KAPPA_NULL = 8         # Probe-3 mismatched-pairing null repeats
BATCH_SIZE = 8


def check(cond, msg):
    """R4: no bare asserts anywhere; every failure raises with a message."""
    if not cond:
        raise RuntimeError("CHECK FAILED: " + str(msg))


def rng_for(tag):
    """Deterministic independent RNG stream per diagnostic tag.

    Uses crc32 (stable across processes); builtin hash() is salted per
    process and would break run-to-run determinism under python -I.
    """
    import zlib
    key = zlib.crc32(repr((SEED, tag)).encode("utf-8")) % (2**32)
    return np.random.default_rng(key)


# ---------------------------------------------------------------------------
# Prompt battery: 4 families x 8 prompts, 16 yes / 16 no, all ending in
# "Answer yes or no:" so the behavioral margin uses identical answer tokens.
# ---------------------------------------------------------------------------
def build_battery():
    bat = []

    def add(family, text, target):
        bat.append({"family": family, "text": text, "target": int(target)})

    # A: arithmetic parity (target +1 == result odd)
    for a, b in [(13, 24), (10, 20), (7, 8), (100, 23),
                 (44, 12), (9, 9), (31, 14), (50, 50)]:
        add("parity", f"Compute {a} + {b}. Is the result odd? Answer yes or no:",
            1 if (a + b) % 2 == 1 else -1)
    # B: negation detection (target +1 == sentence contains "not")
    for s, t in [("The sky is blue.", -1), ("The sky is not blue.", 1),
                 ("Dogs are loyal animals.", -1), ("Dogs are not loyal animals.", 1),
                 ("The meeting starts at noon.", -1),
                 ("The meeting does not start at noon.", 1),
                 ("She owns a red car.", -1), ("She does not own a red car.", 1)]:
        add("negation", f"Sentence: '{s}' Does the sentence contain the word 'not'? "
                        f"Answer yes or no:", t)
    # C: syntactic role (target +1 == word is the subject)
    for s, w, t in [("The cat chased the mouse.", "cat", 1),
                    ("The cat chased the mouse.", "mouse", -1),
                    ("The chef cooked the meal.", "chef", 1),
                    ("The chef cooked the meal.", "meal", -1),
                    ("The dog bit the man.", "dog", 1),
                    ("The dog bit the man.", "man", -1),
                    ("Sara read the book.", "Sara", 1),
                    ("Sara read the book.", "book", -1)]:
        add("syntactic", f"In the sentence '{s}' is the word '{w}' the subject of "
                         f"the sentence? Answer yes or no:", t)
    # D: factual recall (target +1 == city is the capital)
    for c, k, t in [("Paris", "France", 1), ("Lyon", "France", -1),
                    ("Tokyo", "Japan", 1), ("Osaka", "Japan", -1),
                    ("Berlin", "Germany", 1), ("Munich", "Germany", -1),
                    ("Madrid", "Spain", 1), ("Barcelona", "Spain", -1)]:
        add("factual", f"Is {c} the capital of {k}? Answer yes or no:", t)

    n_pos = sum(1 for e in bat if e["target"] == 1)
    check(len(bat) == 32, f"battery size {len(bat)} != 32")
    check(n_pos == 16, f"battery balance {n_pos} != 16")
    return bat


# ---------------------------------------------------------------------------
# Model loading + hidden-state extraction (CPU, FP32, offline, sequential)
# ---------------------------------------------------------------------------
def snapshot_path(repo_id):
    pat = os.path.join(SNAP_ROOT, "models--" + repo_id.replace("/", "--"),
                       "snapshots", "*/")
    hits = sorted(glob.glob(pat))
    check(len(hits) >= 1, f"no cached snapshot for {repo_id}")
    return hits[-1]


def load_model(path, trust_remote):
    from transformers import AutoModelForCausalLM, AutoTokenizer
    from transformers.utils import logging as tf_logging
    tf_logging.disable_progress_bar()
    tf_logging.set_verbosity_error()
    tok = AutoTokenizer.from_pretrained(path, local_files_only=True,
                                        trust_remote_code=trust_remote)
    if tok.pad_token is None:
        tok.pad_token = tok.eos_token
    tok.padding_side = "right"
    mdl = AutoModelForCausalLM.from_pretrained(
        path, local_files_only=True, trust_remote_code=trust_remote,
        dtype=torch.float32, attn_implementation="eager")
    mdl.eval()
    return tok, mdl


def extract_states(tok, mdl, texts):
    """Return per-layer mask-mean-pooled hidden states (N,L+1,d) + yes/no margin.

    Mean pooling (over real tokens) is used as the primary representation
    because every prompt ends in the same token (": " after "no"), and the
    layer-0 residual stream at that position is just the shared token
    embedding (RoPE acts inside attention, not on the stream), making
    last-token layer-0 states identical across prompts. The degeneracy is
    verified and recorded as an observation instead of silently skipped.
    """
    yes_ids = tok.encode(" yes", add_special_tokens=False)
    no_ids = tok.encode(" no", add_special_tokens=False)
    check(len(yes_ids) == 1 and len(no_ids) == 1,
          f"answer tokens not single: yes={yes_ids} no={no_ids}")
    yes_id, no_id = yes_ids[0], no_ids[0]
    n = len(texts)
    hidden = None
    last_tok = None
    margins = np.zeros(n, dtype=np.float64)
    with torch.no_grad():
        for s in range(0, n, BATCH_SIZE):
            chunk = texts[s:s + BATCH_SIZE]
            enc = tok(chunk, return_tensors="pt", padding=True)
            out = mdl(**enc, output_hidden_states=True)
            last_idx = enc["attention_mask"].sum(dim=1) - 1
            hs = torch.stack(out.hidden_states, dim=1)  # (B, L+1, T, d)
            b = hs.shape[0]
            gather_idx = last_idx.view(b, 1, 1, 1).expand(b, hs.shape[1], 1,
                                                          hs.shape[3])
            sel = hs.gather(2, gather_idx).squeeze(2)  # (B, L+1, d) last-token
            mask = enc["attention_mask"].to(hs.dtype).view(b, 1, -1, 1)
            counts = enc["attention_mask"].sum(dim=1).view(b, 1, 1)
            mean_pool = (hs * mask).sum(dim=2) / counts  # (B, L+1, d)
            arr = mean_pool.to(torch.float64).numpy()
            arr_last = sel.to(torch.float64).numpy()
            if hidden is None:
                hidden = np.zeros((n, arr.shape[1], arr.shape[2]),
                                 dtype=np.float64)
                last_tok = np.zeros_like(hidden)
            hidden[s:s + b] = arr
            last_tok[s:s + b] = arr_last
            logits = out.logits.to(torch.float64).numpy()
            for j in range(b):
                li = int(last_idx[j])
                margins[s + j] = float(logits[j, li, yes_id] -
                                        logits[j, li, no_id])
    check(hidden is not None and np.isfinite(hidden).all(),
          "non-finite hidden states")
    check(np.isfinite(margins).all(), "non-finite margins")
    # verified observation: last-token layer-0 states across prompts
    d0 = np.sqrt(np.maximum(
        np.sum(last_tok[:, 0, :] ** 2, axis=1)[:, None]
        + np.sum(last_tok[:, 0, :] ** 2, axis=1)[None, :]
        - 2.0 * (last_tok[:, 0, :] @ last_tok[:, 0, :].T), 0.0))
    obs = {"last_token_layer0_max_pairwise_dist": float(d0.max()),
           "last_token_layer0_all_identical": bool(d0.max() == 0.0)}
    return hidden, margins, {"yes_id": yes_id, "no_id": no_id}, obs


# ---------------------------------------------------------------------------
# Shared numeric helpers (exact operators, FP64)
# ---------------------------------------------------------------------------
def center_rows(A):
    return A - A.mean(axis=0, keepdims=True)


def linear_cka(X, Y):
    """Linear CKA = ||Yc^T Xc||_F^2 / (||Xc^T Xc||_F ||Yc^T Yc||_F)."""
    Xc, Yc = center_rows(X), center_rows(Y)
    num = float(np.sum((Yc.T @ Xc) ** 2))
    den = float(np.linalg.norm(Xc.T @ Xc) * np.linalg.norm(Yc.T @ Yc))
    check(den > 0, "CKA denominator zero")
    return num / den


def top_k_basis(Xc, k):
    """Top-k right singular vectors of centered X (d x k)."""
    _, _, Vt = np.linalg.svd(Xc, full_matrices=False)
    return Vt[:k].T


def procrustes_O(Xp, Yp):
    """Q* = argmin_{Q in O(k)} ||Xp Q - Yp||_F ; returns Q, rel residual."""
    M = Xp.T @ Yp
    U, _, Vt = np.linalg.svd(M)
    Q = U @ Vt
    res = float(np.sum((Xp @ Q - Yp) ** 2) / max(np.sum(Yp ** 2), 1e-300))
    return Q, res


def procrustes_SO(Xp, Yp):
    """Best proper-rotation alignment (det Q = +1 constraint)."""
    M = Xp.T @ Yp
    U, S, Vt = np.linalg.svd(M)
    d = np.ones(M.shape[0])
    d[-1] = np.linalg.det(U @ Vt)
    Q = U @ np.diag(d) @ Vt
    res = float(np.sum((Xp @ Q - Yp) ** 2) / max(np.sum(Yp ** 2), 1e-300))
    return Q, res


def random_orthogonal(k, rng):
    G = rng.standard_normal((k, k))
    Q, R = np.linalg.qr(G)
    Q = Q @ np.diag(np.sign(np.diag(R)))
    return Q


def sign_det(M, rel_tol=1e-10):
    """Robust sign of det(M); returns 0 if numerically singular.

    Degeneracy is judged by the singular-value ratio s_min/s_max: det itself
    equals the signed product of singular values, so |det| cannot be compared
    against prod(sv) (that ratio is identically 1).
    """
    sv = np.linalg.svd(M, compute_uv=False)
    if sv[-1] <= rel_tol * max(sv[0], 1e-300):
        return 0, 0.0
    det = float(np.linalg.det(M))
    return (1 if det > 0 else -1), det


def dual_ridge_fit_predict(Xtr, ytr, Xte, alpha_rel):
    """Kernel-dual ridge (linear kernel); exact same solution as primal."""
    Xtr_c = Xtr - Xtr.mean(axis=0, keepdims=True)
    mu_y = float(ytr.mean())
    ytr_c = ytr - mu_y
    Xte_c = Xte - Xtr.mean(axis=0, keepdims=True)
    K = Xtr_c @ Xtr_c.T
    alpha = alpha_rel * float(np.trace(K)) / max(K.shape[0], 1)
    check(alpha > 0, "ridge alpha non-positive")
    A = K + alpha * np.eye(K.shape[0])
    dual = np.linalg.solve(A, ytr_c)
    pred = Xte_c @ Xtr_c.T @ dual + mu_y
    return pred


def rmse(a, b):
    return float(np.sqrt(np.mean((np.asarray(a) - np.asarray(b)) ** 2)))


def r2_score(y, pred):
    sst = float(np.sum((y - y.mean()) ** 2))
    if sst <= 0:
        return 0.0
    return 1.0 - float(np.sum((y - pred) ** 2)) / sst


def _avg_ranks(v):
    v = np.asarray(v, dtype=np.float64)
    order = np.argsort(v, kind="mergesort")
    r = np.empty(len(v), dtype=np.float64)
    sv = v[order]
    i = 0
    while i < len(v):
        j = i
        while j + 1 < len(v) and sv[j + 1] == sv[i]:
            j += 1
        r[order[i:j + 1]] = 0.5 * (i + j) + 1.0
        i = j + 1
    return r


def spearman(x, y):
    """Spearman rho via average ranks (manual, no scipy dependency)."""
    x = np.asarray(x, dtype=np.float64)
    y = np.asarray(y, dtype=np.float64)
    rx, ry = _avg_ranks(x), _avg_ranks(y)
    rx = rx - rx.mean()
    ry = ry - ry.mean()
    den = math.sqrt(float(rx @ rx) * float(ry @ ry))
    if den <= 0:
        return 0.0
    return float(rx @ ry) / den


# ---------------------------------------------------------------------------
# Probe 1 — NeDO SO(k) chirality vs Gram-only blindspot (pair-level, per layer)
# ---------------------------------------------------------------------------
def probe1_chirality(HA, HB, tag):
    """HA, HB: (N, L+1, d) hidden stacks of model A and model B."""
    n, L1, d = HA.shape
    k = int(min(K_SUBSPACE, n // 2, d))
    check(k >= 2, "subspace too small")
    rng = rng_for(("p1", tag))
    layers = []
    blind_diff_max = 0.0
    refl_detect = 0
    refl_total = 0
    for l in range(L1):
        X = HA[:, l, :]
        Y = HB[:, l, :]
        Xc, Yc = center_rows(X), center_rows(Y)
        V = top_k_basis(Xc, k)
        Xp, Yp = Xc @ V, Yc @ V
        M = (Xp.T @ Yp) / n
        sM, detM = sign_det(M)
        Q, res_O = procrustes_O(Xp, Yp)
        _Qso, res_SO = procrustes_SO(Xp, Yp)
        sQ, _ = sign_det(Q)
        cka_full = linear_cka(X, Y)
        cka_k = linear_cka(Xp, Yp)
        # --- null 1: row permutation of Y (breaks pairing) ---
        perm = rng.permutation(n)
        Yperm = Yp[perm]
        s_perm, _ = sign_det((Xp.T @ Yperm) / n)
        cka_perm = linear_cka(Xp, Yperm)
        # --- null 2: random O(k) acting on Yp (Gram/CKA blindspot) ---
        Qr = random_orthogonal(k, rng)
        Yrot = Yp @ Qr.T
        s_rot, _ = sign_det((Xp.T @ Yrot) / n)
        cka_rot = linear_cka(Xp, Yrot)
        blind_diff_max = max(blind_diff_max, abs(cka_rot - cka_k))
        detQr = float(np.linalg.det(Qr))
        # --- null 3: injected reflection diag(-1,1,...) must be detected ---
        R = np.eye(k)
        R[0, 0] = -1.0
        Yrefl = Yp @ R.T
        s_refl, _ = sign_det((Xp.T @ Yrefl) / n)
        cka_refl = linear_cka(Xp, Yrefl)
        refl_total += 1
        if s_refl == -sM and abs(cka_refl - cka_k) < 1e-9:
            refl_detect += 1
        layers.append({
            "layer": l,
            "chirality_sign_detM": int(sM),
            "log10_abs_detM": float(math.log10(abs(detM))) if detM != 0 else None,
            "procrustes_sign_detQ": int(sQ),
            "sign_consistency": int(sM == sQ),
            "res_O": res_O,
            "res_SO": res_SO,
            "res_SO_over_res_O": (res_SO / res_O) if res_O > 0 else None,
            "cka_full": cka_full,
            "cka_k": cka_k,
            "null_perm_sign": int(s_perm),
            "null_perm_cka_k": cka_perm,
            "null_rot_sign": int(s_rot),
            "null_rot_detQ": detQr,
            "null_rot_cka_k": cka_rot,
            "null_rot_sign_flip_expected": int(s_rot == (-sM if detQr < 0 else sM)),
            "null_refl_sign": int(s_refl),
            "null_refl_cka_k": cka_refl,
        })
    signs = np.array([e["chirality_sign_detM"] for e in layers])
    ckas = np.array([e["cka_full"] for e in layers])
    perm_signs = np.array([e["null_perm_sign"] for e in layers])
    rot_flip_ok = np.array([e["null_rot_sign_flip_expected"] for e in layers])
    summary = {
        "k_subspace": k,
        "n_layers": L1,
        "n_reflection_layers_sign_neg": int(np.sum(signs < 0)),
        "n_degenerate_layers_sign_zero": int(np.sum(signs == 0)),
        "n_gram_blindspot_layers_cka_gt_095_and_sign_neg":
            int(np.sum((ckas > 0.95) & (signs < 0))),
        "mean_cka_full": float(ckas.mean()),
        "min_cka_full": float(ckas.min()),
        "null_perm_reflection_rate": float(np.mean(perm_signs < 0)),
        "null_rot_sign_flip_consistency_rate": float(rot_flip_ok.mean()),
        "cka_blindspot_max_abs_diff_under_random_Ok": blind_diff_max,
        "injected_reflection_detection_rate": refl_detect / max(refl_total, 1),
        "sign_consistency_detM_vs_detQ_rate":
            float(np.mean([e["sign_consistency"] for e in layers])),
        "mean_res_O": float(np.mean([e["res_O"] for e in layers])),
        "mean_res_SO": float(np.mean([e["res_SO"] for e in layers])),
        "n_layers_res_SO_gt_2x_res_O":
            int(sum(1 for e in layers
                    if e["res_SO_over_res_O"] is not None
                    and e["res_SO_over_res_O"] > 2.0)),
    }
    return {"summary": summary, "layers": layers}


# ---------------------------------------------------------------------------
# Probe 2 — muat empirical quotient-section decomposition (per model, per layer)
# ---------------------------------------------------------------------------
def probe2_muat(H, b, tag):
    """H: (N, L+1, d); b: (N,) behavioral margins.

    All errors are 2-fold out-of-fold (OOF): even/odd index splits, each fold
    predicted from the other, pooled. E_obs uses train-only nearest neighbors
    for test points (held-out, comparable to E_rep/E_sel). All RMSEs are also
    reported normalized by std(b) so models with different margin scales are
    comparable. Empirical caveat (muat L2): the NN predictor is one specific
    predictor, so empirical E_obs upper-bounds the true fiber error; the
    ordering E_obs <= E_rep is guaranteed only for the true infima.
    """
    n, L1, d = H.shape
    rng = rng_for(("p2", tag))
    folds = [(np.arange(n) % 2 == 0, np.arange(n) % 2 == 1),
             (np.arange(n) % 2 == 1, np.arange(n) % 2 == 0)]
    sd = float(b.std())
    check(sd > 0, "zero-variance behavioral target")
    layers = []
    for l in range(L1):
        X = H[:, l, :]
        oof_obs = np.zeros(n)
        oof_rep = np.zeros(n)
        oof_sel = {str(r): np.zeros(n) for r in RANK_LIST}
        for tr, te in folds:
            Xtr, Xte = X[tr], X[te]
            # held-out E_obs: NN among TRAIN points only
            D = np.sqrt(np.maximum(
                np.sum(Xte ** 2, axis=1)[:, None]
                + np.sum(Xtr ** 2, axis=1)[None, :]
                - 2.0 * (Xte @ Xtr.T), 0.0))
            nn = np.argmin(D, axis=1)
            oof_obs[te] = b[tr][nn]
            oof_rep[te] = dual_ridge_fit_predict(Xtr, b[tr], Xte,
                                                 RIDGE_ALPHA_REL)
            Xtr_c = Xtr - Xtr.mean(axis=0, keepdims=True)
            _, _, Vt = np.linalg.svd(Xtr_c, full_matrices=False)
            for r in RANK_LIST:
                r_eff = int(min(r, Vt.shape[0]))
                Vr = Vt[:r_eff].T
                oof_sel[str(r)][te] = dual_ridge_fit_predict(
                    Xtr @ Vr, b[tr], Xte @ Vr, RIDGE_ALPHA_REL)
        e_obs = rmse(b, oof_obs)
        e_rep = rmse(b, oof_rep)
        r2_rep = r2_score(b, oof_rep)
        e_sel = {k: rmse(b, v) for k, v in oof_sel.items()}
        # all-data LOO NN fiber diameter (secondary, muat L2 exact form)
        Df = np.sqrt(np.maximum(
            np.sum(X ** 2, axis=1)[:, None] + np.sum(X ** 2, axis=1)[None, :]
            - 2.0 * (X @ X.T), 0.0))
        np.fill_diagonal(Df, np.inf)
        nnf = np.argmin(Df, axis=1)
        fiber_diam_half_max = 0.5 * float(np.max(np.abs(b - b[nnf])))
        nn_sign_agree = float(np.mean(np.sign(b) == np.sign(b[nnf])))
        # nulls: scrambled targets, scrambled rows (full OOF redo)
        def oof_ridge(Xm, yv):
            pred = np.zeros(n)
            for tr, te in folds:
                pred[te] = dual_ridge_fit_predict(Xm[tr], yv[tr], Xm[te],
                                                  RIDGE_ALPHA_REL)
            return pred
        b_sc = b[rng.permutation(n)]
        pred_null = oof_ridge(X, b_sc)
        e_rep_null = rmse(b_sc, pred_null)
        r2_null = r2_score(b_sc, pred_null)
        X_sc = X[rng.permutation(n)]
        pred_null2 = oof_ridge(X_sc, b)
        e_rep_null_rows = rmse(b, pred_null2)
        layers.append({
            "layer": l,
            "E_obs_nn_rmse": e_obs,
            "E_obs_nn_rmse_norm": e_obs / sd,
            "fiber_diameter_half_max": fiber_diam_half_max,
            "nn_sign_agreement": nn_sign_agree,
            "E_rep_ridge_rmse": e_rep,
            "E_rep_ridge_rmse_norm": e_rep / sd,
            "R2_rep": r2_rep,
            "E_sel_rmse": e_sel,
            "E_sel_rmse_norm": {k: v / sd for k, v in e_sel.items()},
            "gap_rep_minus_obs": e_rep - e_obs,
            "gap_rep_minus_obs_norm": (e_rep - e_obs) / sd,
            "gap_sel2_minus_rep": e_sel[str(RANK_LIST[0])] - e_rep,
            "gap_sel8_minus_rep": e_sel[str(RANK_LIST[-1])] - e_rep,
            "gap_sel8_minus_rep_norm":
                (e_sel[str(RANK_LIST[-1])] - e_rep) / sd,
            "null_scrambled_target_rmse": e_rep_null,
            "null_scrambled_target_R2": r2_null,
            "null_scrambled_rows_rmse": e_rep_null_rows,
            "std_b": sd,
        })
    arr = lambda key: np.array([e[key] for e in layers], dtype=np.float64)
    summary = {
        "mean_E_obs": float(arr("E_obs_nn_rmse").mean()),
        "mean_E_obs_norm": float(arr("E_obs_nn_rmse_norm").mean()),
        "mean_E_rep": float(arr("E_rep_ridge_rmse").mean()),
        "mean_E_rep_norm": float(arr("E_rep_ridge_rmse_norm").mean()),
        "mean_R2_rep": float(arr("R2_rep").mean()),
        "mean_gap_rep_minus_obs_norm":
            float(arr("gap_rep_minus_obs_norm").mean()),
        "mean_gap_sel8_minus_rep_norm":
            float(arr("gap_sel8_minus_rep_norm").mean()),
        "mean_null_scrambled_target_R2":
            float(arr("null_scrambled_target_R2").mean()),
        "mean_null_scrambled_rows_rmse":
            float(arr("null_scrambled_rows_rmse").mean()),
        "std_b": sd,
        "argmax_E_obs_layer": int(np.argmax(arr("E_obs_nn_rmse"))),
        "argmax_R2_rep_layer": int(np.argmax(arr("R2_rep"))),
        "argmin_gap_sel8_layer": int(np.argmin(arr("gap_sel8_minus_rep"))),
    }
    return {"summary": summary, "layers": layers}


# ---------------------------------------------------------------------------
# Probe 3 — Yang-Poggio bi-Lipschitz breakdown index (per model + pair drift)
# ---------------------------------------------------------------------------
def pairwise_dists(X):
    G = X @ X.T
    D2 = np.maximum(np.diag(G)[:, None] + np.diag(G)[None, :] - 2.0 * G, 0.0)
    return np.sqrt(D2)


def probe3_kappa(H, tag):
    """H: (N, L+1, d). Returns per-transition kappa + mismatched null."""
    n, L1, d = H.shape
    rng = rng_for(("p3", tag))
    trans = []
    for l in range(L1 - 1):
        D0 = pairwise_dists(H[:, l, :])
        D1 = pairwise_dists(H[:, l + 1, :])
        iu = np.triu_indices(n, k=1)
        d0 = D0[iu]
        d1 = D1[iu]
        med = float(np.median(d0))
        keep = d0 > 1e-9 * max(med, 1e-300)
        check(int(keep.sum()) > 10, f"too few valid pairs at layer {l}")
        r = d1[keep] / d0[keep]
        kappa = float(r.max() / r.min())
        # mismatched-pairing null: permute layer-(l+1) prompt indices
        kappas_null = []
        for _ in range(N_KAPPA_NULL):
            p = rng.permutation(n)
            D1n = pairwise_dists(H[p, l + 1, :])
            d1n = D1n[iu][keep]
            rn = d1n / d0[keep]
            kappas_null.append(float(rn.max() / rn.min()))
        trans.append({
            "transition": l,
            "kappa": kappa,
            "max_expansion": float(r.max()),
            "max_contraction": float(r.min()),
            "n_pairs": int(keep.sum()),
            "null_mismatched_kappa_mean": float(np.mean(kappas_null)),
            "null_mismatched_kappa_max": float(np.max(kappas_null)),
            "kappa_over_null": kappa / float(np.mean(kappas_null)),
        })
    kappas = np.array([t["kappa"] for t in trans])
    summary = {
        "mean_kappa": float(kappas.mean()),
        "max_kappa": float(kappas.max()),
        "argmax_kappa_transition": int(np.argmax(kappas)),
        "mean_kappa_over_null": float(np.mean([t["kappa_over_null"]
                                               for t in trans])),
        "n_breakdown_transitions_kappa_gt_10":
            int(np.sum(kappas > 10.0)),
    }
    return {"summary": summary, "transitions": trans}


def pair_drift_spearman(HA, HB, kappa_trans, tag):
    """Spearman(kappa_l, relative drift at layer l+1) + permutation null."""
    n, L1, d = HA.shape
    rng = rng_for(("p3drift", tag))
    drift = []
    for l in range(L1):
        num = float(np.mean(np.sum((HB[:, l, :] - HA[:, l, :]) ** 2, axis=1)))
        den = float(np.mean(np.sum(HA[:, l, :] ** 2, axis=1)))
        drift.append(num / max(den, 1e-300))
    drift = np.array(drift)
    kap = np.array([t["kappa"] for t in kappa_trans], dtype=np.float64)
    check(len(kap) == L1 - 1, "kappa/drift length mismatch")
    d_aligned = drift[1:]  # drift at layer l+1 vs transition l
    rho = spearman(kap, d_aligned)
    nulls = []
    for _ in range(N_PERM_NULL):
        nulls.append(spearman(kap, d_aligned[rng.permutation(len(d_aligned))]))
    nulls = np.array(nulls)
    p_one_sided = (1.0 + float(np.sum(nulls >= rho))) / (1.0 + len(nulls))
    # depth-confound control: partial Spearman residualizing transition index
    depth = np.arange(len(kap), dtype=np.float64)

    def resid(v, z):
        zc = z - z.mean()
        vc = v - v.mean()
        beta = float(vc @ zc) / max(float(zc @ zc), 1e-300)
        return vc - beta * zc

    def partial_spearman(x, y, z):
        rx = _avg_ranks(x)
        ry = _avg_ranks(y)
        rz = _avg_ranks(z)
        ex = resid(rx, rz)
        ey = resid(ry, rz)
        den = math.sqrt(float(ex @ ex) * float(ey @ ey))
        return float(ex @ ey) / den if den > 0 else 0.0

    rho_partial = partial_spearman(kap, d_aligned, depth)
    nulls_p = []
    for _ in range(N_PERM_NULL):
        nulls_p.append(partial_spearman(
            kap, d_aligned[rng.permutation(len(d_aligned))], depth))
    nulls_p = np.array(nulls_p)
    p_partial = (1.0 + float(np.sum(nulls_p >= rho_partial))) / (1.0 + len(nulls_p))
    return {
        "spearman_kappa_vs_drift": rho,
        "partial_spearman_controlling_depth": rho_partial,
        "partial_null_mean": float(nulls_p.mean()),
        "partial_null_p95": float(np.quantile(nulls_p, 0.95)),
        "partial_empirical_p_one_sided": p_partial,
        "null_mean": float(nulls.mean()),
        "null_std": float(nulls.std()),
        "null_p95": float(np.quantile(nulls, 0.95)),
        "empirical_p_one_sided": p_one_sided,
        "drift_per_layer": [float(x) for x in drift],
        "kappa_per_transition": [float(x) for x in kap],
    }


# ---------------------------------------------------------------------------
# Probe 4 — HasFullNorm radial/angular + dyadic SV filtration entropy
# ---------------------------------------------------------------------------
def dyadic_entropy(A):
    """Dyadic singular-value filtration entropy of matrix A (FP64)."""
    sv = np.linalg.svd(A, compute_uv=False)
    sv = sv[sv > 0]
    check(len(sv) > 0, "empty singular spectrum")
    e = sv ** 2
    total = float(e.sum())
    bins = np.floor(np.log2(sv)).astype(np.int64)
    prof = {}
    for k in np.unique(bins):
        prof[int(k)] = float(e[bins == k].sum() / total)
    ps = np.array(list(prof.values()))
    ent = float(-np.sum(ps * np.log(ps)))
    return ent, prof, sv


def probe4_holosphere(H, tag):
    """H: (N, L+1, d). Radial/angular split + dyadic entropy per transition."""
    n, L1, d = H.shape
    rng = rng_for(("p4", tag))
    trans = []
    invariance_max_diff = 0.0
    for l in range(L1 - 1):
        h0 = H[:, l, :]
        h1 = H[:, l + 1, :]
        Dh = h1 - h0
        norms = np.linalg.norm(h0, axis=1)
        check(float(norms.min()) > 0, f"zero-norm hidden state at layer {l}")
        u = h0 / norms[:, None]
        rad_coeff = np.sum(Dh * u, axis=1)
        rad_energy = float(np.sum(rad_coeff ** 2))
        tot_energy = float(np.sum(Dh ** 2))
        check(tot_energy > 0, f"zero residual update at layer {l}")
        rho_radial = rad_energy / tot_energy
        ent, prof, sv = dyadic_entropy(Dh)
        # null a: column-shuffle (preserves column marginals, kills joint structure)
        Dcs = Dh.copy()
        for c in range(Dcs.shape[1]):
            Dcs[:, c] = Dcs[rng.permutation(n), c]
        ent_cs, _, _ = dyadic_entropy(Dcs)
        # null b: matched-Frobenius Gaussian
        G = rng.standard_normal(Dh.shape)
        G *= math.sqrt(tot_energy / float(np.sum(G ** 2)))
        ent_g, _, _ = dyadic_entropy(G)
        # exactness proof: left-orthogonal invariance of singular values
        Ql = random_orthogonal(n, rng)
        ent_inv, _, sv_inv = dyadic_entropy(Ql @ Dh)
        invariance_max_diff = max(invariance_max_diff,
                                  abs(ent_inv - ent),
                                  float(np.max(np.abs(sv_inv - sv))))
        trans.append({
            "transition": l,
            "radial_energy_fraction": rho_radial,
            "angular_energy_fraction": 1.0 - rho_radial,
            "rel_update_norm": float(np.mean(np.linalg.norm(Dh, axis=1)) /
                                     np.mean(norms)),
            "dyadic_entropy_nats": ent,
            "dyadic_n_bins": len(prof),
            "dyadic_profile": {str(k): v for k, v in sorted(prof.items())},
            "top_singular_value": float(sv[0]),
            "null_colshuffle_entropy": ent_cs,
            "null_gaussian_entropy": ent_g,
        })
    rho_arr = np.array([t["radial_energy_fraction"] for t in trans])
    ent_arr = np.array([t["dyadic_entropy_nats"] for t in trans])
    summary = {
        "mean_radial_fraction": float(rho_arr.mean()),
        "max_radial_fraction": float(rho_arr.max()),
        "argmax_radial_transition": int(np.argmax(rho_arr)),
        "mean_dyadic_entropy": float(ent_arr.mean()),
        "mean_null_colshuffle_entropy": float(np.mean(
            [t["null_colshuffle_entropy"] for t in trans])),
        "mean_null_gaussian_entropy": float(np.mean(
            [t["null_gaussian_entropy"] for t in trans])),
        "sv_invariance_max_abs_diff": invariance_max_diff,
        "n_transitions_radial_gt_angular":
            int(np.sum(rho_arr > 0.5)),
    }
    return {"summary": summary, "transitions": trans}


# ---------------------------------------------------------------------------
# Orchestration
# ---------------------------------------------------------------------------
def run_model(name, path, trust_remote, texts):
    t0 = time.time()
    tok, mdl = load_model(path, trust_remote)
    hidden, margins, tokinfo, obs = extract_states(tok, mdl, texts)
    n_layers = hidden.shape[1] - 1
    del mdl
    import gc
    gc.collect()
    return {
        "name": name,
        "path": path,
        "n_layers": n_layers,
        "hidden_size": int(hidden.shape[2]),
        "hidden": hidden,
        "margins": margins,
        "token_info": tokinfo,
        "observations": obs,
        "load_extract_seconds": round(time.time() - t0, 2),
    }


def main():
    t_start = time.time()
    torch.set_num_threads(max(1, min(8, os.cpu_count() or 1)))
    torch.manual_seed(SEED)
    np.random.seed(SEED)
    warnings.filterwarnings("error")  # R4: surface any warning as an error

    bat = build_battery()
    texts = [e["text"] for e in bat]
    targets = np.array([e["target"] for e in bat], dtype=np.float64)

    models = {}
    specs = [
        ("qwen15_base", snapshot_path("Qwen/Qwen2.5-1.5B"), False),
        ("qwen15_instruct", snapshot_path("Qwen/Qwen2.5-1.5B-Instruct"), False),
        ("qwen05_base", snapshot_path("Qwen/Qwen2.5-0.5B"), False),
        ("qwen05_siliquant", SILIQ_05, True),
    ]
    for name, path, trc in specs:
        check(os.path.isdir(path), f"missing local model dir: {path}")
        rec = run_model(name, path, trc, texts)
        models[name] = rec
        print(f"[extract] {name}: layers={rec['n_layers']} "
              f"d={rec['hidden_size']} {rec['load_extract_seconds']}s",
              flush=True)

    results = {
        "meta": {
            "track": "LPI-206-T3",
            "seed": SEED,
            "torch_version": torch.__version__,
            "numpy_version": np.__version__,
            "python": sys.version.split()[0],
            "debug_flag": bool(__debug__),
            "battery": bat,
            "battery_targets": [int(t) for t in targets],
            "k_subspace": K_SUBSPACE,
            "rank_list": RANK_LIST,
            "n_perm_null": N_PERM_NULL,
            "device": "cpu",
            "offline": True,
        },
        "models": {},
        "pairs": {},
    }

    # ---- per-model probes (2, 3, 4) ----------------------------------------
    for name, rec in models.items():
        H = rec["hidden"]
        b = rec["margins"]
        p2 = probe2_muat(H, b, name)
        p3 = probe3_kappa(H, name)
        p4 = probe4_holosphere(H, name)
        # behavioral sign accuracy vs ground-truth targets
        sign_acc = float(np.mean(np.sign(b) == targets))
        p2["summary"]["behavioral_sign_accuracy_vs_ground_truth"] = sign_acc
        results["models"][name] = {
            "path": rec["path"],
            "observations": rec["observations"],
            "n_layers": rec["n_layers"],
            "hidden_size": rec["hidden_size"],
            "margins": [float(x) for x in b],
            "load_extract_seconds": rec["load_extract_seconds"],
            "probe2_muat": p2,
            "probe3_kappa": p3,
            "probe4_holosphere": p4,
        }
        print(f"[probes] {name}: P2 meanR2={p2['summary']['mean_R2_rep']:.4f} "
              f"P3 maxK={p3['summary']['max_kappa']:.3f} "
              f"P4 meanRadial={p4['summary']['mean_radial_fraction']:.4f}",
              flush=True)

    # ---- pair-level probes (1 + drift concentration) ------------------------
    pair_specs = [
        ("base_vs_instruct", "qwen15_base", "qwen15_instruct"),
        ("fp16_vs_siliquant", "qwen05_base", "qwen05_siliquant"),
    ]
    for pname, na, nb in pair_specs:
        A, B = models[na], models[nb]
        check(A["hidden"].shape == B["hidden"].shape,
              f"pair {pname} hidden shape mismatch "
              f"{A['hidden'].shape} vs {B['hidden'].shape}")
        p1 = probe1_chirality(A["hidden"], B["hidden"], pname)
        drift = pair_drift_spearman(
            A["hidden"], B["hidden"],
            results["models"][na]["probe3_kappa"]["transitions"], pname)
        results["pairs"][pname] = {
            "model_a": na,
            "model_b": nb,
            "probe1_chirality": p1,
            "probe3_drift_concentration": drift,
        }
        s1 = p1["summary"]
        print(f"[pair] {pname}: P1 reflLayers={s1['n_reflection_layers_sign_neg']}"
              f"/{s1['n_layers']} blindspot={s1['n_gram_blindspot_layers_cka_gt_095_and_sign_neg']}"
              f" meanCKA={s1['mean_cka_full']:.4f} "
              f"driftRho={drift['spearman_kappa_vs_drift']:.3f} "
              f"(p={drift['empirical_p_one_sided']:.4f})", flush=True)

    results["meta"]["total_seconds"] = round(time.time() - t_start, 2)
    with open(RESULTS_PATH, "w") as f:
        json.dump(results, f, indent=1)
    print(f"[done] wrote {RESULTS_PATH} in {results['meta']['total_seconds']}s",
          flush=True)

    # ---- compact console summary -------------------------------------------
    print("\n=== T3 SUMMARY ===")
    for pname, pd in results["pairs"].items():
        s1 = pd["probe1_chirality"]["summary"]
        dr = pd["probe3_drift_concentration"]
        print(f"{pname}: reflection-layers {s1['n_reflection_layers_sign_neg']}/"
              f"{s1['n_layers']}, CKA>0.95&refl "
              f"{s1['n_gram_blindspot_layers_cka_gt_095_and_sign_neg']}, "
              f"null-perm refl rate {s1['null_perm_reflection_rate']:.3f}, "
              f"CKA blindspot max|diff| "
              f"{s1['cka_blindspot_max_abs_diff_under_random_Ok']:.2e}, "
              f"injected-refl detection "
              f"{s1['injected_reflection_detection_rate']:.3f}, "
              f"drift rho {dr['spearman_kappa_vs_drift']:.3f} "
              f"p={dr['empirical_p_one_sided']:.4f}")
    for name, md in results["models"].items():
        s2 = md["probe2_muat"]["summary"]
        s3 = md["probe3_kappa"]["summary"]
        s4 = md["probe4_holosphere"]["summary"]
        print(f"{name}: P2 Eobs={s2['mean_E_obs']:.4f} Erep={s2['mean_E_rep']:.4f} "
              f"R2={s2['mean_R2_rep']:.4f} nullR2={s2['mean_null_scrambled_target_R2']:.4f} "
              f"signAcc={s2['behavioral_sign_accuracy_vs_ground_truth']:.3f} | "
              f"P3 maxK={s3['max_kappa']:.2f}@T{s3['argmax_kappa_transition']} "
              f"K/null={s3['mean_kappa_over_null']:.3f} | "
              f"P4 radial={s4['mean_radial_fraction']:.4f} "
              f"ent={s4['mean_dyadic_entropy']:.3f} "
              f"nullEnt={s4['mean_null_colshuffle_entropy']:.3f} "
              f"invDiff={s4['sv_invariance_max_abs_diff']:.2e}")


if __name__ == "__main__":
    main()
