#!/usr/bin/env python3
"""M2b-v2 aletheia-vacuity-radar train + honest 4-model ablation + INT8 + kill gates.

Track S254 / EXP-Q122 Stage M2b-v2. Strict CPU-only (CUDA_VISIBLE_DEVICES=""),
torch via $HOME/.venvs/aletheia-gpu/bin/python3 -I -B, peak RAM < 2.0 GiB,
WEIGHTS=0 inside expedition/ (all binaries under $HOME/hf-releases/...).
Zero bare asserts (fail-closed check()), O_NOFOLLOW safe reads, zero raw home
paths in emitted artifacts. Fits ALL vocabularies/scalers strictly on train.

v2 fixes the M2-v1 Law-3 defects: (1) EVERY slice metric is computed from an
explicit example_id-aligned (y_true, y_pred, p_vacuous) dict — never positional
indexing across row sets; (2) real_audit_catch is stratified ~60/20/20 across
train/val/test by the v2 corpus builder, so the audit slice is scored on the
held-out TEST split. Exports test_predictions_aligned.jsonl (B0/B1/B2 + 3 M2
seeds + INT8) for independent <=1e-4 re-derivation in test_vacuity_radar.py.

Models: B0_regex (deterministic null), B1_tfidf_linear (char3-5 + code-token1-2
TF-IDF + L2 multinomial logistic), B2_struct_mlp (<300K structural AST MLP),
M2_vacuity_radar (hybrid multi-scale dilated-CNN + structural line-span encoder,
3 seeds). KG-1..KG-3 adjudicated honestly; shuffled-label null, INT8 parity,
latency, abstention calibration on val.
"""
from __future__ import annotations

import hashlib
import io
import json
import os
import random
import sys
import time
from collections import Counter

os.environ["CUDA_VISIBLE_DEVICES"] = ""
os.environ["OMP_NUM_THREADS"] = "8"
os.environ["MKL_NUM_THREADS"] = "8"
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))

import numpy as np
import torch
import torch.nn as nn
import torch.nn.functional as F
from scipy import sparse
from scipy.optimize import minimize

import vacuity_features as vf
import vacuity_model as vm
import build_vacuity_corpus as bvc

torch.set_num_threads(8)
SEEDS = (42, 137, 2026)
BATCH_SIZE = 64
EPOCHS = 15
LR_MAX, LR_MIN = 1e-2, 2e-3
EARLY_STOP_PATIENCE = 4
CLASSES = vm.CLASSES
CIDX = vm.CLASS_TO_IDX
N_CLASSES = vm.N_CLASSES
SUSPECT_FEATURES = ("tautology_eq", "reflection_call", "float_in_exact_ctx",
                    "empty_all", "silent_skip", "self_throw", "hardcoded_pass",
                    "isinstance_int", "io_open", "metric_leak", "bare_assert_eq",
                    "nonstrict_bool", "lean_sorry", "lean_axiom", "lean_implemented_by",
                    "lean_meta", "lean_set_option_debug", "lean_partial_def",
                    "lean_import_noninit", "dead_oracle_tautology", "alias_def_builtin")
SUSPECT_IDX = [vf.FI[f] for f in SUSPECT_FEATURES]


def check(cond: bool, msg: str) -> None:
    if not cond:
        raise RuntimeError(msg)


def model_dir() -> str:
    return os.path.join(os.path.expanduser("~"), "hf-releases", "aletheia-micromodels",
                        "m2-vacuity-radar")


def safe_read_bytes(path: str, cap: int = 64_000_000) -> bytes:
    fd = os.open(path, os.O_RDONLY | getattr(os, "O_NOFOLLOW", 0))
    with os.fdopen(fd, "rb") as fh:
        raw = fh.read(cap + 1)
    check(len(raw) <= cap, f"file too large: {path}")
    return raw


def dataset_manifest() -> dict:
    path = os.path.join(os.path.dirname(os.path.abspath(__file__)), "dataset_manifest.json")
    return json.loads(safe_read_bytes(path, cap=4_000_000).decode("utf-8"))


def load_corpus() -> list:
    man = dataset_manifest()
    check(man["schema_version"] == bvc.SCHEMA_VERSION, "corpus manifest schema mismatch")
    path = os.path.join(model_dir(), "data", "vacuity_corpus_v2.jsonl")
    raw = safe_read_bytes(path)
    check(hashlib.sha256(raw).hexdigest() == man["corpus_sha256"], "corpus sha256 mismatch")
    rows = [json.loads(ln) for ln in raw.decode("utf-8").splitlines() if ln.strip()]
    check(len(rows) == man["n_total"], f"expected {man['n_total']} examples, got {len(rows)}")
    return rows


def verify_no_leakage(rows: list) -> dict:
    man = dataset_manifest()
    by_split = {s: [r for r in rows if r["split"] == s] for s in bvc.SPLITS}
    counts = {s: len(v) for s, v in by_split.items()}
    check(counts == man["split_counts"], f"split counts wrong: {counts}")
    tg = {s: {r["track_group"] for r in v} for s, v in by_split.items()}
    sf = {s: {r["source_file"] for r in v} for s, v in by_split.items()}
    ct = {s: {hashlib.sha256(r["snippet"].encode("utf-8")).hexdigest() for r in v}
          for s, v in by_split.items()}
    for a in tg:
        for b in tg:
            if a < b:
                check(not (tg[a] & tg[b]), f"track_group leakage {a}/{b}: {tg[a] & tg[b]}")
                check(not (sf[a] & sf[b]), f"source_file leakage {a}/{b}")
                check(not (ct[a] & ct[b]), f"snippet content leakage {a}/{b}")
    n_groups = len({r["track_group"] for r in rows})
    check(n_groups == man["n_track_groups"], f"track group count mismatch: {n_groups}")
    labels = {r["label"] for r in rows}
    check(labels == set(CLASSES), f"label coverage mismatch: {labels ^ set(CLASSES)}")
    catch = {s: sum(1 for r in v if r["origin"] == "real_audit_catch") for s, v in by_split.items()}
    check(catch == man["real_audit_catch_split_counts"], f"real-catch split counts wrong: {catch}")
    for s in bvc.SPLITS:
        check(catch[s] >= 10, f"real_audit_catch scarce in {s}: {catch[s]}")
    for r in rows:
        check("/home/" not in r["snippet"], f"raw home path in {r['id']}")
    return {"counts": counts, "n_track_groups": n_groups,
            "train_groups": len(tg["train"]), "val_groups": len(tg["val"]),
            "test_groups": len(tg["test"]), "real_audit_catch_split_counts": catch}


# --- metrics ---------------------------------------------------------------

def macro_f1(y_true, y_pred) -> float:
    f1s = []
    for c in range(N_CLASSES):
        tp = int(np.sum((y_true == c) & (y_pred == c)))
        fp = int(np.sum((y_true != c) & (y_pred == c)))
        fn = int(np.sum((y_true == c) & (y_pred != c)))
        p = tp / (tp + fp) if (tp + fp) else 0.0
        r = tp / (tp + fn) if (tp + fn) else 0.0
        f1s.append(2 * p * r / (p + r) if (p + r) else 0.0)
    return float(np.mean(f1s))


def _auroc_binary(scores, pos) -> float:
    pos = np.asarray(pos, dtype=bool)
    n_pos = int(pos.sum())
    n_neg = int((~pos).sum())
    if n_pos == 0 or n_neg == 0:
        return 0.5
    order = np.argsort(scores, kind="mergesort")
    ranks = np.empty(len(scores), dtype=np.float64)
    s = np.asarray(scores)[order]
    i = 0
    r = 1
    while i < len(s):
        j = i
        while j + 1 < len(s) and s[j + 1] == s[i]:
            j += 1
        avg = (r + (r + (j - i))) / 2.0
        ranks[order[i:j + 1]] = avg
        r += (j - i + 1)
        i = j + 1
    sum_pos = ranks[pos].sum()
    return float((sum_pos - n_pos * (n_pos + 1) / 2.0) / (n_pos * n_neg))


def macro_auroc(y_true, probs) -> float:
    aucs = []
    for c in range(N_CLASSES):
        pos = (y_true == c)
        if pos.sum() == 0 or (~pos).sum() == 0:
            continue
        aucs.append(_auroc_binary(probs[:, c], pos))
    return float(np.mean(aucs)) if aucs else 0.5


def aligned_map(rows, res) -> dict:
    """Explicit example_id -> (y_true, y_pred, probs, p_vacuous, line_scores) map.
    Law-3 alignment fix: EVERY slice metric is derived from this dict, never from
    positional indexing of one row set against another row set's predictions."""
    n = len(rows)
    check(len(res["pred"]) == n and len(res["probs"]) == n and len(res["line_scores"]) == n,
          f"prediction/row count mismatch: {len(res['pred'])}/{len(res['probs'])}/"
          f"{len(res['line_scores'])} vs {n} rows")
    out = {}
    for i, r in enumerate(rows):
        check(r["id"] not in out, f"duplicate example id {r['id']}")
        probs = [float(x) for x in res["probs"][i]]
        out[r["id"]] = {"id": r["id"], "origin": r["origin"], "label": r["label"],
                        "track_group": r["track_group"], "spans": r["spans"],
                        "y_true": CIDX[r["label"]], "y_pred": int(res["pred"][i]),
                        "probs": probs, "p_vacuous": float(1.0 - probs[0]),
                        "line_scores": [float(x) for x in res["line_scores"][i]]}
    return out


def _det_counts(recs) -> tuple:
    tp = fp = fn = 0
    for a in recs:
        det = a["y_pred"] != CIDX["CLEAN"]
        act = a["y_true"] != CIDX["CLEAN"]
        tp += int(det and act)
        fp += int(det and not act)
        fn += int(not det and act)
    return tp, fp, fn


def _prf(tp, fp, fn) -> dict:
    p = tp / (tp + fp) if (tp + fp) else 0.0
    r = tp / (tp + fn) if (tp + fn) else 0.0
    f1 = 2 * p * r / (p + r) if (p + r) else 0.0
    return {"precision": p, "recall": r, "f1": f1, "tp": tp, "fp": fp, "fn": fn}


def slice_stats_al(recs, origin) -> dict:
    sub = [a for a in recs if a["origin"] == origin and a["label"] != "CLEAN"]
    if not sub:
        return {"n": 0, "recall": None}
    det = sum(1 for a in sub if a["y_pred"] != CIDX["CLEAN"])
    return {"n": len(sub), "recall": det / len(sub)}


def slice_f1_al(recs, origin) -> dict:
    """Detection F1 on the slice's positives + real_clean negatives (FPR-aware)."""
    sub = [a for a in recs if (a["origin"] == origin and a["label"] != "CLEAN")
           or a["origin"] == "real_clean"]
    return _prf(*_det_counts(sub))


def real_clean_fpr_al(recs) -> dict:
    sub = [a for a in recs if a["origin"] == "real_clean"]
    fp = sum(1 for a in sub if a["y_pred"] != CIDX["CLEAN"])
    return {"n": len(sub), "fp": fp, "fpr": fp / len(sub) if sub else None}


def line_top3_al(recs) -> dict:
    pos = [a for a in recs if a["label"] != "CLEAN"]
    hits = 0
    for a in pos:
        scores = np.asarray(a["line_scores"], dtype=np.float64)
        if scores.size == 0:
            continue
        top = np.argsort(-scores, kind="mergesort")[:3] + 1
        if any(int(t) >= sp["start_line"] and int(t) <= sp["end_line"]
               for t in top for sp in a["spans"]):
            hits += 1
    return {"n_pos": len(pos), "hit_rate": hits / len(pos) if pos else 0.0, "hits": hits}


# --- B0 regex null ---------------------------------------------------------

def b0_predict(rows) -> dict:
    priority = list(bvc.CLASSES)
    pred, probs, lscores = [], [], []
    for r in rows:
        hits = bvc.naive_hits(r["snippet"])
        if hits:
            cls = next(c for c in priority if c in hits)
            ci = CIDX[cls]
            pv = np.full(N_CLASSES, 0.02 / (N_CLASSES - 1))
            pv[ci] = 0.98
        else:
            ci = CIDX["CLEAN"]
            pv = np.full(N_CLASSES, 0.02 / (N_CLASSES - 1))
            pv[ci] = 0.98
        pred.append(ci)
        probs.append(pv)
        lscores.append(vf.naive_line_hits(r["snippet"], bvc.NAIVE_PATTERNS))
    return {"pred": np.array(pred), "probs": np.array(probs), "line_scores": lscores}


# --- B1 TF-IDF + L2 multinomial logistic -----------------------------------

class Tfidf:
    def __init__(self, char_max=80000, word_max=30000, min_df=2):
        self.char_max = char_max
        self.word_max = word_max
        self.min_df = min_df
        self.char_vocab = {}
        self.word_vocab = {}

    def _grams(self, text):
        chars = Counter()
        words = Counter()
        low = text
        for n in (3, 4, 5):
            padded = " " + low + " "
            for i in range(len(padded) - n + 1):
                chars[padded[i:i + n]] += 1
        toks = vf.tokenize_line(low)
        for t in toks:
            words[t] += 1
        for a, b in zip(toks, toks[1:]):
            words[a + " " + b] += 1
        return chars, words

    def fit(self, texts):
        cc, wc = Counter(), Counter()
        for t in texts:
            c, w = self._grams(t)
            cc.update(c.keys())
            wc.update(w.keys())
        cv = [g for g, n in cc.most_common() if n >= self.min_df][:self.char_max]
        wv = [g for g, n in wc.most_common() if n >= self.min_df][:self.word_max]
        self.char_vocab = {g: i for i, g in enumerate(cv)}
        self.word_vocab = {g: i for i, g in enumerate(wv)}
        return self

    def transform(self, texts):
        nc, nw = len(self.char_vocab), len(self.word_vocab)
        rows, cols, vals = [], [], []
        for ri, t in enumerate(texts):
            c, w = self._grams(t)
            acc = {}
            for g, n in c.items():
                j = self.char_vocab.get(g)
                if j is not None:
                    acc[j] = acc.get(j, 0.0) + (1.0 + np.log(n))
            for g, n in w.items():
                j = self.word_vocab.get(g)
                if j is not None:
                    k = nc + j
                    acc[k] = acc.get(k, 0.0) + (1.0 + np.log(n))
            norm = np.sqrt(sum(v * v for v in acc.values())) or 1.0
            for j, v in acc.items():
                rows.append(ri)
                cols.append(j)
                vals.append(v / norm)
        return sparse.csr_matrix((vals, (rows, cols)), shape=(len(texts), nc + nw))


def b1_train(train_rows, val_rows):
    vec = Tfidf().fit([r["snippet"] for r in train_rows])
    Xtr = vec.transform([r["snippet"] for r in train_rows])
    ytr = np.array([CIDX[r["label"]] for r in train_rows])
    n, d = Xtr.shape
    Y = np.zeros((n, N_CLASSES))
    Y[np.arange(n), ytr] = 1.0
    freq = np.bincount(ytr, minlength=N_CLASSES).astype(np.float64)
    cw = (n / (N_CLASSES * np.maximum(freq, 1))) ** 0.5
    cw = cw / cw.mean()
    sw = cw[ytr]
    lam = 1e-4
    Xt = Xtr.tocsr()

    def loss_grad(Wflat):
        W = Wflat.reshape(d, N_CLASSES)
        logits = Xt @ W
        logits -= logits.max(axis=1, keepdims=True)
        e = np.exp(logits)
        P = e / e.sum(axis=1, keepdims=True)
        diff = (P - Y) * sw[:, None]
        loss = -np.sum(Y * sw[:, None] * np.log(P + 1e-12)) / n + 0.5 * lam * np.sum(W * W)
        G = Xt.T @ diff / n + lam * W
        return loss, G.ravel()

    W0 = np.zeros(d * N_CLASSES)
    res = minimize(loss_grad, W0, jac=True, method="L-BFGS-B",
                   options={"maxiter": 300, "ftol": 1e-9})
    W = res.x.reshape(d, N_CLASSES)
    return {"vec": vec, "W": W}


def b1_predict(model, rows):
    X = model["vec"].transform([r["snippet"] for r in rows])
    logits = X @ model["W"]
    logits -= logits.max(axis=1, keepdims=True)
    e = np.exp(logits)
    probs = e / e.sum(axis=1, keepdims=True)
    pred = probs.argmax(axis=1)
    all_lines, bounds = [], []
    for r in rows:
        lines = r["snippet"].splitlines() or [""]
        bounds.append((len(all_lines), len(lines)))
        all_lines.extend(lines)
    Xl = model["vec"].transform(all_lines)
    ll = Xl @ model["W"]
    ll -= ll.max(axis=1, keepdims=True)
    el = np.exp(ll)
    pl = el / el.sum(axis=1, keepdims=True)
    pv = 1.0 - pl[:, 0]
    lscores = [pv[a:a + k].tolist() for a, k in bounds]
    return {"pred": pred, "probs": probs, "line_scores": lscores}


# --- B2 structural MLP -----------------------------------------------------

class StructMLP(nn.Module):
    def __init__(self, dim):
        super().__init__()
        self.net = nn.Sequential(nn.Linear(dim, 384), nn.ReLU(), nn.Dropout(0.1),
                                 nn.Linear(384, 192), nn.ReLU(), nn.Dropout(0.1),
                                 nn.Linear(192, N_CLASSES))

    def forward(self, x):
        return self.net(x)


def b2_train(train_rows, val_rows, seed=42, feat=None):
    torch.manual_seed(seed)
    if feat is None:
        feat = build_feature_cache(train_rows + val_rows)
    Xtr = np.stack([feat[r["id"]][1] for r in train_rows])
    Xva = np.stack([feat[r["id"]][1] for r in val_rows])
    mu = Xtr.mean(axis=0)
    sd = Xtr.std(axis=0) + 1e-6
    Xtr = (Xtr - mu) / sd
    Xva = (Xva - mu) / sd
    ytr = np.array([CIDX[r["label"]] for r in train_rows])
    yva = np.array([CIDX[r["label"]] for r in val_rows])
    freq = np.bincount(ytr, minlength=N_CLASSES).astype(np.float64)
    cw = torch.tensor((len(ytr) / (N_CLASSES * np.maximum(freq, 1))) ** 0.5, dtype=torch.float32)
    cw = cw / cw.mean()
    model = StructMLP(Xtr.shape[1])
    opt = torch.optim.Adam(model.parameters(), lr=2e-3, weight_decay=1e-4)
    Xt = torch.from_numpy(Xtr)
    yt = torch.from_numpy(ytr)
    Xv = torch.from_numpy(Xva)
    best, best_state, patience = -1.0, None, 0
    for epoch in range(120):
        model.train()
        perm = torch.randperm(len(ytr))
        for i in range(0, len(ytr), 64):
            idx = perm[i:i + 64]
            opt.zero_grad()
            loss = F.cross_entropy(model(Xt[idx]), yt[idx], weight=cw)
            loss.backward()
            opt.step()
        model.eval()
        with torch.no_grad():
            pv = model(Xv).argmax(1).numpy()
        f1 = macro_f1(yva, pv)
        if f1 > best + 1e-4:
            best, best_state, patience = f1, {k: v.clone() for k, v in model.state_dict().items()}, 0
        else:
            patience += 1
            if patience >= 12:
                break
    model.load_state_dict(best_state)
    return {"model": model, "mu": mu, "sd": sd, "val_f1": best}


def b2_predict(model, rows, feat=None):
    if feat is None:
        feat = build_feature_cache(rows)
    X = np.stack([feat[r["id"]][1] for r in rows])
    X = (X - model["mu"]) / model["sd"]
    m = model["model"]
    m.eval()
    with torch.no_grad():
        probs = F.softmax(m(torch.from_numpy(X)), dim=1).numpy()
    pred = probs.argmax(axis=1)
    lscores = [feat[r["id"]][0][:, SUSPECT_IDX].max(axis=1).tolist() for r in rows]
    return {"pred": pred, "probs": probs, "line_scores": lscores}


# --- M2 hybrid -------------------------------------------------------------

def build_feature_cache(rows):
    """One structural-feature pass per example (id-keyed), shared by B2 and M2.
    Speed fix: vf.line_features / snippet_struct_vector are never recomputed."""
    feat = {}
    for r in rows:
        lf = vf.line_features(r["snippet"], r["language"])
        sv = vf.snippet_struct_vector(r["snippet"], r["language"], lf=lf)
        feat[r["id"]] = (lf, sv)
    return feat


def build_tensor_bundle(rows, vocab, feat):
    """Pre-tokenize & tensorize ALL rows ONCE into padded (N, L, T) tensors +
    (N, L, struct_dim) BEFORE any epoch loop. The epoch loop only indexes these
    tensors — no per-batch collate, re-encoding, or per-sample feature loops.
    Padding is masked exactly as in vm.collate, so results are unchanged."""
    n = len(rows)
    L = min(vm.MAX_LINES, max((len(r["snippet"].splitlines()) or 1) for r in rows))
    T = vm.MAX_TOKENS
    tok = np.zeros((n, L, T), dtype=np.int64)
    tlen = np.zeros((n, L), dtype=np.int64)
    tri = np.zeros((n, L, T), dtype=np.int64)
    trilen = np.zeros((n, L), dtype=np.int64)
    struct = np.zeros((n, L, vf.STRUCT_DIM), dtype=np.float32)
    nl = np.zeros(n, dtype=np.int64)
    line_tgt = np.zeros((n, L), dtype=np.float32)
    pos = {}
    for i, r in enumerate(rows):
        check(r["id"] not in pos, f"duplicate example id {r['id']}")
        pos[r["id"]] = i
        lines = r["snippet"].splitlines()[:vm.MAX_LINES] or [""]
        k = len(lines)
        nl[i] = k
        for j, line in enumerate(lines):
            tids, cids = vocab.encode_line(line)
            if not tids:
                tids = [0]
            tok[i, j, :len(tids)] = tids
            tlen[i, j] = len(tids)
            cids = cids[:T]
            tri[i, j, :len(cids)] = cids
            trilen[i, j] = max(len(cids), 1)
        lf = feat[r["id"]][0][:L]
        struct[i, :lf.shape[0]] = lf
        for sp in r["spans"]:
            a = max(0, sp["start_line"] - 1)
            b = min(k, sp["end_line"])
            line_tgt[i, a:b] = 1.0
    return {"tok": torch.from_numpy(tok), "tlen": torch.from_numpy(tlen),
            "tri": torch.from_numpy(tri), "trilen": torch.from_numpy(trilen),
            "struct": torch.from_numpy(struct), "n_lines": torch.from_numpy(nl),
            "line_tgt": torch.from_numpy(line_tgt), "pos": pos, "L": L}


def bundle_batch(bundle, idx):
    """Index pre-tensorized rows; trim the line dim to the batch's own max so
    padded-line compute is never wasted (length-bucketed batches stay short)."""
    lb = int(bundle["n_lines"][idx].max())
    out = {k: bundle[k][idx][:, :lb] for k in ("tok", "tlen", "tri", "trilen", "struct")}
    out["n_lines"] = bundle["n_lines"][idx]
    return out


def encs_from_bundle(bundle, rows):
    """Per-row encoding views sliced from the pre-tensorized bundle (no re-encode)."""
    out = []
    for r in rows:
        i = bundle["pos"][r["id"]]
        k = int(bundle["n_lines"][i])
        out.append({"tok": bundle["tok"][i, :k].numpy(), "tlen": bundle["tlen"][i, :k].numpy(),
                    "tri": bundle["tri"][i, :k].numpy(), "trilen": bundle["trilen"][i, :k].numpy(),
                    "struct": bundle["struct"][i, :k].numpy(), "n_lines": k})
    return out


def m2_train(train_rows, val_rows, seed, epochs=EPOCHS, shuffle_labels=False,
             bundle=None, vocab=None):
    torch.manual_seed(seed)
    np.random.seed(seed)
    random.seed(seed)
    if bundle is None:
        vocab = vm.Vocab().fit([r["snippet"] for r in train_rows])
        feat = build_feature_cache(train_rows + val_rows)
        bundle = build_tensor_bundle(train_rows + val_rows, vocab, feat)
    pos = bundle["pos"]
    itr = torch.tensor([pos[r["id"]] for r in train_rows], dtype=torch.long)
    iva = torch.tensor([pos[r["id"]] for r in val_rows], dtype=torch.long)
    ytr = np.array([CIDX[r["label"]] for r in train_rows])
    if shuffle_labels:
        rng = np.random.RandomState(seed)
        ytr = rng.permutation(ytr)
    yva = np.array([CIDX[r["label"]] for r in val_rows])
    yt_all = torch.from_numpy(ytr)
    freq = np.bincount(ytr, minlength=N_CLASSES).astype(np.float64)
    cw = torch.tensor((len(ytr) / (N_CLASSES * np.maximum(freq, 1))) ** 0.5, dtype=torch.float32)
    cw = cw / cw.mean()
    model = vm.VacuityRadar(len(vocab.token_itos), len(vocab.tri_itos))
    opt = torch.optim.Adam(model.parameters(), lr=LR_MAX, weight_decay=1e-4)
    n = len(train_rows)
    lengths = np.array([int(bundle["n_lines"][pos[r["id"]]]) for r in train_rows])
    pools = (np.where(lengths <= 32)[0], np.where(lengths > 32)[0])

    def epoch_batches():
        out = []
        for pool in pools:
            p = np.random.permutation(pool)
            out.extend(torch.from_numpy(p[i:i + BATCH_SIZE]) for i in range(0, len(p), BATCH_SIZE))
        return out

    def train_step(bidx):
        idx = itr[bidx]
        batch = bundle_batch(bundle, idx)
        lb = batch["tok"].shape[1]
        yt = yt_all[bidx]
        lt = bundle["line_tgt"][idx][:, :lb]
        opt.zero_grad()
        sl, ll = model(batch)
        loss_s = F.cross_entropy(sl, yt, weight=cw)
        mask = (torch.arange(ll.shape[1])[None, :] < batch["n_lines"][:, None]).float()
        loss_l = F.binary_cross_entropy_with_logits(ll, lt, reduction="none")
        loss_l = (loss_l * mask).sum() / mask.sum().clamp(min=1)
        (loss_s + 0.6 * loss_l).backward()
        opt.step()

    model.train()
    train_step(epoch_batches()[0])
    opt.zero_grad()
    best, best_state, patience = -1.0, None, 0
    epoch_secs = []
    for epoch in range(epochs):
        t0 = time.perf_counter()
        opt.param_groups[0]["lr"] = LR_MIN + 0.5 * (LR_MAX - LR_MIN) * (
            1.0 + float(np.cos(np.pi * epoch / max(epochs - 1, 1))))
        model.train()
        for bidx in epoch_batches():
            train_step(bidx)
        model.eval()
        with torch.no_grad():
            pv = []
            for i in range(0, len(iva), 256):
                sl, _ = model(bundle_batch(bundle, iva[i:i + 256]))
                pv.append(sl.argmax(1))
            pv = torch.cat(pv).numpy()
        f1 = macro_f1(yva, pv)
        epoch_secs.append(time.perf_counter() - t0)
        if epoch == 0:
            print(f"[speed] seed {seed} epoch 0: {epoch_secs[0]:.2f}s (budget <= 3s)", flush=True)
        print(f"[train] seed {seed} epoch {epoch}: val_f1={f1:.4f} "
              f"lr={opt.param_groups[0]['lr']:.2e} ({epoch_secs[-1]:.2f}s)", flush=True)
        if f1 > best + 1e-4:
            best, best_state, patience = f1, {k: v.clone() for k, v in model.state_dict().items()}, 0
        else:
            patience += 1
            if patience >= EARLY_STOP_PATIENCE:
                break
    model.load_state_dict(best_state)
    p50 = float(np.median(epoch_secs))
    check(p50 <= 3.0, f"epoch p50 too slow on CPU: {p50:.2f}s > 3s")
    return {"model": model, "vocab": vocab, "val_f1": best, "seed": seed,
            "params": vm.count_params(model), "epochs_run": epoch + 1,
            "epoch_sec_p50": p50}


def m2_predict_probs(model, vocab, rows, encs=None, batch_size=64):
    model.eval()
    if encs is None:
        encs = [vm.encode_snippet(r["snippet"], r["language"], vocab) for r in rows]
    out = []
    with torch.no_grad():
        for i in range(0, len(encs), batch_size):
            sl, _ = model(vm.collate(encs[i:i + batch_size]))
            out.append(F.softmax(sl, dim=1).numpy())
    return np.concatenate(out, axis=0) if out else np.zeros((0, N_CLASSES))


def m2_predict(trained, rows, batch_size=64, encs=None):
    model, vocab = trained["model"], trained["vocab"]
    model.eval()
    if encs is None:
        encs = [vm.encode_snippet(r["snippet"], r["language"], vocab) for r in rows]
    probs, pred, lscores = [], [], []
    with torch.no_grad():
        for i in range(0, len(encs), batch_size):
            batch = vm.collate(encs[i:i + batch_size])
            sl, ll = model(batch)
            p = F.softmax(sl, dim=1).numpy()
            probs.append(p)
            pred.extend(p.argmax(axis=1).tolist())
            nl = batch["n_lines"].numpy()
            pl = torch.sigmoid(ll).numpy()
            for j in range(len(nl)):
                lscores.append(pl[j, :int(nl[j])].tolist())
    return {"pred": np.array(pred), "probs": np.concatenate(probs, axis=0), "line_scores": lscores}


# --- evaluation ------------------------------------------------------------

def evaluate(name, rows, res) -> dict:
    """All metrics strictly from the id-aligned dict of THIS row set (v2)."""
    al = aligned_map(rows, res)
    recs = list(al.values())
    y = np.array([a["y_true"] for a in recs])
    pred = np.array([a["y_pred"] for a in recs])
    probs = np.array([a["probs"] for a in recs])
    overall = _prf(*_det_counts(recs))
    obf = slice_stats_al(recs, "ast_mutant_obfuscated")
    direct = slice_stats_al(recs, "ast_mutant_direct")
    audit = slice_stats_al(recs, "real_audit_catch")
    obf_f1 = slice_f1_al(recs, "ast_mutant_obfuscated")
    audit_f1 = slice_f1_al(recs, "real_audit_catch")
    clean = real_clean_fpr_al(recs)
    line = line_top3_al(recs)
    return {"model": name, "macro_f1": macro_f1(y, pred), "macro_auroc": macro_auroc(y, probs),
            "overall_precision": overall["precision"], "overall_recall": overall["recall"],
            "overall_det_f1": overall["f1"],
            "obfuscated_recall": obf["recall"], "obfuscated_n": obf["n"],
            "obfuscated_f1": obf_f1["f1"], "obfuscated_precision": obf_f1["precision"],
            "direct_recall": direct["recall"], "direct_n": direct["n"],
            "real_audit_catch_recall": audit["recall"], "real_audit_catch_n": audit["n"],
            "real_audit_catch_f1": audit_f1["f1"], "real_audit_catch_precision": audit_f1["precision"],
            "real_clean_fpr": clean["fpr"], "real_clean_n": clean["n"], "real_clean_fp": clean["fp"],
            "line_top3_hit": line["hit_rate"], "line_top3_hits": line["hits"],
            "line_top3_n_pos": line["n_pos"],
            "recall_definition": "vacuity detection (predicted class != CLEAN); id-aligned on this split",
            "slice_f1_definition": "detection F1 on slice positives + real_clean negatives"}


def calibrate_abstention(val_rows, probs):
    y = np.array([CIDX[r["label"]] for r in val_rows])
    pv = 1.0 - probs[:, 0]
    actual = y != CIDX["CLEAN"]
    best = None
    for t_clean in np.arange(0.05, 0.51, 0.05):
        clean_mask = pv <= t_clean
        clean_purity = float(np.mean(~actual[clean_mask])) if clean_mask.sum() else 1.0
        if clean_purity < 0.97:
            continue
        for t_susp in np.arange(0.50, 0.96, 0.05):
            susp_mask = pv >= t_susp
            susp_prec = float(np.mean(actual[susp_mask])) if susp_mask.sum() else 1.0
            if susp_prec < 0.85:
                continue
            uncertain = float(np.mean((pv > t_clean) & (pv < t_susp)))
            score = susp_prec + clean_purity - 0.3 * uncertain
            if best is None or score > best["score"]:
                best = {"t_clean": float(t_clean), "t_suspect": float(t_susp),
                        "clean_purity": clean_purity, "suspect_precision": susp_prec,
                        "uncertain_rate": uncertain, "score": score}
    if best is None:
        best = {"t_clean": 0.2, "t_suspect": 0.7, "clean_purity": None,
                "suspect_precision": None, "uncertain_rate": None, "score": None}
    return best


def abstention_verdicts(probs, cal):
    pv = 1.0 - probs[:, 0]
    conf = probs.max(axis=1)
    verdicts = []
    for i in range(len(pv)):
        if conf[i] < 0.40:
            verdicts.append("UNCERTAIN")
        elif pv[i] <= cal["t_clean"]:
            verdicts.append("CLEAN")
        elif pv[i] >= cal["t_suspect"]:
            verdicts.append("SUSPECT")
        else:
            verdicts.append("UNCERTAIN")
    return verdicts, pv


def benchmark_latency(trained, rows, n_rep=3, encs=None):
    model, vocab = trained["model"], trained["vocab"]
    model.eval()
    if encs is None:
        encs = [vm.encode_snippet(r["snippet"], r["language"], vocab) for r in rows]
    encs = [vm.collate([e]) for e in encs]
    for e in encs[:20]:
        model.predict(e)
    times = []
    with torch.no_grad():
        for _ in range(n_rep):
            for e in encs:
                t0 = time.perf_counter()
                model.predict(e)
                times.append((time.perf_counter() - t0) * 1000.0)
    times = np.array(times)
    return {"p50_ms": float(np.percentile(times, 50)), "p99_ms": float(np.percentile(times, 99)),
            "mean_ms": float(times.mean()), "n": len(times)}


def write_report(verdict: dict) -> None:
    here = os.path.dirname(os.path.abspath(__file__))
    tt = verdict["test_table"]
    order = ["B0_regex", "B1_tfidf_linear", "B2_struct_mlp", "M2_vacuity_radar"]

    def fmt(x, nd=3):
        return "n/a" if x is None else f"{x:.{nd}f}"

    lines = []
    lines.append("# Stage M2b-v2 — `aletheia-vacuity-radar` Train / Ablate / Quantize / Verify")
    lines.append("")
    lines.append("Track S254 / EXP-Q122 · CPU-only (`CUDA_VISIBLE_DEVICES=\"\"`) · "
                 "torch via `$HOME/.venvs/aletheia-gpu/bin/python3 -I -B` · "
                 f"peak RAM {verdict['peak_ram_gib']:.3f} GiB (< 2.0) · "
                 "WEIGHTS=0 in `expedition/` (binaries under `hf-releases/aletheia-micromodels/m2-vacuity-radar/` in the user home).")
    lines.append("")
    lines.append("## Data integrity (fail-closed)")
    di = verdict["data_integrity"]
    n_total = sum(di["counts"].values())
    lines.append(f"- {n_total:,} examples (corpus v2) · train/val/test = {di['counts']['train']}/{di['counts']['val']}/{di['counts']['test']} · "
                 f"{di['n_track_groups']} track groups (train {di['train_groups']} / val {di['val_groups']} / test {di['test_groups']}).")
    lines.append("- `track_group`, `source_file` AND snippet-content sets strictly disjoint across splits (zero leakage); "
                 "ALL vocabularies/scalers fit on **train ONLY** (verified by train-provenance checks in tests).")
    lines.append("- " + verdict["real_audit_catch_note"] + ".")
    lines.append("")
    ts = verdict["test_slice_counts"]
    lines.append(f"## Held-out test table ({ts['n_test']} snippets; {ts['n_pos']} positive, "
                 f"{ts['n_obfuscated']} obfuscated, {ts['n_direct']} direct, "
                 f"{ts['n_real_audit_catch']} real_audit_catch, {ts['n_real_clean']} real_clean)")
    lines.append("")
    lines.append("All slice metrics id-aligned on the held-out **test** split (Law-3 fix); "
                 "slice F1 = detection F1 on slice positives + real_clean negatives.")
    lines.append("")
    lines.append("| Model | overall det F1 | macro-F1 | macro-AUROC | obf recall | obf F1 | catch recall (test) | catch F1 (test) | real_clean FPR | line Top-3 | params |")
    lines.append("|---|---|---|---|---|---|---|---|---|---|---|")
    for name in order + ["M2_int8"]:
        r = tt[name]
        params = r.get("params")
        pstr = f"{params/1e6:.2f}M" if isinstance(params, (int, float)) and params >= 1e6 else (
            f"{params/1e3:.0f}K" if isinstance(params, (int, float)) else "—")
        lines.append(f"| `{name}` | {fmt(r['overall_det_f1'])} | {fmt(r['macro_f1'])} | {fmt(r['macro_auroc'])} | "
                     f"{fmt(r['obfuscated_recall'])} | {fmt(r['obfuscated_f1'])} | "
                     f"{fmt(r['real_audit_catch_recall'])} | {fmt(r['real_audit_catch_f1'])} | "
                     f"{fmt(r['real_clean_fpr'])} | {fmt(r['line_top3_hit'])} | {pstr} |")
    lines.append("")
    m2 = tt["M2_vacuity_radar"]
    lines.append(f"M2 mean ± std over seeds {list(SEEDS)}: macro-F1 {fmt(m2['macro_f1'])} ± {fmt(m2['macro_f1_std'])}, "
                 f"obf recall {fmt(m2['obfuscated_recall'])} ± {fmt(m2['obfuscated_recall_std'])}, "
                 f"obf F1 {fmt(m2['obfuscated_f1'])} ± {fmt(m2['obfuscated_f1_std'])}, "
                 f"line Top-3 {fmt(m2['line_top3_hit'])} ± {fmt(m2['line_top3_hit_std'])}.")
    lines.append("")
    lines.append("### Honest ablation notes")
    lines.append(f"- `B0_regex` reproduces the frozen keyword null on the v2 test slice: class-conditional obfuscated recall "
                 f"**{fmt(tt['B0_regex']['obfuscated_keyword_recall'],4)}** (matches `dataset_manifest.json` naive_regex_baseline_test). "
                 f"Its any-hit detection recall is {fmt(tt['B0_regex']['obfuscated_recall'])} "
                 "(false positives on surrounding clean code); precision is low. KG-1 lift is measured against the keyword null.")
    lines.append(f"- `B2_struct_mlp` is the strongest classical baseline (macro-F1 {fmt(tt['B2_struct_mlp']['macro_f1'])}, "
                 f"obf F1 {fmt(tt['B2_struct_mlp']['obfuscated_f1'])}): renaming-invariant structural AST features "
                 "(alias dataflow, identifier-equality, float-in-exact-Q, reflection, Lean escape headers) solve the templated obfuscation directly.")
    b1, b2 = tt["B1_tfidf_linear"], tt["B2_struct_mlp"]
    m2_wins_b1 = m2["macro_f1"] >= b1["macro_f1"] - 1e-9
    m2_wins_b2 = m2["macro_f1"] >= b2["macro_f1"] - 1e-9
    lines.append(f"- M2 vs B1: macro-F1 {'≥' if m2_wins_b1 else '<'} B1; obf F1 "
                 f"{'≥' if m2['obfuscated_f1'] >= b1['obfuscated_f1'] - 1e-9 else '<'} B1. "
                 f"M2 vs B2: macro-F1 {'≥' if m2_wins_b2 else '<'} B2 "
                 f"({fmt(m2['macro_f1'])} vs {fmt(b2['macro_f1'])}). "
                 + ("B2 matches/exceeds M2 on snippet macro-F1 — reported without hiding; M2 adds learned per-line span localization + abstention."
                    if not m2_wins_b2 else "M2 matches/exceeds B2 while adding learned line-span + abstention heads."))
    lines.append(f"- `real_audit_catch` (v2): genuine verified Lean escapes stratified ~60/20/20 across train/val/test "
                 f"({di['real_audit_catch_split_counts']['train']}/{di['real_audit_catch_split_counts']['val']}/"
                 f"{di['real_audit_catch_split_counts']['test']}); held-out **test** recall "
                 f"(B0 {fmt(tt['B0_regex']['real_audit_catch_recall'])}, B1 {fmt(b1['real_audit_catch_recall'])}, "
                 f"B2 {fmt(b2['real_audit_catch_recall'])}, M2 {fmt(m2['real_audit_catch_recall'])}). "
                 "v1's error-message-string contaminants and val-only concentration are removed.")
    lines.append("")
    ap = verdict["aligned_predictions"]
    lines.append("## Law-3 alignment (v2)")
    lines.append(f"- Every metric derives from explicit `example_id -> (y_true, y_pred, p_vacuous)` dicts; "
                 f"`{ap['file']}` exports {ap['n_rows']} aligned rows ({', '.join(ap['models'])}) "
                 f"for independent re-derivation within {ap['rederivation_tolerance']} in `test_vacuity_radar.py`.")
    lines.append(f"- aligned SHA-256: `{ap['sha256']}`")
    lines.append("")
    lines.append("## Kill gates")
    k1, k2, k3 = verdict["kg1"], verdict["kg2"], verdict["kg3"]
    lines.append(f"- **KG-1 (lift)**: {'PASS' if k1['PASS'] else 'FAIL'} · obf lift vs B0 = "
                 f"{fmt(k1['obfuscated_lift_vs_B0'])} (≥ +0.40) · obf recall ≥0.70 = {k1['obfuscated_recall_target_met']} · "
                 f"obf precision ≥0.85 = {k1['obfuscated_precision_target_met']} · macro-F1 ≥ B1 = {k1['macro_f1_beats_or_matches_B1']} · "
                 f"obf F1 ≥ B1 = {k1['obfuscated_f1_beats_or_matches_B1']} · line Top-3 ≥0.65 = {k1['line_top3_gate_met']}.")
    lines.append(f"- **KG-2 (footprint)**: {'PASS' if k2['PASS'] else 'FAIL'} · INT8 {k2['int8_mib']:.3f} MiB (≤20, target ≤10) · "
                 f"CPU p99 {k2['p99_ms']:.2f} ms (≤20, target ≤15) · INT8↔FP32 max_abs_err {k2['parity_max_abs_err']:.5f} (≤0.05) · "
                 f"label agreement {k2['parity_label_agreement']*100:.1f}% (≥98) · 0 GPU.")
    lines.append(f"- **KG-3 (verification/R5)**: {'PASS' if k3['PASS'] else 'FAIL'} · shuffled-label null macro-F1 "
                 f"{fmt(k3['shuffled_null_macro_f1'])} (<0.15, collapses) · fails KG-1 = {k3['shuffled_null_fails_kg1']} · "
                 "corrupted-SHA fail-closed + clean-vs-injected V01/V05/V10 live CLI smoke verified in `test_vacuity_radar.py`.")
    lines.append("")
    cal = verdict["abstention_calibration"]
    lines.append("## Abstention head (calibrated on val)")
    lines.append(f"- thresholds: CLEAN if p_vacuous ≤ {cal['t_clean']:.2f}; SUSPECT if ≥ {cal['t_suspect']:.2f}; else UNCERTAIN "
                 f"(also UNCERTAIN if max-prob < 0.40). val clean-purity {fmt(cal['clean_purity'])}, suspect-precision {fmt(cal['suspect_precision'])}.")
    lines.append(f"- test verdict distribution: {verdict['test_verdict_distribution']} · "
                 f"SUSPECT precision {fmt(verdict['test_suspect_precision'])} · false-CLEAN {verdict['test_false_clean']}.")
    lines.append("")
    sp = verdict["speed"]
    lines.append("## Speed engineering (v2 fast-vectorized)")
    lines.append(f"- ALL {sp['pretensorized_examples']:,} examples pre-tokenized & tensorized ONCE into padded "
                 f"`(N, max_lines, max_toks)` + `(N, max_lines, struct_dim)` tensors before the epoch loop; "
                 f"structural features cached per example (no per-sample loops in training).")
    lines.append(f"- `torch.set_num_threads({sp['torch_num_threads']})`, batch_size {sp['batch_size']}, "
                 f"epochs {sp['epochs']} (cosine LR {LR_MAX}→{LR_MIN}, early stop patience {sp['early_stop_patience']} on val macro-F1). "
                 f"Epoch p50: {sp['epoch_sec_p50_best_seed']:.2f}s (≤3s). "
                 f"B0+B1+B2 + 3 seeds train wall-clock **{sp['train_wall_sec']}s** "
                 f"({'<' if sp['train_wall_budget_met'] else '≥'} 150s budget).")
    lines.append("")
    lines.append("## Latency / size / SHA-256")
    li, lf = verdict["latency_int8"], verdict["latency_fp32"]
    lines.append(f"- INT8 CPU p50 {li['p50_ms']:.2f} ms / p99 {li['p99_ms']:.2f} ms · FP32 p50 {lf['p50_ms']:.2f} / p99 {lf['p99_ms']:.2f} ms.")
    mm = verdict["model_manifest"]
    lines.append(f"- INT8 checkpoint: {mm['int8_bytes']} bytes ({mm['int8_mib']:.3f} MiB), weight-only symmetric per-channel INT8.")
    lines.append(f"- INT8 SHA-256: `{mm['int8_sha256']}`")
    lines.append(f"- FP32 reference SHA-256: `{mm['fp32_sha256']}`")
    lines.append("")
    lines.append("## Verification commands")
    lines.append("```")
    lines.append("python3 -I -B test_vacuity_radar.py        # 3x -I parity (also -I -O -B, -I -B -W error)")
    lines.append("python3 -m aletheia audit-check <m2_dir> --scripts test_vacuity_radar.py --safety-scan")
    lines.append("python3 -I -B vacuity_infer.py --file <path> | --diff <git-diff> | --stdin")
    lines.append("```")
    lines.append("")
    lines.append("Advisory only: Tier-0 `aletheia audit-check` / `mutate` / `gate-v2` and Lean kernel checks remain the sole accept authority; the radar never vetoes or replaces them.")
    with open(os.path.join(here, "STAGE_M2_REPORT.md"), "w", encoding="utf-8") as fh:
        fh.write("\n".join(lines) + "\n")



def main() -> None:
    if "--report-only" in sys.argv:
        here = os.path.dirname(os.path.abspath(__file__))
        with open(os.path.join(here, "STAGE_M2_VERDICT.json"), "r", encoding="utf-8") as fh:
            write_report(json.load(fh))
        print("[report] STAGE_M2_REPORT.md written", flush=True)
        return
    import resource
    t_start = time.time()
    rows = load_corpus()
    leak = verify_no_leakage(rows)
    train_rows = [r for r in rows if r["split"] == "train"]
    val_rows = [r for r in rows if r["split"] == "val"]
    test_rows = [r for r in rows if r["split"] == "test"]
    print(f"[data] {leak}", flush=True)

    t_train0 = time.time()
    t0 = time.perf_counter()
    feat = build_feature_cache(rows)
    vocab = vm.Vocab().fit([r["snippet"] for r in train_rows])
    bundle = build_tensor_bundle(rows, vocab, feat)
    test_encs = encs_from_bundle(bundle, test_rows)
    val_encs = encs_from_bundle(bundle, val_rows)
    print(f"[speed] pre-tensorized {len(rows)} examples once "
          f"(L={bundle['L']}, T={vm.MAX_TOKENS}, struct_dim={vf.STRUCT_DIM}) "
          f"in {time.perf_counter() - t0:.2f}s", flush=True)

    results = {}
    b0_test = b0_predict(test_rows)
    results["B0_regex"] = evaluate("B0_regex", test_rows, b0_test)
    # B0 frozen keyword null: class-conditional recall (true-class pattern fires)
    # reproduces the builder manifest's naive_regex_baseline_test. Kept as
    # separate *_keyword_recall fields so EVERY headline slice metric in the
    # verdict re-derives exactly from the id-aligned prediction dict.
    def kw_recall(rows, origin):
        idx = [r for r in rows if r["origin"] == origin and r["label"] != "CLEAN"]
        if not idx:
            return None, 0
        return sum(1 for r in idx if r["label"] in bvc.naive_hits(r["snippet"])) / len(idx), len(idx)
    b0_obf_kw, _ = kw_recall(test_rows, "ast_mutant_obfuscated")
    b0_dir_kw, _ = kw_recall(test_rows, "ast_mutant_direct")
    b0_audit_kw, _ = kw_recall(test_rows, "real_audit_catch")
    results["B0_regex"]["obfuscated_keyword_recall"] = b0_obf_kw
    results["B0_regex"]["direct_keyword_recall"] = b0_dir_kw
    results["B0_regex"]["real_audit_catch_keyword_recall"] = b0_audit_kw
    results["B0_regex"]["keyword_recall_definition"] = (
        "class-conditional keyword (true-class pattern fires); reproduces dataset_manifest naive_regex_baseline_test")
    print("[B0]", json.dumps(results["B0_regex"]), flush=True)

    b1 = b1_train(train_rows, val_rows)
    b1_test = b1_predict(b1, test_rows)
    results["B1_tfidf_linear"] = evaluate("B1_tfidf_linear", test_rows, b1_test)
    print("[B1]", json.dumps(results["B1_tfidf_linear"]), flush=True)

    b2 = b2_train(train_rows, val_rows, feat=feat)
    b2_test = b2_predict(b2, test_rows, feat=feat)
    results["B2_struct_mlp"] = evaluate("B2_struct_mlp", test_rows, b2_test)
    results["B2_struct_mlp"]["params"] = vm.count_params(b2["model"])
    print("[B2]", json.dumps(results["B2_struct_mlp"]), flush=True)

    m2_runs = []
    for seed in SEEDS:
        trained = m2_train(train_rows, val_rows, seed, bundle=bundle, vocab=vocab)
        res_test = m2_predict(trained, test_rows, encs=test_encs)
        res_val = m2_predict(trained, val_rows, encs=val_encs)
        ev = evaluate(f"M2_seed{seed}", test_rows, res_test)
        ev["params"] = trained["params"]
        ev["seed"] = seed
        ev["epochs_run"] = trained["epochs_run"]
        m2_runs.append({"trained": trained, "test": res_test, "val": res_val, "eval": ev})
        print(f"[M2 seed {seed}]", json.dumps(ev), flush=True)
    train_wall_sec = round(time.time() - t_train0, 1)
    print(f"[speed] B0+B1+B2 + 3 M2 seeds train wall-clock: {train_wall_sec}s "
          f"(budget < 150s)", flush=True)

    def mean_std(key):
        vals = [r["eval"][key] for r in m2_runs if r["eval"][key] is not None]
        return (float(np.mean(vals)), float(np.std(vals))) if vals else (None, None)

    m2_mean = {"model": "M2_vacuity_radar"}
    for k in ("macro_f1", "macro_auroc", "overall_precision", "overall_recall", "overall_det_f1",
              "obfuscated_recall", "obfuscated_f1", "obfuscated_precision", "direct_recall",
              "real_audit_catch_recall", "real_audit_catch_f1", "real_clean_fpr", "line_top3_hit"):
        m, s = mean_std(k)
        m2_mean[k] = m
        m2_mean[k + "_std"] = s
    m2_mean["params"] = m2_runs[0]["eval"]["params"]
    results["M2_vacuity_radar"] = m2_mean

    best_run = max(m2_runs, key=lambda r: r["eval"]["macro_f1"])
    best = best_run["trained"]
    best_test = best_run["test"]
    best_val = best_run["val"]

    cal = calibrate_abstention(val_rows, best_val["probs"])
    verdicts, pv_test = abstention_verdicts(best_test["probs"], cal)
    ytest = np.array([CIDX[r["label"]] for r in test_rows])
    susp_prec = float(np.mean(ytest[[i for i, v in enumerate(verdicts) if v == "SUSPECT"]] != CIDX["CLEAN"])) \
        if "SUSPECT" in verdicts else None
    clean_false = sum(1 for i, v in enumerate(verdicts) if v == "CLEAN" and ytest[i] != CIDX["CLEAN"])
    verdict_dist = dict(Counter(verdicts))

    fp32_state = {k: v.detach().clone() for k, v in best["model"].state_dict().items()}
    qstate = vm.quantize_state(fp32_state)
    dq = vm.dequantize_state(qstate)
    qmodel = vm.VacuityRadar(len(best["vocab"].token_itos), len(best["vocab"].tri_itos))
    qmodel.load_state_dict(dq)
    q_test = m2_predict({"model": qmodel, "vocab": best["vocab"]}, test_rows, encs=test_encs)
    max_abs_err = float(np.abs(best_test["probs"] - q_test["probs"]).max())
    label_agree = float(np.mean(best_test["pred"] == q_test["pred"]))
    parity = {"max_abs_err": max_abs_err, "label_agreement": label_agree}
    q_eval = evaluate("M2_int8", test_rows, q_test)
    q_eval["params"] = best["params"]
    q_eval["seed"] = best["seed"]
    results["M2_int8"] = q_eval
    print("[M2 INT8]", json.dumps(q_eval), flush=True)

    buf = io.BytesIO()
    torch.save(qstate, buf)
    int8_bytes = buf.tell()
    int8_mib = int8_bytes / (1024 * 1024)

    lat_fp32 = benchmark_latency(best, test_rows, encs=test_encs)
    lat_int8 = benchmark_latency({"model": qmodel, "vocab": best["vocab"]}, test_rows, encs=test_encs)

    shuffled = m2_train(train_rows, val_rows, 42, shuffle_labels=True, bundle=bundle, vocab=vocab)
    sh_test = m2_predict(shuffled, test_rows, encs=test_encs)
    sh_eval = evaluate("M2_shuffled_null", test_rows, sh_test)

    mdir = model_dir()
    os.makedirs(mdir, exist_ok=True)
    meta = {"classes": list(CLASSES), "struct_dim": vf.STRUCT_DIM, "max_lines": vm.MAX_LINES,
            "max_tokens": vm.MAX_TOKENS, "emb": vm.EMB, "conv_ch": vm.CONV_CH,
            "d_model": vm.D_MODEL, "n_tokens": len(best["vocab"].token_itos),
            "n_tris": len(best["vocab"].tri_itos), "seed": best["seed"],
            "calibration": cal, "params": best["params"]}
    int8_path = os.path.join(mdir, "m2_vacuity_radar_int8.pt")
    fp32_path = os.path.join(mdir, "m2_vacuity_radar_fp32.pt")
    torch.save({"qstate": qstate, "vocab": best["vocab"].state(), "meta": meta}, int8_path)
    torch.save({"state": fp32_state, "vocab": best["vocab"].state(), "meta": meta}, fp32_path)
    int8_sha = hashlib.sha256(safe_read_bytes(int8_path)).hexdigest()
    fp32_sha = hashlib.sha256(safe_read_bytes(fp32_path)).hexdigest()
    manifest = {"model": "aletheia-vacuity-radar", "stage": "M2b", "int8_file": "m2_vacuity_radar_int8.pt",
                "int8_sha256": int8_sha, "int8_bytes": int8_bytes, "fp32_file": "m2_vacuity_radar_fp32.pt",
                "fp32_sha256": fp32_sha, "quantization": "weight-only symmetric per-channel INT8",
                "meta": meta}
    with open(os.path.join(mdir, "model_manifest.json"), "w", encoding="utf-8") as fh:
        json.dump(manifest, fh, indent=1, sort_keys=True)
        fh.write("\n")
    config = {
        "model": "aletheia-vacuity-radar", "schema_version": "m2-vacuity-radar-config-v2",
        "architecture": {"type": "multi-scale dilated-CNN + structural line-span encoder",
                         "emb": vm.EMB, "conv_ch": vm.CONV_CH, "d_model": vm.D_MODEL,
                         "max_lines": vm.MAX_LINES, "max_tokens": vm.MAX_TOKENS,
                         "struct_dim": vf.STRUCT_DIM, "n_classes": N_CLASSES,
                         "classes": list(CLASSES), "params": best["params"]},
        "training": {"seeds": list(SEEDS), "best_seed": best["seed"],
                     "batch_size": BATCH_SIZE, "epochs": EPOCHS,
                     "lr_schedule": "cosine", "lr_max": LR_MAX, "lr_min": LR_MIN,
                     "early_stop_patience": EARLY_STOP_PATIENCE,
                     "early_stop_metric": "val macro-F1",
                     "optimizer": "Adam", "weight_decay": 1e-4,
                     "line_loss_weight": 0.6, "vocab_fit_split": "train",
                     "pretensorized_examples": len(rows),
                     "train_wall_sec": train_wall_sec},
        "hardware": {"cpu_only": True, "cuda_visible_devices": "",
                     "torch_num_threads": 8, "omp_num_threads": 8, "mkl_num_threads": 8},
        "corpus_sha256": dataset_manifest()["corpus_sha256"],
        "quantization": "weight-only symmetric per-channel INT8",
        "int8_sha256": int8_sha, "fp32_sha256": fp32_sha,
    }
    with open(os.path.join(mdir, "config.json"), "w", encoding="utf-8") as fh:
        json.dump(config, fh, indent=1, sort_keys=True)
        fh.write("\n")

    aligned_models = {"B0_regex": b0_test, "B1_tfidf_linear": b1_test, "B2_struct_mlp": b2_test}
    for r in m2_runs:
        aligned_models[f"M2_seed{r['eval']['seed']}"] = r["test"]
    aligned_models["M2_int8"] = q_test
    aligned_path = os.path.join(mdir, "test_predictions_aligned.jsonl")
    n_aligned = 0
    with open(aligned_path, "w", encoding="utf-8") as fh:
        for mname in sorted(aligned_models):
            al = aligned_map(test_rows, aligned_models[mname])
            for eid in sorted(al):
                fh.write(json.dumps(dict(al[eid], model=mname, split="test"),
                                    sort_keys=True, ensure_ascii=True) + "\n")
                n_aligned += 1
    aligned_sha = hashlib.sha256(safe_read_bytes(aligned_path)).hexdigest()
    sums = []
    for name in ("m2_vacuity_radar_int8.pt", "m2_vacuity_radar_fp32.pt", "model_manifest.json",
                 "config.json", "data/vacuity_corpus_v2.jsonl", "test_predictions_aligned.jsonl"):
        sha = hashlib.sha256(safe_read_bytes(os.path.join(mdir, name))).hexdigest()
        sums.append(f"{sha}  {name}")
    with open(os.path.join(mdir, "SHA256SUMS"), "w", encoding="utf-8") as fh:
        fh.write("\n".join(sums) + "\n")

    b0_obf = results["B0_regex"]["obfuscated_keyword_recall"]
    m2_obf = m2_mean["obfuscated_recall"]
    kg1_lift = (m2_obf - b0_obf) if (m2_obf is not None and b0_obf is not None) else None
    kg1 = {
        "b0_obfuscated_keyword_recall": b0_obf,
        "obfuscated_lift_vs_B0": kg1_lift,
        "obfuscated_recall_target_met": (m2_obf is not None and m2_obf >= 0.70),
        "obfuscated_precision_target_met": (m2_mean["obfuscated_precision"] is not None
                                            and m2_mean["obfuscated_precision"] >= 0.85),
        "lift_gate_met": (kg1_lift is not None and kg1_lift >= 0.40),
        "macro_f1_beats_or_matches_B1": m2_mean["macro_f1"] >= results["B1_tfidf_linear"]["macro_f1"] - 1e-9,
        "obfuscated_f1_beats_or_matches_B1": m2_mean["obfuscated_f1"] >= results["B1_tfidf_linear"]["obfuscated_f1"] - 1e-9,
        "line_top3_gate_met": m2_mean["line_top3_hit"] >= 0.65,
    }
    kg1["PASS"] = (kg1["lift_gate_met"] and kg1["macro_f1_beats_or_matches_B1"]
                   and kg1["obfuscated_f1_beats_or_matches_B1"] and kg1["line_top3_gate_met"])
    kg2 = {"int8_mib": int8_mib, "size_gate_met": int8_mib <= 20.0,
           "p99_ms": lat_int8["p99_ms"], "latency_gate_met": lat_int8["p99_ms"] <= 20.0,
           "latency_target_met": lat_int8["p99_ms"] <= 15.0,
           "parity_max_abs_err": max_abs_err, "parity_label_agreement": label_agree,
           "parity_gate_met": (max_abs_err <= 0.05 and label_agree >= 0.98),
           "gpu_used": False}
    kg2["PASS"] = kg2["size_gate_met"] and kg2["latency_gate_met"] and kg2["parity_gate_met"]
    kg3 = {"shuffled_null_macro_f1": sh_eval["macro_f1"],
           "shuffled_null_collapses": sh_eval["macro_f1"] < 0.15,
           "shuffled_null_fails_kg1": sh_eval["obfuscated_recall"] < 0.499,
           "int8_sha256": int8_sha, "fp32_sha256": fp32_sha}
    kg3["PASS"] = kg3["shuffled_null_collapses"] and kg3["shuffled_null_fails_kg1"]

    peak_ram_gib = resource.getrusage(resource.RUSAGE_SELF).ru_maxrss / (1024 * 1024)
    cc = leak["real_audit_catch_split_counts"]
    b0ev = results["B0_regex"]
    verdict = {
        "schema_version": "m2-vacuity-radar-stage-m2b-v2", "stage": "M2b-v2",
        "model": "aletheia-vacuity-radar", "cpu_only": True, "cuda_visible_devices": "",
        "corpus_schema_version": bvc.SCHEMA_VERSION,
        "data_integrity": leak, "vocab_fit_split": "train",
        "test_table": results, "m2_per_seed": [r["eval"] for r in m2_runs],
        "best_seed": best["seed"], "abstention_calibration": cal,
        "test_verdict_distribution": verdict_dist, "test_suspect_precision": susp_prec,
        "test_false_clean": clean_false,
        "test_slice_counts": {"n_test": len(test_rows), "n_pos": b0ev["line_top3_n_pos"],
                              "n_obfuscated": b0ev["obfuscated_n"], "n_direct": b0ev["direct_n"],
                              "n_real_audit_catch": b0ev["real_audit_catch_n"],
                              "n_real_clean": b0ev["real_clean_n"]},
        "aligned_predictions": {"file": "test_predictions_aligned.jsonl",
                                "models": sorted(aligned_models), "n_rows": n_aligned,
                                "sha256": aligned_sha, "rederivation_tolerance": 1e-4,
                                "key": "example_id", "split": "test"},
        "kg1": kg1, "kg2": kg2, "kg3": kg3,
        "speed": {"torch_num_threads": 8, "batch_size": BATCH_SIZE, "epochs": EPOCHS,
                  "lr_schedule": "cosine", "early_stop_patience": EARLY_STOP_PATIENCE,
                  "pretensorized_examples": len(rows),
                  "epoch_sec_p50_best_seed": best["epoch_sec_p50"],
                  "epoch_sec_p50_per_seed": [r["trained"]["epoch_sec_p50"] for r in m2_runs],
                  "train_wall_sec": train_wall_sec,
                  "train_wall_budget_sec": 150.0,
                  "train_wall_budget_met": train_wall_sec < 150.0},
        "latency_fp32": lat_fp32, "latency_int8": lat_int8,
        "int8_parity": parity, "shuffled_null": sh_eval,
        "peak_ram_gib": peak_ram_gib, "ram_guard_met": peak_ram_gib < 2.0,
        "model_manifest": {"int8_sha256": int8_sha, "fp32_sha256": fp32_sha,
                           "int8_bytes": int8_bytes, "int8_mib": int8_mib},
        "elapsed_sec": round(time.time() - t_start, 1),
        "real_audit_catch_note": (
            f"v2 stratified real_audit_catch: train {cc['train']} / val {cc['val']} / test {cc['test']} "
            "(~60/20/20, track-group disjoint); audit recall/F1 scored on the held-out TEST slice, "
            "id-aligned; genuine Lean escape fixtures only (s95 R10+ battery, R5/R10+ track batteries, "
            "s168 guard-deletion mutants, on-disk Lean escapes)"),
    }
    here = os.path.dirname(os.path.abspath(__file__))
    with open(os.path.join(here, "STAGE_M2_VERDICT.json"), "w", encoding="utf-8") as fh:
        json.dump(verdict, fh, indent=1, sort_keys=True)
        fh.write("\n")
    write_report(verdict)
    print("[KG1]", json.dumps(kg1), flush=True)
    print("[KG2]", json.dumps(kg2), flush=True)
    print("[KG3]", json.dumps(kg3), flush=True)
    print(f"[done] peak_ram_gib={peak_ram_gib:.3f} elapsed={verdict['elapsed_sec']}s", flush=True)
    check(kg1["PASS"] and kg2["PASS"] and kg3["PASS"], "one or more kill gates FAILED (see STAGE_M2_VERDICT.json)")


if __name__ == "__main__":
    main()
