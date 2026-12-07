#!/usr/bin/env python3
"""M3b aletheia-operator-fingerprint train + honest 4-model ablation + INT8 + kill gates.

Track S254 / EXP-Q122 Stage M3b. Strict CPU-only (CUDA_VISIBLE_DEVICES=""),
torch via $HOME/.venvs/aletheia-gpu/bin/python3 -I -B, peak RAM < 1.5 GiB,
WEIGHTS=0 inside expedition/ (all binaries under $HOME/hf-releases/...).
Zero bare asserts (fail-closed check()), O_NOFOLLOW safe reads, zero raw home
paths in emitted artifacts. Fits ALL vocabularies/TF-IDF/projections on train ONLY.

Models: B0_bm25_tfidf (lexical null, reproduces M3a 0.2490/0.0517),
B1_linear_siamese (TF-IDF char+word -> learned linear S^63 margin projection),
B2_domain_adversarial_mlp (TF-IDF MLP + gradient-reversal domain head),
M3_operator_fingerprint (multi-scale char+subword CNN/attention + GRL domain
repulsion + 16-class operator aux head + lexical-decorrelation, 3 seeds).
Held-out portal-disjoint test: overall/hard AUROC + PR-AUC + hard F1, unseen
anchor retrieval (R@1/R@5/MRR), Pearson r(cos, jaccard) on negatives.
KG-1..KG-3 adjudicated honestly; genuine val winner promoted; shuffled-label
null, INT8 cosine parity, CPU latency, corrupted-SHA fail-closed.
"""
from __future__ import annotations

import hashlib
import json
import math
import os
import sys
import time
from collections import Counter

os.environ["CUDA_VISIBLE_DEVICES"] = ""
os.environ.setdefault("OMP_NUM_THREADS", "4")
os.environ.setdefault("MALLOC_ARENA_MAX", "2")
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))

import numpy as np
import torch
import torch.nn.functional as F

import operator_model as om
import build_operator_corpus as boc

torch.set_num_threads(4)
SEEDS = (42, 137, 2026)
OP_CLASSES = boc.OP_CLASSES
DOMAINS = tuple(boc.DOMAINS) + ("general_math",)
N_OP = len(OP_CLASSES)
N_DOM = len(DOMAINS)
OP_IDX = {c: i for i, c in enumerate(OP_CLASSES)}
DOM_IDX = {d: i for i, d in enumerate(DOMAINS)}
M_POS, M_HARD, M_EASY = 0.80, 0.20, 0.05
PAIR_MARGIN = M_POS - M_HARD


def check(cond: bool, msg: str) -> None:
    if not cond:
        raise RuntimeError(msg)


def model_dir() -> str:
    return os.path.join(os.path.expanduser("~"), "hf-releases", "aletheia-micromodels",
                        "m3-operator-fingerprint")


def here() -> str:
    return os.path.dirname(os.path.abspath(__file__))


def safe_read_bytes(path: str, cap: int = 64_000_000) -> bytes:
    fd = os.open(path, os.O_RDONLY | getattr(os, "O_NOFOLLOW", 0))
    with os.fdopen(fd, "rb") as fh:
        raw = fh.read(cap + 1)
    check(len(raw) <= cap, f"file too large: {path}")
    return raw


# --- data integrity --------------------------------------------------------

def load_corpus() -> tuple:
    mdir = model_dir()
    path = os.path.join(mdir, "data", "operator_pairs.jsonl")
    raw = safe_read_bytes(path)
    man = json.loads(safe_read_bytes(os.path.join(here(), "dataset_manifest.json")).decode("utf-8"))
    check(hashlib.sha256(raw).hexdigest() == man["corpus_sha256"], "corpus SHA-256 mismatch")
    rows = [json.loads(ln) for ln in raw.decode("utf-8").splitlines() if ln.strip()]
    check(len(rows) == 2379, f"expected 2379 pairs, got {len(rows)}")
    counts = Counter(r["split"] for r in rows)
    check(dict(counts) == {"train": 1593, "val": 322, "test": 464}, f"split counts {counts}")
    tc = Counter(r["pair_type"] for r in rows)
    check(tc == Counter({"cross_domain_bridge": 1088, "hard_smuggling_neg": 861, "easy_neg": 430}),
          f"pair type counts {tc}")
    gs = {s: set() for s in ("train", "val", "test")}
    for r in rows:
        gs[r["split"]].update((r["group_a"], r["group_b"]))
        check("/home/" not in r["text_a"] and "/home/" not in r["text_b"], f"raw home path in {r['id']}")
        if r["pair_type"] == "cross_domain_bridge":
            check(r["label"] == 1 and r["operator_class_a"] == r["operator_class_b"]
                  and r["domain_a"] != r["domain_b"], f"bridge label/op/domain wrong {r['id']}")
        else:
            check(r["label"] == 0 and r["operator_class_a"] != r["operator_class_b"],
                  f"negative label/op wrong {r['id']}")
    for a in gs:
        for b in gs:
            if a < b:
                check(not (gs[a] & gs[b]), f"group leakage {a}/{b}")
    return rows, man


def load_anchors(man: dict) -> list:
    root = boc.project_root()
    for rel, sha in man["source_sha256"].items():
        got = hashlib.sha256(safe_read_bytes(os.path.join(root, rel))).hexdigest()
        check(got == sha, f"source SHA mismatch: {rel}")
    raw = boc.load_anchors(root)
    check(len(raw) == 779, f"expected 779 anchors, got {len(raw)}")
    assign = boc.split_groups(raw)
    anchors = []
    for a in raw:
        anchors.append({"source": a["source_id"], "text": a["text"],
                        "op": OP_IDX[a["operator_class"]], "dom": DOM_IDX[a["domain_label"]],
                        "split": assign[a["group"]]})
    sc = Counter(a["split"] for a in anchors)
    check(dict(sc) == {"train": 507, "val": 117, "test": 155}, f"anchor split counts {sc}")
    return anchors


def verify_anchor_pairs(rows: list, anchors: list) -> dict:
    by_src = {a["source"]: a for a in anchors}
    for r in rows:
        for s in ("a", "b"):
            a = by_src[r["source_" + s]]
            check(a["text"] == r["text_" + s] and a["op"] == OP_IDX[r["operator_class_" + s]]
                  and a["dom"] == DOM_IDX[r["domain_" + s]] and a["split"] == r["split"],
                  f"anchor/pair mismatch {r['id']} side {s}")
    return {"n_anchors": len(anchors), "n_pairs": len(rows),
            "anchor_splits": dict(Counter(a["split"] for a in anchors)),
            "pair_anchor_mismatches": 0}


def split_anchors(anchors: list) -> dict:
    out = {}
    for s in ("train", "val", "test"):
        out[s] = sorted([a for a in anchors if a["split"] == s], key=lambda a: a["source"])
    return out


def pair_index(pairs: list, anchors: list) -> dict:
    pos = {a["source"]: i for i, a in enumerate(anchors)}
    ia = np.array([pos[r["source_a"]] for r in pairs], dtype=np.int64)
    ib = np.array([pos[r["source_b"]] for r in pairs], dtype=np.int64)
    y = np.array([r["label"] for r in pairs], dtype=np.int64)
    jac = np.array([r["lexical_jaccard"] for r in pairs], dtype=np.float64)
    types = [r["pair_type"] for r in pairs]
    return {"ia": ia, "ib": ib, "y": y, "jac": jac, "types": types}


# --- metrics ---------------------------------------------------------------

def auroc(pos_scores, neg_scores) -> float:
    pos = np.asarray(pos_scores, dtype=np.float64)
    neg = np.asarray(neg_scores, dtype=np.float64)
    if len(pos) == 0 or len(neg) == 0:
        return 0.5
    allv = np.concatenate([pos, neg])
    order = np.argsort(allv, kind="mergesort")
    ranks = np.empty(len(allv), dtype=np.float64)
    s = allv[order]
    i, r = 0, 1
    while i < len(s):
        j = i
        while j + 1 < len(s) and s[j + 1] == s[i]:
            j += 1
        ranks[order[i:j + 1]] = (r + (r + (j - i))) / 2.0
        r += (j - i + 1)
        i = j + 1
    n1, n0 = len(pos), len(neg)
    return float((ranks[:n1].sum() - n1 * (n1 + 1) / 2.0) / (n1 * n0))


def pr_auc(scores, y) -> float:
    scores = np.asarray(scores, dtype=np.float64)
    y = np.asarray(y, dtype=np.int64)
    order = np.argsort(-scores, kind="mergesort")
    ys = y[order]
    tp = np.cumsum(ys)
    fp = np.cumsum(1 - ys)
    prec = tp / np.maximum(tp + fp, 1)
    rec = tp / max(int(y.sum()), 1)
    ap, prev_r = 0.0, 0.0
    for p, r in zip(prec, rec):
        if r > prev_r:
            ap += p * (r - prev_r)
            prev_r = r
    return float(ap)


def pearson(a, b) -> float:
    a = np.asarray(a, dtype=np.float64)
    b = np.asarray(b, dtype=np.float64)
    if len(a) < 2 or np.std(a) < 1e-12 or np.std(b) < 1e-12:
        return 0.0
    return float(np.corrcoef(a, b)[0, 1])


def f1_at(scores, y, t) -> float:
    pred = np.asarray(scores) >= t
    y = np.asarray(y, dtype=bool)
    tp = int(np.sum(pred & y))
    fp = int(np.sum(pred & ~y))
    fn = int(np.sum(~pred & y))
    p = tp / (tp + fp) if (tp + fp) else 0.0
    r = tp / (tp + fn) if (tp + fn) else 0.0
    return 2 * p * r / (p + r) if (p + r) else 0.0


def best_threshold(scores, y) -> tuple:
    s = np.unique(np.asarray(scores, dtype=np.float64))
    cands = np.concatenate([s - 1e-9, s + 1e-9])
    best_t, best_f1 = 0.0, -1.0
    for t in cands:
        f = f1_at(scores, y, t)
        if f > best_f1:
            best_t, best_f1 = float(t), f
    return best_t, best_f1


def retrieval_metrics(sim: np.ndarray, q_ops: np.ndarray, idx_ops: np.ndarray) -> dict:
    n = sim.shape[0]
    r1 = r5 = 0
    mrr = 0.0
    for i in range(n):
        order = np.argsort(-sim[i], kind="mergesort")
        match = idx_ops[order] == q_ops[i]
        hits = np.flatnonzero(match)
        if len(hits):
            first = int(hits[0])
            mrr += 1.0 / (first + 1)
            if first == 0:
                r1 += 1
            if first < 5:
                r5 += 1
    return {"recall_at_1": r1 / n, "recall_at_5": r5 / n, "mrr": mrr / n, "n_queries": n}


def pair_metrics(pidx: dict, scores: np.ndarray, hard_t: float | None) -> dict:
    y, types, jac = pidx["y"], pidx["types"], pidx["jac"]
    bridge = np.array([t == "cross_domain_bridge" for t in types])
    hard = np.array([t == "hard_smuggling_neg" for t in types])
    easy = np.array([t == "easy_neg" for t in types])
    neg = y == 0
    hs = bridge | hard
    out = {
        "overall_auroc": auroc(scores[y == 1], scores[neg]),
        "overall_pr_auc": pr_auc(scores, y),
        "hard_slice_auroc": auroc(scores[bridge], scores[hard]),
        "n_pos": int((y == 1).sum()), "n_neg": int(neg.sum()),
        "n_hard_neg": int(hard.sum()), "n_easy_neg": int(easy.sum()),
        "pearson_r_neg_all": pearson(scores[neg], jac[neg]),
        "pearson_r_neg_hard": pearson(scores[hard], jac[hard]),
    }
    if hard_t is not None:
        out["hard_slice_f1"] = f1_at(scores[hs], y[hs], hard_t)
        out["hard_threshold"] = hard_t
    return out


# --- B0 lexical null (BM25 + TF-IDF, train-fit idf) ------------------------

class LexicalNull:
    def __init__(self, train_anchors: list):
        docs = [boc.tokens(a["text"]) for a in train_anchors]
        n = len(docs)
        df = Counter()
        for d in docs:
            df.update(d)
        self.idf = {t: math.log(1 + (n - c + 0.5) / (c + 0.5)) for t, c in df.items()}
        self.avglen = sum(len(d) for d in docs) / max(1, n)
        self.tok = {}
        self.tf = {}

    def _prep(self, text: str):
        if text not in self.tok:
            self.tok[text] = boc.tokens(text)
            self.tf[text] = Counter(boc.tokens(text))
        return self.tok[text], self.tf[text]

    def bm25(self, q: str, d: str) -> float:
        qt, _ = self._prep(q)
        dt, dtf = self._prep(d)
        dl = sum(dtf.values())
        s = 0.0
        for t in qt & dt:
            w = self.idf.get(t, 0.0)
            f = dtf[t]
            s += w * f * 2.5 / (f + 1.5 * (0.25 + 0.75 * dl / max(1.0, self.avglen)))
        return s

    def tfidf_cos(self, q: str, d: str) -> float:
        qt, _ = self._prep(q)
        dt, _ = self._prep(d)
        shared = qt & dt
        num = sum(self.idf.get(t, 0.0) ** 2 for t in shared)
        nq = sum(self.idf.get(t, 0.0) ** 2 for t in qt) ** 0.5
        nd = sum(self.idf.get(t, 0.0) ** 2 for t in dt) ** 0.5
        return num / (nq * nd) if nq and nd else 0.0

    def pair_score(self, a: str, b: str, kind: str = "bm25") -> float:
        fn = self.bm25 if kind == "bm25" else self.tfidf_cos
        return (fn(a, b) + fn(b, a)) / 2.0

    def retrieval_matrix(self, queries: list, index: list, kind: str = "bm25") -> np.ndarray:
        M = np.zeros((len(queries), len(index)), dtype=np.float64)
        for i, q in enumerate(queries):
            for j, d in enumerate(index):
                M[i, j] = self.pair_score(q["text"], d["text"], kind)
        return M


# --- neural anchor outputs -------------------------------------------------

def m3_embed_texts(model, vocab, texts: list, batch: int = 64) -> dict:
    model.eval()
    zs, ops, probs = [], [], []
    with torch.no_grad():
        for i in range(0, len(texts), batch):
            encs = [om.encode_text(t, vocab) for t in texts[i:i + batch]]
            out = model.embed(om.collate(encs))
            zs.append(out["z"].numpy())
            ops.append(out["op_pred"].numpy())
            probs.append(out["op_probs"].numpy())
    return {"z": np.concatenate(zs), "op_pred": np.concatenate(ops),
            "op_probs": np.concatenate(probs)}


def sparse_embed(model, Xsp, kind: str) -> dict:
    model.eval()
    with torch.no_grad():
        if kind == "b1":
            z = model(Xsp).numpy()
            return {"z": z, "op_pred": None, "op_probs": None}
        z, op_logits, _ = model(Xsp, grl_lambda=0.0)
        p = F.softmax(op_logits, dim=1).numpy()
        return {"z": z.numpy(), "op_pred": p.argmax(1), "op_probs": p}


def neural_eval(kind, trained, anch, pidx_by_split, train_anchors):
    out = {}
    z_by_split = {}
    for s in ("train", "val", "test"):
        texts = [a["text"] for a in anch[s]]
        if kind == "m3":
            out[s] = m3_embed_texts(trained["model"], trained["vocab"], texts)
        else:
            out[s] = sparse_embed(trained["model"], trained["X"][s], kind)
        z_by_split[s] = out[s]["z"]
    res = {"anchor_out": out, "z": z_by_split}
    for s in ("val", "test"):
        pi = pidx_by_split[s]
        z = z_by_split[s]
        res[s + "_scores"] = np.sum(z[pi["ia"]] * z[pi["ib"]], axis=1)
    res["retrieval_sim"] = z_by_split["test"] @ z_by_split["train"].T
    return res


# --- B1 linear siamese -----------------------------------------------------

def hinge_loss(cos, y, types):
    pos = torch.from_numpy(y == 1)
    hard = torch.from_numpy(np.array([t == "hard_smuggling_neg" for t in types]))
    easy = torch.from_numpy(np.array([t == "easy_neg" for t in types]))
    zero = cos.sum() * 0.0
    lp = F.relu(M_POS - cos[pos]).pow(2).mean() if bool(pos.any()) else zero
    lh = F.relu(cos[hard] - M_HARD).pow(2).mean() if bool(hard.any()) else zero
    le = F.relu(cos[easy] - M_EASY).pow(2).mean() if bool(easy.any()) else zero
    return lp + 1.5 * lh + le


def b1_train(tfidf, Xtr_sp, pi, val_fn, seed=42, iters=600):
    torch.manual_seed(seed)
    model = om.LinearSiamese(tfidf.dim, 64)
    opt = torch.optim.Adam(model.parameters(), lr=1e-2, weight_decay=1e-5)
    ia = torch.from_numpy(pi["ia"])
    ib = torch.from_numpy(pi["ib"])
    best, best_state, patience = -1.0, None, 0
    for it in range(iters):
        model.train()
        opt.zero_grad()
        z = model(Xtr_sp)
        cos = (z[ia] * z[ib]).sum(1)
        loss = hinge_loss(cos, pi["y"], pi["types"])
        loss.backward()
        opt.step()
        if (it + 1) % 20 == 0:
            v = val_fn(model)
            if v > best + 1e-4:
                best, best_state, patience = v, {k: v.detach().clone() for k, v in model.state_dict().items()}, 0
            else:
                patience += 1
                if patience >= 8:
                    break
    if best_state is not None:
        model.load_state_dict(best_state)
    return {"model": model, "val_hard_auroc": best, "iters": it + 1}


# --- B2 domain-adversarial MLP ---------------------------------------------

def b2_train(tfidf, Xtr_sp, pi, train_anchors, val_fn, seed=42, iters=400):
    torch.manual_seed(seed)
    model = om.DomainAdvMLP(tfidf.dim, 160, 64)
    opt = torch.optim.Adam(model.parameters(), lr=2e-3, weight_decay=1e-4)
    ia = torch.from_numpy(pi["ia"])
    ib = torch.from_numpy(pi["ib"])
    yop = torch.from_numpy(np.array([a["op"] for a in train_anchors]))
    ydom = torch.from_numpy(np.array([a["dom"] for a in train_anchors]))
    freq = np.bincount(yop.numpy(), minlength=N_OP).astype(np.float64)
    cw = torch.tensor((len(yop) / (N_OP * np.maximum(freq, 1))) ** 0.5, dtype=torch.float32)
    cw = cw / cw.mean()
    best, best_state, patience = -1.0, None, 0
    for it in range(iters):
        model.train()
        opt.zero_grad()
        z, op_logits, dom_logits = model(Xtr_sp)
        cos = (z[ia] * z[ib]).sum(1)
        loss = hinge_loss(cos, pi["y"], pi["types"])
        loss = loss + 0.3 * F.cross_entropy(op_logits, yop, weight=cw)
        loss = loss + 0.2 * F.cross_entropy(dom_logits, ydom)
        loss.backward()
        opt.step()
        if (it + 1) % 10 == 0:
            v = val_fn(model)
            if v > best + 1e-4:
                best, best_state, patience = v, {k: v.detach().clone() for k, v in model.state_dict().items()}, 0
            else:
                patience += 1
                if patience >= 8:
                    break
    if best_state is not None:
        model.load_state_dict(best_state)
    return {"model": model, "val_hard_auroc": best, "iters": it + 1}


# --- M3 operator fingerprint -----------------------------------------------

def supcon_loss(z, ops, tau=0.1):
    sim = z @ z.t() / tau
    n = z.shape[0]
    eye = torch.eye(n, dtype=torch.bool, device=z.device)
    sim = sim.masked_fill(eye, -1e4)
    pos = (ops[:, None] == ops[None, :]) & ~eye
    has_pos = pos.any(dim=1)
    if not has_pos.any():
        return z.sum() * 0.0
    log_all = torch.logsumexp(sim, dim=1)
    sim_pos = sim.masked_fill(~pos, -1e4)
    log_pos = torch.logsumexp(sim_pos, dim=1)
    return -(log_pos - log_all)[has_pos].mean()


def decorr_loss(cos, jac):
    c = cos - cos.mean()
    j = jac - jac.mean()
    denom = (c.std() * j.std()).clamp(min=1e-6)
    corr = (c * j).mean() / denom
    return corr.pow(2)


def m3_train(train_anchors, pi, vocab, val_fn, seed, epochs=36, shuffle_labels=False):
    torch.manual_seed(seed)
    rng = np.random.default_rng(seed)
    model = om.OperatorFingerprint(len(vocab.itos))
    opt = torch.optim.Adam(model.parameters(), lr=1.5e-3, weight_decay=1e-4)
    texts = [a["text"] for a in train_anchors]
    encs = [om.encode_text(t, vocab) for t in texts]
    yop = np.array([a["op"] for a in train_anchors])
    ydom = np.array([a["dom"] for a in train_anchors])
    y = pi["y"].copy()
    types = list(pi["types"])
    if shuffle_labels:
        y = rng.permutation(y)
        yop = rng.permutation(yop)
    freq = np.bincount(yop, minlength=N_OP).astype(np.float64)
    cw = torch.tensor((len(yop) / (N_OP * np.maximum(freq, 1))) ** 0.5, dtype=torch.float32)
    cw = cw / cw.mean()
    yop_t = torch.from_numpy(yop)
    ydom_t = torch.from_numpy(ydom)
    lengths = np.array([max(len(encs[i]["cids"]), len(encs[j]["cids"]))
                        for i, j in zip(pi["ia"], pi["ib"])])
    order = np.argsort(lengths, kind="mergesort")
    chunks = [order[i:i + 32] for i in range(0, len(order), 32)]
    best, best_state, patience = -1.0, None, 0
    n = len(train_anchors)
    for epoch in range(epochs):
        model.train()
        rng.shuffle(chunks)
        for ch in chunks:
            ia, ib = pi["ia"][ch], pi["ib"][ch]
            batch_encs = [encs[i] for i in ia] + [encs[j] for j in ib]
            batch = om.collate(batch_encs)
            b = len(ch)
            aux_idx = rng.choice(n, size=min(64, n), replace=False)
            aux_batch = om.collate([encs[i] for i in aux_idx])
            opt.zero_grad()
            z, _, _ = model(batch)
            za, zb = z[:b], z[b:]
            cos = (za * zb).sum(1)
            loss = hinge_loss(cos, y[ch], [types[k] for k in ch])
            jac = torch.from_numpy(pi["jac"][ch].astype(np.float32))
            loss = loss + 0.3 * decorr_loss(cos, jac)
            za2, op_logits, dom_logits = model(aux_batch)
            loss = loss + 0.5 * F.cross_entropy(op_logits, yop_t[aux_idx], weight=cw)
            loss = loss + 0.2 * F.cross_entropy(dom_logits, ydom_t[aux_idx])
            loss = loss + 0.5 * supcon_loss(za2, yop_t[aux_idx])
            loss.backward()
            opt.step()
        v = val_fn(model)
        if v > best + 1e-4:
            best, best_state, patience = v, {k: v.detach().clone() for k, v in model.state_dict().items()}, 0
        else:
            patience += 1
            if patience >= 7:
                break
    if best_state is not None:
        model.load_state_dict(best_state)
    return {"model": model, "vocab": vocab, "val_hard_auroc": best,
            "seed": seed, "params": om.count_params(model), "epochs_run": epoch + 1}


# --- evaluation assembly ---------------------------------------------------

def evaluate_full(name, pidx_by_split, scores_by_split, retrieval_sim, anch,
                  hard_t=None, op_pred_test=None):
    pm_test = pair_metrics(pidx_by_split["test"], scores_by_split["test"], hard_t)
    pm_val = pair_metrics(pidx_by_split["val"], scores_by_split["val"], None)
    q_ops = np.array([a["op"] for a in anch["test"]])
    idx_ops = np.array([a["op"] for a in anch["train"]])
    ret = retrieval_metrics(retrieval_sim, q_ops, idx_ops)
    out = {"model": name, **pm_test}
    out["val_overall_auroc"] = pm_val["overall_auroc"]
    out["val_hard_slice_auroc"] = pm_val["hard_slice_auroc"]
    out.update(ret)
    return out


def calibrate(val_scores, pidx_val, easy_val_scores):
    bridge = np.array([t == "cross_domain_bridge" for t in pidx_val["types"]])
    hard = np.array([t == "hard_smuggling_neg" for t in pidx_val["types"]])
    hs = bridge | hard
    t_bridge, f1 = best_threshold(val_scores[hs], pidx_val["y"][hs])
    t_unrel = float(np.percentile(easy_val_scores, 95)) if len(easy_val_scores) else 0.0
    t_unrel = min(t_unrel, 0.9 * t_bridge)
    return {"t_bridge": t_bridge, "t_unrelated": t_unrel, "op_conf_min": 0.40,
            "val_hard_f1_at_t_bridge": f1}


def verdicts(cos, op_a, op_b, conf_a, conf_b, cal):
    out = []
    for i in range(len(cos)):
        if conf_a[i] < cal["op_conf_min"] or conf_b[i] < cal["op_conf_min"]:
            out.append("UNCERTAIN")
        elif cos[i] >= cal["t_bridge"] and op_a[i] == op_b[i]:
            out.append("EXACT_BRIDGE")
        elif cos[i] >= cal["t_bridge"]:
            out.append("SMUGGLING_SUSPECT")
        elif cos[i] <= cal["t_unrelated"]:
            out.append("UNRELATED")
        else:
            out.append("UNCERTAIN")
    return out


# --- export / parity / latency ---------------------------------------------

def build_payload(kind, trained, tfidf, anch, cal, dequant_model):
    if kind == "m3":
        index_out = m3_embed_texts(dequant_model, trained["vocab"], [a["text"] for a in anch["train"]])
    elif kind == "b1":
        index_out = sparse_embed(dequant_model, trained["X"]["train"], "b1")
    else:
        index_out = sparse_embed(dequant_model, trained["X"]["train"], "b2")
    idx_ops = [a["op"] for a in anch["train"]]
    if index_out["op_pred"] is None:
        op_pred = np.array(idx_ops)[np.argmax(index_out["z"] @ index_out["z"].T, axis=1)]
    else:
        op_pred = index_out["op_pred"]
    meta = {"arch": kind, "classes": list(OP_CLASSES), "domains": list(DOMAINS),
            "d_out": int(index_out["z"].shape[1]), "params": trained.get("params"),
            "seed": trained.get("seed"), "calibration": cal, "max_len": om.MAX_LEN,
            "pair_margin": PAIR_MARGIN, "m_pos": M_POS, "m_hard": M_HARD, "m_easy": M_EASY}
    if kind == "m3":
        meta["n_chars"] = len(trained["vocab"].itos)
        vocab_state = trained["vocab"].state()
    else:
        meta["tfidf_dim"] = tfidf.dim
        vocab_state = tfidf.state()
    payload = {"arch": kind, "qstate": trained["qstate"], "vocab": vocab_state, "meta": meta,
               "index": {"z": torch.from_numpy(index_out["z"].astype(np.float32)),
                         "ops": torch.tensor(idx_ops, dtype=torch.int64),
                         "op_pred": torch.tensor(np.asarray(op_pred), dtype=torch.int64),
                         "sources": [a["source"] for a in anch["train"]]}}
    return payload


def benchmark_latency(kind, model, vocab_or_tfidf, texts, n_rep=3):
    times = []
    def one(t):
        if kind == "m3":
            enc = om.encode_text(t, vocab_or_tfidf)
            batch = om.collate([enc])
            with torch.no_grad():
                model.embed(batch)
        else:
            X = om.sp_to_torch(vocab_or_tfidf.transform([t]))
            with torch.no_grad():
                if kind == "b1":
                    model(X)
                else:
                    model(X, grl_lambda=0.0)
    for t in texts[:20]:
        one(t)
    for _ in range(n_rep):
        for t in texts:
            t0 = time.perf_counter()
            one(t)
            times.append((time.perf_counter() - t0) * 1000.0)
    times = np.array(times)
    return {"p50_ms": float(np.percentile(times, 50)), "p99_ms": float(np.percentile(times, 99)),
            "mean_ms": float(times.mean()), "n": len(times)}


# --- report / receipt ------------------------------------------------------

def fmt(x, nd=4):
    return "n/a" if x is None else f"{x:.{nd}f}"


def write_report(verdict: dict) -> None:
    tt = verdict["test_table"]
    order = ["B0_bm25_tfidf", "B1_linear_siamese", "B2_domain_adversarial_mlp", "M3_operator_fingerprint"]
    L = []
    L.append("# Stage M3b — `aletheia-operator-fingerprint` Train / Ablate / Quantize / Verify")
    L.append("")
    L.append("Track S254 / EXP-Q122 · CPU-only (`CUDA_VISIBLE_DEVICES=\"\"`) · torch via "
             "`$HOME/.venvs/aletheia-gpu/bin/python3 -I -B` · "
             f"peak RAM {verdict['peak_ram_gib']:.3f} GiB (< 1.5) · WEIGHTS=0 in `expedition/` "
             "(binaries under `hf-releases/aletheia-micromodels/m3-operator-fingerprint/` in the user home).")
    L.append("")
    di = verdict["data_integrity"]
    L.append("## Data integrity (fail-closed)")
    L.append(f"- 2,379 pairs (train/val/test = 1593/322/464) · 779 anchors (507/117/155) · "
             "strict portal/track-group disjoint (zero group overlap); corpus + source SHA-256 verified.")
    L.append("- ALL vocabularies / TF-IDF / projections fit on **train ONLY**; anchors reconstructed "
             "bit-identically from the frozen M3a builder and cross-checked against every pair (0 mismatches).")
    L.append("")
    L.append("## Held-out test table (464 pairs: 209 bridge / 170 hard-smuggling / 85 easy; 155 unseen anchors)")
    L.append("")
    L.append("| Model | overall AUROC | overall PR-AUC | hard AUROC | hard F1 | R@1 | R@5 | MRR | r(cos,jac) neg | params |")
    L.append("|---|---|---|---|---|---|---|---|---|---|")
    for name in order:
        r = tt[name]
        p = r.get("params")
        ps = f"{p/1e6:.2f}M" if isinstance(p, (int, float)) else "—"
        L.append(f"| `{name}` | {fmt(r['overall_auroc'])} | {fmt(r['overall_pr_auc'])} | "
                 f"{fmt(r['hard_slice_auroc'])} | {fmt(r.get('hard_slice_f1'))} | {fmt(r['recall_at_1'])} | "
                 f"{fmt(r['recall_at_5'])} | {fmt(r['mrr'])} | {fmt(r['pearson_r_neg_all'],3)} | {ps} |")
    L.append("")
    m3 = tt["M3_operator_fingerprint"]
    L.append(f"M3 mean ± std over seeds {list(SEEDS)}: hard AUROC {fmt(m3['hard_slice_auroc'])} ± "
             f"{fmt(m3['hard_slice_auroc_std'])}, overall AUROC {fmt(m3['overall_auroc'])} ± "
             f"{fmt(m3['overall_auroc_std'])}, R@5 {fmt(m3['recall_at_5'])} ± {fmt(m3['recall_at_5_std'])}.")
    L.append("")
    b0 = tt["B0_bm25_tfidf"]
    L.append("### Honest ablation notes")
    L.append(f"- `B0_bm25_tfidf` reproduces the frozen M3a lexical null: overall AUROC "
             f"**{fmt(b0['overall_auroc'])}** / hard-slice **{fmt(b0['hard_slice_auroc'])}** "
             "(manifest 0.2490 / 0.0517). Lexical overlap is inverted on the Law-5 slice.")
    L.append(f"- Promoted **val winner**: `{verdict['promoted_model']}` (seed {verdict['best_seed']}, "
             f"val hard AUROC {fmt(verdict['promoted_val_hard_auroc'])}).")
    L.append("")
    k1, k2, k3 = verdict["kg1"], verdict["kg2"], verdict["kg3"]
    L.append("## Kill gates")
    L.append(f"- **KG-1**: {'PASS' if k1['PASS'] else 'FAIL'} · hard AUROC {fmt(k1['hard_auroc'])} (≥0.78) · "
             f"overall AUROC {fmt(k1['overall_auroc'])} (≥0.80) · hard lift vs B0 {fmt(k1['hard_lift_vs_B0'])} (≥+0.70) · "
             f"R@5 {fmt(k1['recall_at_5'])} vs B0 {fmt(k1['b0_recall_at_5'])} (clear win ≥+0.05).")
    L.append(f"- **KG-2**: {'PASS' if k2['PASS'] else 'FAIL'} · INT8 {k2['int8_mib']:.3f} MiB (≤20, target ≤15) · "
             f"CPU p99 {k2['p99_ms']:.2f} ms (≤15, target <10) · INT8↔FP32 cosine max_abs_err "
             f"{k2['parity_max_abs_err']:.5f} (≤0.03) · verdict agreement {k2['parity_verdict_agreement']*100:.1f}% · 0 GPU.")
    L.append(f"- **KG-3**: {'PASS' if k3['PASS'] else 'FAIL'} · shuffled-label null hard AUROC "
             f"{fmt(k3['shuffled_null_hard_auroc'])} (near 0.50, <0.60) · 3x -I tests "
             f"{k3.get('tests_3xI', 'pending')} · audit-check --safety-scan {k3.get('audit_check', 'pending')} · "
             "corrupted-SHA fail-closed + live bridge-vs-smuggling smoke in `test_operator_fingerprint.py`.")
    L.append("")
    mm = verdict["model_manifest"]
    L.append("## Latency / size / SHA-256")
    li, lf = verdict["latency_int8"], verdict["latency_fp32"]
    L.append(f"- INT8 CPU p50 {li['p50_ms']:.2f} / p99 {li['p99_ms']:.2f} ms · FP32 p50 {lf['p50_ms']:.2f} / p99 {lf['p99_ms']:.2f} ms.")
    L.append(f"- INT8 checkpoint {mm['int8_bytes']} bytes ({mm['int8_mib']:.3f} MiB), weight-only symmetric per-channel INT8.")
    L.append(f"- INT8 SHA-256: `{mm['int8_sha256']}`")
    L.append(f"- FP32 SHA-256: `{mm['fp32_sha256']}`")
    L.append("")
    L.append("## Verification commands")
    L.append("```")
    L.append("python3 -I -B test_operator_fingerprint.py   # 3x -I parity (-I -B / -I -O -B / -I -B -W error)")
    L.append("PYTHONPATH=publish/aletheia-s168-velocity-engine python3 -B -m aletheia audit-check <m3_dir> --safety-scan")
    L.append("python3 -I -B operator_infer.py --text-a A --text-b B | --query Q")
    L.append("```")
    L.append("")
    L.append("Advisory only: Tier-0 `aletheia audit-check` / `mutate` / `gate-v2` and Lean kernel checks remain "
             "the sole accept authority; the fingerprint never vetoes or replaces them.")
    with open(os.path.join(here(), "STAGE_M3_REPORT.md"), "w", encoding="utf-8") as fh:
        fh.write("\n".join(L) + "\n")

    scratch = os.path.join(os.path.dirname(here()), "scratch")
    os.makedirs(scratch, exist_ok=True)
    rc = []
    rc.append("# M3b OPERATOR TRAIN RECEIPT")
    rc.append(f"- stage M3b · CPU-only · peak RAM {verdict['peak_ram_gib']:.3f} GiB · elapsed {verdict['elapsed_sec']}s · seeds {list(SEEDS)} · 2379 pairs / 779 anchors, zero leakage, train-only vocab")
    rc.append("")
    rc.append("| model | AUROC | PR-AUC | hard AUROC | hard F1 | R@1 | R@5 | MRR | r(cos,jac) neg |")
    rc.append("|---|---|---|---|---|---|---|---|---|")
    for name in order:
        r = tt[name]
        hard = fmt(r["hard_slice_auroc"])
        if name == "M3_operator_fingerprint":
            hard += f"±{fmt(r['hard_slice_auroc_std'])}"
        rc.append(f"| {name} | {fmt(r['overall_auroc'])} | {fmt(r['overall_pr_auc'])} | {hard} | "
                  f"{fmt(r.get('hard_slice_f1'))} | {fmt(r['recall_at_1'])} | {fmt(r['recall_at_5'])} | "
                  f"{fmt(r['mrr'])} | {fmt(r['pearson_r_neg_all'], 3)} |")
    rc.append("")
    pp = tt.get(verdict["promoted_model"], m3)["params"]
    rc.append(f"- promoted {verdict['promoted_model']} seed {verdict['best_seed']} · params {pp/1e6:.2f}M · INT8 {mm['int8_mib']:.3f} MiB · CPU p50/p99 {li['p50_ms']:.2f}/{li['p99_ms']:.2f} ms · INT8 cos max_abs_err {k2['parity_max_abs_err']:.5f}")
    rc.append(f"- KG-1 {'PASS' if k1['PASS'] else 'FAIL'} (hard lift {fmt(k1['hard_lift_vs_B0'])} vs B0 {fmt(b0['hard_slice_auroc'])}) · KG-2 {'PASS' if k2['PASS'] else 'FAIL'} · KG-3 {'PASS' if k3['PASS'] else 'FAIL'} (shuffled null {fmt(k3['shuffled_null_hard_auroc'])})")
    rc.append(f"- 3x -I {k3.get('tests_3xI', 'pending')} · audit-check --safety-scan {k3.get('audit_check', 'pending')} · R5 corrupt-SHA {k3.get('corrupted_sha_fail_closed', 'pending')} · live smoke {k3.get('live_smoke', 'pending')}")
    rc.append(f"- INT8 sha256 {mm['int8_sha256']}")
    rc.append(f"- fp32 sha256 {mm['fp32_sha256']}")
    rc.append("- weights: hf-releases/aletheia-micromodels/m3-operator-fingerprint/ under user home · WEIGHTS=0 in expedition · advisory only, Tier-0 veto intact")
    with open(os.path.join(scratch, "M3B_OPERATOR_TRAIN_RECEIPT.md"), "w", encoding="utf-8") as fh:
        fh.write("\n".join(rc) + "\n")


# --- main ------------------------------------------------------------------

def main() -> None:
    if "--report-only" in sys.argv:
        write_report(json.loads(safe_read_bytes(os.path.join(here(), "STAGE_M3_VERDICT.json")).decode("utf-8")))
        print("[report] STAGE_M3_REPORT.md + scratch/M3B_OPERATOR_TRAIN_RECEIPT.md written", flush=True)
        return
    if "--record-checks" in sys.argv:
        i = sys.argv.index("--record-checks")
        checks = json.loads(sys.argv[i + 1])
        vpath = os.path.join(here(), "STAGE_M3_VERDICT.json")
        verdict = json.loads(safe_read_bytes(vpath).decode("utf-8"))
        verdict["kg3"].update(checks)
        verdict["kg3"]["PASS"] = (verdict["kg3"]["shuffled_null_collapses"]
                                  and verdict["kg3"]["shuffled_null_fails_kg1"]
                                  and checks.get("tests_3xI") == "PASS"
                                  and checks.get("audit_check") == "PASS"
                                  and checks.get("corrupted_sha_fail_closed") == "PASS"
                                  and checks.get("live_smoke") == "PASS")
        with open(vpath, "w", encoding="utf-8") as fh:
            json.dump(verdict, fh, indent=1, sort_keys=True)
            fh.write("\n")
        write_report(verdict)
        print("[record-checks] kg3 updated:", json.dumps(verdict["kg3"]), flush=True)
        return

    import resource
    t_start = time.time()
    rows, man = load_corpus()
    anchors = load_anchors(man)
    integrity = verify_anchor_pairs(rows, anchors)
    anch = split_anchors(anchors)
    pairs_by_split = {s: [r for r in rows if r["split"] == s] for s in ("train", "val", "test")}
    pidx = {s: pair_index(pairs_by_split[s], anch[s]) for s in ("train", "val", "test")}
    print("[data]", json.dumps(integrity), flush=True)

    results = {}
    # B0 lexical null
    lex = LexicalNull(anch["train"])
    b0_scores = {}
    for s in ("val", "test"):
        b0_scores[s] = np.array([lex.pair_score(r["text_a"], r["text_b"]) for r in pairs_by_split[s]])
    b0_sim = lex.retrieval_matrix(anch["test"], anch["train"])
    hb = np.array([t == "cross_domain_bridge" for t in pidx["val"]["types"]])
    hh = np.array([t == "hard_smuggling_neg" for t in pidx["val"]["types"]])
    b0_hard_t, _ = best_threshold(b0_scores["val"][hb | hh], pidx["val"]["y"][hb | hh])
    results["B0_bm25_tfidf"] = evaluate_full("B0_bm25_tfidf", pidx, b0_scores, b0_sim, anch, b0_hard_t)
    tfidf_sim = lex.retrieval_matrix(anch["test"], anch["train"], "tfidf")
    results["B0_bm25_tfidf"]["tfidf_overall_auroc"] = auroc(
        np.array([lex.pair_score(r["text_a"], r["text_b"], "tfidf") for r in pairs_by_split["test"]
                  if r["label"] == 1]),
        np.array([lex.pair_score(r["text_a"], r["text_b"], "tfidf") for r in pairs_by_split["test"]
                  if r["label"] == 0]))
    results["B0_bm25_tfidf"]["tfidf_hard_slice_auroc"] = auroc(
        np.array([lex.pair_score(r["text_a"], r["text_b"], "tfidf") for r in pairs_by_split["test"]
                  if r["pair_type"] == "cross_domain_bridge"]),
        np.array([lex.pair_score(r["text_a"], r["text_b"], "tfidf") for r in pairs_by_split["test"]
                  if r["pair_type"] == "hard_smuggling_neg"]))
    results["B0_bm25_tfidf"]["tfidf_recall_at_5"] = retrieval_metrics(
        tfidf_sim, np.array([a["op"] for a in anch["test"]]), np.array([a["op"] for a in anch["train"]]))["recall_at_5"]
    check(abs(results["B0_bm25_tfidf"]["overall_auroc"] - man["lexical_null_baseline_test"]["bm25"]["overall_test_auroc"]) <= 1e-3,
          "B0 BM25 overall AUROC does not reproduce M3a null")
    check(abs(results["B0_bm25_tfidf"]["hard_slice_auroc"] - man["lexical_null_baseline_test"]["bm25"]["hard_slice_auroc"]) <= 1e-3,
          "B0 BM25 hard AUROC does not reproduce M3a null")
    print("[B0]", json.dumps(results["B0_bm25_tfidf"]), flush=True)

    # TF-IDF fit on train ONLY (shared by B1/B2)
    tfidf = om.Tfidf().fit([a["text"] for a in anch["train"]])
    X = {s: om.sp_to_torch(tfidf.transform([a["text"] for a in anch[s]])) for s in ("train", "val", "test")}
    print(f"[tfidf] dim={tfidf.dim} (char {len(tfidf.char_vocab)} + word {len(tfidf.word_vocab)})", flush=True)

    def b1_val(model):
        z = sparse_embed(model, X["val"], "b1")["z"]
        pi = pidx["val"]
        sc = np.sum(z[pi["ia"]] * z[pi["ib"]], axis=1)
        return pair_metrics(pi, sc, None)["hard_slice_auroc"]

    b1 = b1_train(tfidf, X["train"], pidx["train"], b1_val)
    b1["X"] = X
    b1_ev = neural_eval("b1", b1, anch, pidx, anch["train"])
    b1_hard_t, _ = best_threshold(b1_ev["val_scores"][hb | hh], pidx["val"]["y"][hb | hh])
    results["B1_linear_siamese"] = evaluate_full("B1_linear_siamese", pidx,
                                                 {"val": b1_ev["val_scores"], "test": b1_ev["test_scores"]},
                                                 b1_ev["retrieval_sim"], anch, b1_hard_t)
    results["B1_linear_siamese"]["params"] = om.count_params(b1["model"])
    results["B1_linear_siamese"]["val_hard_auroc_selection"] = b1["val_hard_auroc"]
    print("[B1]", json.dumps(results["B1_linear_siamese"]), flush=True)

    def b2_val(model):
        z = sparse_embed(model, X["val"], "b2")["z"]
        pi = pidx["val"]
        sc = np.sum(z[pi["ia"]] * z[pi["ib"]], axis=1)
        return pair_metrics(pi, sc, None)["hard_slice_auroc"]

    b2 = b2_train(tfidf, X["train"], pidx["train"], anch["train"], b2_val)
    b2["X"] = X
    b2_ev = neural_eval("b2", b2, anch, pidx, anch["train"])
    b2_hard_t, _ = best_threshold(b2_ev["val_scores"][hb | hh], pidx["val"]["y"][hb | hh])
    results["B2_domain_adversarial_mlp"] = evaluate_full("B2_domain_adversarial_mlp", pidx,
                                                         {"val": b2_ev["val_scores"], "test": b2_ev["test_scores"]},
                                                         b2_ev["retrieval_sim"], anch, b2_hard_t)
    results["B2_domain_adversarial_mlp"]["params"] = om.count_params(b2["model"])
    results["B2_domain_adversarial_mlp"]["val_hard_auroc_selection"] = b2["val_hard_auroc"]
    print("[B2]", json.dumps(results["B2_domain_adversarial_mlp"]), flush=True)

    # M3, 3 seeds
    vocab = om.CharVocab().fit([a["text"] for a in anch["train"]])
    print(f"[m3 vocab] n_chars={len(vocab.itos)}", flush=True)
    m3_runs = []
    for seed in SEEDS:
        def m3_val(model, seed=seed):
            out = m3_embed_texts(model, vocab, [a["text"] for a in anch["val"]])
            pi = pidx["val"]
            sc = np.sum(out["z"][pi["ia"]] * out["z"][pi["ib"]], axis=1)
            return pair_metrics(pi, sc, None)["hard_slice_auroc"]
        trained = m3_train(anch["train"], pidx["train"], vocab, m3_val, seed)
        ev = neural_eval("m3", trained, anch, pidx, anch["train"])
        hard_t, _ = best_threshold(ev["val_scores"][hb | hh], pidx["val"]["y"][hb | hh])
        metrics = evaluate_full(f"M3_seed{seed}", pidx,
                                {"val": ev["val_scores"], "test": ev["test_scores"]},
                                ev["retrieval_sim"], anch, hard_t)
        metrics["params"] = trained["params"]
        metrics["seed"] = seed
        metrics["epochs_run"] = trained["epochs_run"]
        metrics["val_hard_auroc_selection"] = trained["val_hard_auroc"]
        m3_runs.append({"trained": trained, "ev": ev, "metrics": metrics, "hard_t": hard_t})
        print(f"[M3 seed {seed}]", json.dumps(metrics), flush=True)

    def mean_std(key):
        vals = [r["metrics"][key] for r in m3_runs if r["metrics"].get(key) is not None]
        return (float(np.mean(vals)), float(np.std(vals))) if vals else (None, None)

    m3_mean = {"model": "M3_operator_fingerprint"}
    for k in ("overall_auroc", "overall_pr_auc", "hard_slice_auroc", "hard_slice_f1",
              "recall_at_1", "recall_at_5", "mrr", "pearson_r_neg_all", "pearson_r_neg_hard"):
        m, s = mean_std(k)
        m3_mean[k] = m
        m3_mean[k + "_std"] = s
    m3_mean["params"] = m3_runs[0]["metrics"]["params"]
    results["M3_operator_fingerprint"] = m3_mean

    # honest val-winner promotion across B1/B2/M3 seeds
    candidates = [("b1", "B1_linear_siamese", b1, results["B1_linear_siamese"]["val_hard_auroc_selection"], None)]
    candidates.append(("b2", "B2_domain_adversarial_mlp", b2, results["B2_domain_adversarial_mlp"]["val_hard_auroc_selection"], None))
    for r in m3_runs:
        candidates.append(("m3", f"M3_seed{r['metrics']['seed']}", r["trained"],
                           r["metrics"]["val_hard_auroc_selection"], r))
    win_kind, win_name, win_trained, win_val, win_run = max(candidates, key=lambda c: c[3])
    print(f"[promote] {win_name} val_hard_auroc={win_val:.4f}", flush=True)

    if win_kind == "m3":
        win_ev = win_run["ev"]
        win_hard_t = win_run["hard_t"]
        win_test_metrics = win_run["metrics"]
    else:
        win_ev = neural_eval(win_kind, win_trained, anch, pidx, anch["train"])
        win_hard_t, _ = best_threshold(win_ev["val_scores"][hb | hh], pidx["val"]["y"][hb | hh])
        win_test_metrics = evaluate_full(win_name, pidx,
                                         {"val": win_ev["val_scores"], "test": win_ev["test_scores"]},
                                         win_ev["retrieval_sim"], anch, win_hard_t)

    # calibration on val (winner)
    pi_val = pidx["val"]
    easy_val = np.array([t == "easy_neg" for t in pi_val["types"]])
    cal = calibrate(win_ev["val_scores"], pi_val, win_ev["val_scores"][easy_val])
    # winner test verdict distribution
    ztest = win_ev["z"]["test"]
    pi_test = pidx["test"]
    cos_test = win_ev["test_scores"]
    if win_kind == "b1":
        idx_z = win_ev["z"]["train"]
        op_pred_test = np.array([a["op"] for a in anch["train"]])[np.argmax(ztest @ idx_z.T, axis=1)]
        conf_test = np.ones(len(ztest))
        op_a = op_pred_test[pi_test["ia"]]
        op_b = op_pred_test[pi_test["ib"]]
        conf_a = conf_b = conf_test
    else:
        op_probs = win_ev["anchor_out"]["test"]["op_probs"]
        op_pred_test = win_ev["anchor_out"]["test"]["op_pred"]
        op_a = op_pred_test[pi_test["ia"]]
        op_b = op_pred_test[pi_test["ib"]]
        conf_a = op_probs[pi_test["ia"]].max(1)
        conf_b = op_probs[pi_test["ib"]].max(1)
    vd = verdicts(cos_test, op_a, op_b, conf_a, conf_b, cal)
    vd_dist = dict(Counter(vd))

    # per-example test predictions keyed by example_id (zero positional coupling)
    pred_rows, seen_ids = [], set()
    for r, sc in zip(pairs_by_split["test"], cos_test):
        check(r["id"] not in seen_ids, f"duplicate test id {r['id']}")
        seen_ids.add(r["id"])
        pred_rows.append({"id": r["id"], "y_true": int(r["label"]), "score": float(sc),
                          "pair_type": r["pair_type"], "lexical_jaccard": float(r["lexical_jaccard"])})
    check(len(pred_rows) == 464 and len(seen_ids) == 464, "test prediction count != 464")
    pred_path = os.path.join(here(), "test_predictions_promoted.json")
    with open(pred_path, "w", encoding="utf-8") as fh:
        json.dump({"model": win_name, "split": "test", "predictions": pred_rows}, fh, indent=1)
        fh.write("\n")
    pred_sha = hashlib.sha256(safe_read_bytes(pred_path)).hexdigest()

    # INT8 export of winner
    fp32_state = {k: v.detach().clone() for k, v in win_trained["model"].state_dict().items()}
    qstate = om.quantize_state(fp32_state)
    dq = om.dequantize_state(qstate)
    if win_kind == "m3":
        qmodel = om.OperatorFingerprint(len(win_trained["vocab"].itos))
    elif win_kind == "b1":
        qmodel = om.LinearSiamese(tfidf.dim, 64)
    else:
        qmodel = om.DomainAdvMLP(tfidf.dim, 160, 64)
    qmodel.load_state_dict(dq)
    qmodel.eval()
    win_trained["qstate"] = qstate
    win_trained["params"] = om.count_params(qmodel)
    payload = build_payload(win_kind, win_trained, tfidf, anch, cal, qmodel)

    # parity FP32 vs INT8 cosine on test pairs
    if win_kind == "m3":
        q_ev = neural_eval("m3", {"model": qmodel, "vocab": win_trained["vocab"]}, anch, pidx, anch["train"])
        f_ev = win_ev
    else:
        q_ev = neural_eval(win_kind, {"model": qmodel, "X": X}, anch, pidx, anch["train"])
        f_ev = win_ev
    parity_err = float(np.abs(f_ev["test_scores"] - q_ev["test_scores"]).max())
    if win_kind == "b1":
        idx_z = q_ev["z"]["train"]
        qop = np.array([a["op"] for a in anch["train"]])[np.argmax(q_ev["z"]["test"] @ idx_z.T, axis=1)]
        qconf_a = qconf_b = np.ones(len(cos_test))
        qop_a, qop_b = qop[pi_test["ia"]], qop[pi_test["ib"]]
    else:
        qop = q_ev["anchor_out"]["test"]["op_pred"]
        qprobs = q_ev["anchor_out"]["test"]["op_probs"]
        qop_a, qop_b = qop[pi_test["ia"]], qop[pi_test["ib"]]
        qconf_a, qconf_b = qprobs[pi_test["ia"]].max(1), qprobs[pi_test["ib"]].max(1)
    qvd = verdicts(q_ev["test_scores"], qop_a, qop_b, qconf_a, qconf_b, cal)
    verdict_agree = float(np.mean(np.array(vd) == np.array(qvd)))
    op_agree = float(np.mean(op_pred_test == qop))

    mdir = model_dir()
    os.makedirs(mdir, exist_ok=True)
    int8_path = os.path.join(mdir, "m3_operator_fingerprint_int8.pt")
    fp32_path = os.path.join(mdir, "m3_operator_fingerprint_fp32.pt")
    torch.save(payload, int8_path)
    fp32_payload = dict(payload)
    fp32_payload["qstate"] = fp32_state
    torch.save(fp32_payload, fp32_path)
    int8_raw = safe_read_bytes(int8_path)
    fp32_raw = safe_read_bytes(fp32_path)
    int8_sha = hashlib.sha256(int8_raw).hexdigest()
    fp32_sha = hashlib.sha256(fp32_raw).hexdigest()
    int8_bytes = len(int8_raw)
    int8_mib = int8_bytes / (1024 * 1024)

    texts_test = [a["text"] for a in anch["test"]]
    voc_or_tf = win_trained["vocab"] if win_kind == "m3" else tfidf
    lat_int8 = benchmark_latency(win_kind, qmodel, voc_or_tf, texts_test)
    lat_fp32 = benchmark_latency(win_kind, win_trained["model"], voc_or_tf, texts_test)

    # shuffled-label null (M3 recipe, permuted pair + operator labels)
    def null_val(model):
        out = m3_embed_texts(model, vocab, [a["text"] for a in anch["val"]])
        pi = pidx["val"]
        sc = np.sum(out["z"][pi["ia"]] * out["z"][pi["ib"]], axis=1)
        return pair_metrics(pi, sc, None)["hard_slice_auroc"]
    null_trained = m3_train(anch["train"], pidx["train"], vocab, null_val, 42, epochs=20, shuffle_labels=True)
    null_ev = neural_eval("m3", null_trained, anch, pidx, anch["train"])
    null_hard = pair_metrics(pidx["test"], null_ev["test_scores"], None)["hard_slice_auroc"]
    null_overall = pair_metrics(pidx["test"], null_ev["test_scores"], None)["overall_auroc"]

    # kill gates
    b0_hard = results["B0_bm25_tfidf"]["hard_slice_auroc"]
    b0_r5 = results["B0_bm25_tfidf"]["recall_at_5"]
    kg1 = {
        "hard_auroc": win_test_metrics["hard_slice_auroc"],
        "overall_auroc": win_test_metrics["overall_auroc"],
        "hard_lift_vs_B0": win_test_metrics["hard_slice_auroc"] - b0_hard,
        "recall_at_5": win_test_metrics["recall_at_5"],
        "b0_recall_at_5": b0_r5,
        "hard_auroc_gate_met": win_test_metrics["hard_slice_auroc"] >= 0.78,
        "overall_auroc_gate_met": win_test_metrics["overall_auroc"] >= 0.80,
        "hard_lift_gate_met": (win_test_metrics["hard_slice_auroc"] - b0_hard) >= 0.70,
        "recall5_clear_win_met": win_test_metrics["recall_at_5"] >= b0_r5 + 0.05,
    }
    kg1["PASS"] = all(kg1[k] for k in ("hard_auroc_gate_met", "overall_auroc_gate_met",
                                       "hard_lift_gate_met", "recall5_clear_win_met"))
    kg2 = {"int8_mib": int8_mib, "size_gate_met": int8_mib <= 20.0,
           "size_target_met": int8_mib <= 15.0,
           "p99_ms": lat_int8["p99_ms"], "latency_gate_met": lat_int8["p99_ms"] <= 15.0,
           "latency_target_met": lat_int8["p99_ms"] < 10.0,
           "parity_max_abs_err": parity_err, "parity_verdict_agreement": verdict_agree,
           "parity_op_agreement": op_agree,
           "parity_gate_met": (parity_err <= 0.03 and verdict_agree >= 0.98),
           "gpu_used": False}
    kg2["PASS"] = kg2["size_gate_met"] and kg2["latency_gate_met"] and kg2["parity_gate_met"]
    kg3 = {"shuffled_null_hard_auroc": null_hard, "shuffled_null_overall_auroc": null_overall,
           "shuffled_null_collapses": null_hard < 0.60,
           "shuffled_null_fails_kg1": null_hard < 0.78,
           "int8_sha256": int8_sha, "fp32_sha256": fp32_sha,
           "tests_3xI": "pending", "audit_check": "pending",
           "corrupted_sha_fail_closed": "pending", "live_smoke": "pending"}
    kg3["PASS"] = kg3["shuffled_null_collapses"] and kg3["shuffled_null_fails_kg1"]

    manifest = {"model": "aletheia-operator-fingerprint", "stage": "M3b",
                "int8_file": "m3_operator_fingerprint_int8.pt", "int8_sha256": int8_sha,
                "int8_bytes": int8_bytes, "fp32_file": "m3_operator_fingerprint_fp32.pt",
                "fp32_sha256": fp32_sha, "quantization": "weight-only symmetric per-channel INT8",
                "arch": win_kind, "meta": payload["meta"]}
    with open(os.path.join(mdir, "model_manifest.json"), "w", encoding="utf-8") as fh:
        json.dump(manifest, fh, indent=1, sort_keys=True)
        fh.write("\n")
    sums = f"{int8_sha}  m3_operator_fingerprint_int8.pt\n{fp32_sha}  m3_operator_fingerprint_fp32.pt\n"
    with open(os.path.join(mdir, "SHA256SUMS"), "w", encoding="utf-8") as fh:
        fh.write(sums)

    peak_ram_gib = resource.getrusage(resource.RUSAGE_SELF).ru_maxrss / (1024 * 1024)
    verdict = {
        "schema_version": "m3-operator-fingerprint-stage-m3b-v1", "stage": "M3b",
        "model": "aletheia-operator-fingerprint", "cpu_only": True, "cuda_visible_devices": "",
        "data_integrity": integrity, "vocab_fit_split": "train",
        "test_table": results, "m3_per_seed": [r["metrics"] for r in m3_runs],
        "promoted_model": win_name, "promoted_arch": win_kind,
        "best_seed": win_trained.get("seed"), "promoted_val_hard_auroc": win_val,
        "promoted_test_metrics": win_test_metrics,
        "calibration": cal, "test_verdict_distribution": vd_dist,
        "kg1": kg1, "kg2": kg2, "kg3": kg3,
        "latency_fp32": lat_fp32, "latency_int8": lat_int8,
        "int8_parity": {"max_abs_err": parity_err, "verdict_agreement": verdict_agree,
                        "op_agreement": op_agree},
        "shuffled_null": {"hard_auroc": null_hard, "overall_auroc": null_overall},
        "test_predictions_file": "test_predictions_promoted.json", "test_predictions_sha256": pred_sha,
        "peak_ram_gib": peak_ram_gib, "ram_guard_met": peak_ram_gib < 1.5,
        "model_manifest": {"int8_sha256": int8_sha, "fp32_sha256": fp32_sha,
                           "int8_bytes": int8_bytes, "int8_mib": int8_mib},
        "elapsed_sec": round(time.time() - t_start, 1),
    }
    with open(os.path.join(here(), "STAGE_M3_VERDICT.json"), "w", encoding="utf-8") as fh:
        json.dump(verdict, fh, indent=1, sort_keys=True)
        fh.write("\n")
    write_report(verdict)
    print("[KG1]", json.dumps(kg1), flush=True)
    print("[KG2]", json.dumps(kg2), flush=True)
    print("[KG3]", json.dumps(kg3), flush=True)
    print(f"[done] peak_ram_gib={peak_ram_gib:.3f} elapsed={verdict['elapsed_sec']}s", flush=True)
    check(peak_ram_gib < 1.5, f"RAM guard breached: {peak_ram_gib:.3f} GiB")
    check(kg1["PASS"] and kg2["PASS"] and kg3["PASS"], "one or more kill gates FAILED (see STAGE_M3_VERDICT.json)")


if __name__ == "__main__":
    main()
