#!/usr/bin/env python3
"""Clean-slate M3b v2 trainer for aletheia-operator-fingerprint (Track S254 / EXP-Q122).
CPU-only; char 3-5 + domain-stripped token TF-IDF fit on train anchors ONLY; 4-model
ablation (B0 lexical null, B1 linear siamese, B2 domain-adv MLP, M3 residual-MLP d=64
sphere) + arch-matched R5 shuffled-label null; ID-aligned test metrics. Law-3 honest
promotion: exports the genuine val winner (max val hard + overall AUROC) among B1/B2/M3
as INT8, never a hardcoded architecture. Import-safe: operator_infer.py /
test_operator_fingerprint.py reuse this module. Zero bare asserts.
"""
from __future__ import annotations
import hashlib, io, json, os, re, time, zlib
os.environ["CUDA_VISIBLE_DEVICES"] = ""
os.environ.setdefault("OMP_NUM_THREADS", "4")
os.environ.setdefault("MKL_NUM_THREADS", "4")
import numpy as np
import torch
import torch.nn as nn
import torch.nn.functional as F
torch.set_num_threads(4)

HERE = os.path.dirname(os.path.abspath(__file__))
REL = os.path.join(os.path.expanduser("~"), "hf-releases", "aletheia-micromodels", "m3-operator-fingerprint")
DATA = os.path.join(REL, "data", "operator_pairs.jsonl")
CHAR_B, TOK_B, D_OUT = 2048, 1024, 64
D_IN = CHAR_B + TOK_B
SEEDS, EPOCHS, BATCH, M_HARD = [42, 137, 2026], 20, 64, 0.45
STOP = frozenset(("portal track sop exp aletheia stage report wave pass added folding folds council "
                  "family breakthrough production runbook agents skill docs expedition subtracks claude "
                  "architect grok mistral malecns continual poloidal launches institutionalizes "
                  "hardening sibling preprints").split())
TOK_RE = re.compile(r"[a-z][a-z_]{2,}")

def check(cond, msg):
    if not cond:
        raise RuntimeError(msg)

def sha256(b):
    return hashlib.sha256(b).hexdigest()

def safe_read(path, cap=64_000_000):
    fd = os.open(path, os.O_RDONLY | getattr(os, "O_NOFOLLOW", 0))
    with os.fdopen(fd, "rb") as fh:
        raw = fh.read(cap + 1)
    check(len(raw) <= cap, f"input too large: {path}")
    return raw

def anchor_id(text):
    return "a" + sha256(text.encode("utf-8"))[:12]

def featurize_raw(texts):
    X = np.zeros((len(texts), D_IN), dtype=np.float32)
    for i, t in enumerate(texts):
        t = t.lower()
        grams = np.asarray([zlib.crc32(t[k:k + n].encode("utf-8")) % CHAR_B
                            for n in (3, 4, 5) for k in range(len(t) - n + 1)], dtype=np.int64)
        X[i, :CHAR_B] = np.bincount(grams, minlength=CHAR_B)
        toks = np.asarray([zlib.crc32(w.encode("utf-8")) % TOK_B
                           for w in TOK_RE.findall(t) if w not in STOP], dtype=np.int64)
        X[i, CHAR_B:] = np.bincount(toks, minlength=TOK_B)
    return np.log1p(X)

def fit_tfidf(raw, train_mask):
    df = (raw[train_mask] > 0).sum(0).astype(np.float64)
    idf = (np.log((1.0 + float(train_mask.sum())) / (1.0 + df)) + 1.0).astype(np.float32)
    X = raw * idf
    X /= np.maximum(np.linalg.norm(X, axis=1, keepdims=True), 1e-9)
    return X, idf

def auroc(y, s):
    y, s = np.asarray(y), np.asarray(s, dtype=np.float64)
    p = y == 1
    if p.all() or (~p).all():
        return float("nan")
    order = np.argsort(s, kind="mergesort")
    _, inv, cnt = np.unique(s[order], return_inverse=True, return_counts=True)
    ends = np.cumsum(cnt)
    ranks = np.empty(len(s))
    ranks[order] = ((ends - cnt + ends - 1) / 2.0 + 1.0)[inv]
    return float((ranks[p].sum() - p.sum() * (p.sum() + 1) / 2) / (p.sum() * (~p).sum()))

def pr_auc(y, s):
    ys = np.asarray(y)[np.argsort(-np.asarray(s), kind="mergesort")]
    prec = np.cumsum(ys) / np.arange(1, len(ys) + 1)
    return float(prec[ys == 1].sum() / max(int(np.sum(ys)), 1))

def f1_at(y, s, t):
    pred, y = np.asarray(s) >= t, np.asarray(y)
    tp = int((pred & (y == 1)).sum()); fp = int((pred & (y == 0)).sum()); fn = int((~pred & (y == 1)).sum())
    return 2 * tp / max(2 * tp + fp + fn, 1)

def best_f1(y, s):
    best = (-1.0, 0.5)
    for t in np.unique(np.asarray(s)):
        f = f1_at(y, s, float(t))
        if f > best[0]:
            best = (f, float(t))
    return best

class GRL(torch.autograd.Function):
    @staticmethod
    def forward(ctx, x, lam):
        ctx.lam = lam
        return x.view_as(x)
    @staticmethod
    def backward(ctx, g):
        return -ctx.lam * g, None

class B1(nn.Module):
    def __init__(self):
        super().__init__(); self.proj = nn.Linear(D_IN, D_OUT)
    def forward(self, x):
        return F.normalize(self.proj(x), dim=1)

class B2(nn.Module):
    def __init__(self, n_dom):
        super().__init__()
        self.enc = nn.Sequential(nn.Linear(D_IN, 160), nn.ReLU(), nn.Linear(160, D_OUT))
        self.dom = nn.Linear(D_OUT, n_dom)
    def forward(self, x, lam=0.0):
        z = F.normalize(self.enc(x), dim=1)
        return z, self.dom(GRL.apply(z, lam))

class ResBlock(nn.Module):
    def __init__(self, d):
        super().__init__(); self.f = nn.Sequential(nn.Linear(d, d), nn.ReLU(), nn.Linear(d, d))
    def forward(self, x):
        return F.relu(x + self.f(x))

class M3(nn.Module):
    def __init__(self, n_op=16):
        super().__init__()
        self.inp = nn.Sequential(nn.Linear(D_IN, 256), nn.ReLU())
        self.res = nn.Sequential(ResBlock(256), ResBlock(256))
        self.bott = nn.Linear(256, D_OUT); self.op = nn.Linear(D_OUT, n_op)
    def forward(self, x):
        z = F.normalize(self.bott(self.res(self.inp(x))), dim=1)
        return z, self.op(z)

def quantize_state(state):
    q, f32 = {}, {}
    for k, v in state.items():
        if v.ndim == 2:
            sc = v.abs().amax(dim=1).clamp(min=1e-8) / 127.0
            q[k] = {"q": torch.round(v / sc[:, None]).clamp(-127, 127).to(torch.int8), "s": sc}
        else:
            f32[k] = v
    return q, f32

def dequantize_state(q, f32):
    return {**{k: v["q"].float() * v["s"][:, None] for k, v in q.items()}, **f32}

def build_model(arch, meta):
    if arch == "b1_linear_siamese":
        return B1()
    if arch == "b2_domain_adv_mlp":
        return B2(n_dom=len(meta["domains"]))
    if arch == "m3b_resmlp":
        return M3(n_op=len(meta["classes"]))
    raise RuntimeError(f"unknown checkpoint arch: {arch}")

def load_bundle(mdir=REL, int8=True):
    man = json.loads(safe_read(os.path.join(mdir, "model_manifest.json"), 1_000_000).decode("utf-8"))
    key = "int8" if int8 else "fp32"
    raw = safe_read(os.path.join(mdir, man[key + "_file"]))
    check(sha256(raw) == man[key + "_sha256"], f"checkpoint SHA-256 mismatch ({key})")
    p = torch.load(io.BytesIO(raw), map_location="cpu", weights_only=True)
    check(p["arch"] == man["arch"], "checkpoint arch does not match manifest")
    state = dequantize_state(p["qstate"], p["f32"]) if int8 else p["state"]
    model = build_model(p["arch"], p["meta"])
    model.load_state_dict(state); model.eval()
    bundle = {"model": model, "arch": p["arch"], "idf": p["idf"].numpy(), "meta": p["meta"],
              "sha": sha256(raw), "index": p["index"]}
    if p["arch"] != "m3b_resmlp":
        iz, iop = p["index"]["z"], p["index"]["ops"]
        cents = []
        for c in range(len(p["meta"]["classes"])):
            rows = iz[iop == c]
            check(len(rows) > 0, f"no train anchors for operator class {c}")
            cents.append(F.normalize(rows.mean(0), dim=0))
        bundle["centroids"] = torch.stack(cents)
    return bundle

def embed_texts(bundle, texts):
    X = featurize_raw(texts) * bundle["idf"]
    X /= np.maximum(np.linalg.norm(X, axis=1, keepdims=True), 1e-9)
    with torch.no_grad():
        xt = torch.from_numpy(X)
        if bundle["arch"] == "b1_linear_siamese":
            z = bundle["model"](xt)
            probs = torch.softmax(z @ bundle["centroids"].t() / 0.1, dim=1)
        elif bundle["arch"] == "b2_domain_adv_mlp":
            z, _ = bundle["model"](xt, 0.0)
            probs = torch.softmax(z @ bundle["centroids"].t() / 0.1, dim=1)
        else:
            z, logits = bundle["model"](xt)
            probs = torch.softmax(logits, dim=1)
    return z.numpy(), probs.numpy()

def load_data():
    pairs = [json.loads(l) for l in safe_read(DATA).decode("utf-8").splitlines() if l.strip()]
    meta = {}
    for p in pairs:
        for side in ("a", "b"):
            t = p["text_" + side]
            m = {"op": p["operator_class_" + side], "dom": p["domain_" + side],
                 "split": p["split"], "src": p["source_" + side]}
            if t in meta:
                check(meta[t] == m, f"anchor metadata conflict at {p['id']}")
            else:
                meta[t] = m
    texts = list(meta); tix = {t: i for i, t in enumerate(texts)}
    classes = sorted({m["op"] for m in meta.values()}); domains = sorted({m["dom"] for m in meta.values()})
    coi = {c: i for i, c in enumerate(classes)}; doi = {d: i for i, d in enumerate(domains)}
    return dict(pairs=pairs, texts=texts, classes=classes, domains=domains,
                aop=np.array([coi[meta[t]["op"]] for t in texts]),
                adom=np.array([doi[meta[t]["dom"]] for t in texts]),
                asplit=np.array([meta[t]["split"] for t in texts]), asrc=[meta[t]["src"] for t in texts],
                ia=np.array([tix[p["text_a"]] for p in pairs]), ib=np.array([tix[p["text_b"]] for p in pairs]),
                y=np.array([p["label"] for p in pairs], dtype=np.float32),
                pt=[p["pair_type"] for p in pairs],
                jac=np.array([p["lexical_jaccard"] for p in pairs], dtype=np.float32),
                psplit=np.array([p["split"] for p in pairs]), ids=[p["id"] for p in pairs])

def train_model(kind, T, seed, n_dom, shuffle_labels=False):
    torch.manual_seed(seed); rng = np.random.default_rng(seed)
    y = T["y"].numpy().copy(); tr = T["tr"].numpy()
    if shuffle_labels:
        y[tr] = y[tr][np.random.default_rng(999).permutation(int(tr.sum()))]
    yt = torch.from_numpy(y)
    model = {"b1": B1, "b2": lambda: B2(n_dom), "m3": M3}[kind]()
    opt = torch.optim.Adam(model.parameters(), lr=2e-3 if kind == "b1" else 1e-3, weight_decay=1e-4)
    tr_idx = np.flatnonzero(tr)
    for ep in range(EPOCHS):
        lam = 2.0 / (1.0 + np.exp(-10.0 * ep / EPOCHS)) - 1.0
        perm = rng.permutation(len(tr_idx))
        for s in range(0, len(perm), BATCH):
            gi = torch.from_numpy(tr_idx[perm[s:s + BATCH]])
            a, b = T["ia"][gi], T["ib"][gi]
            u, inv = torch.unique(torch.cat([a, b]), return_inverse=True)
            n = len(a)
            out = model(T["X"][u], lam) if kind == "b2" else model(T["X"][u])
            z = out if kind == "b1" else out[0]
            cos = (z[inv[:n]] * z[inv[n:]]).sum(1)
            yy, hh = yt[gi], T["hard"][gi]
            loss = (yy * (1 - cos) ** 2 + (1 - yy) * torch.relu(cos - 0.2) ** 2 * (1 + hh)).mean()
            if kind == "b2":
                loss = loss + 0.3 * F.cross_entropy(out[1], T["dom"][u])
            if kind == "m3":
                loss = loss + 0.3 * F.cross_entropy(out[1], T["op"][u])
                logits = z @ z.t() / 0.1
                logits.fill_diagonal_(-1e9)
                tgt = torch.zeros_like(logits); pm = yy == 1
                tgt[inv[:n][pm], inv[n:][pm]] = 1.0; tgt[inv[n:][pm], inv[:n][pm]] = 1.0
                rows = tgt.sum(1) > 0
                if rows.any():
                    lp = F.log_softmax(logits, dim=1)
                    loss = loss + 0.5 * (-(lp[rows] * tgt[rows]).sum(1) / tgt[rows].sum(1)).mean()
                hp = hh == 1
                if pm.any() and hp.any():
                    loss = loss + 0.5 * torch.relu(M_HARD - (cos[pm][:, None] - cos[hp][None, :])).mean()
                nm = yy == 0
                if nm.any():
                    loss = loss + 0.2 * (T["jac"][gi][nm] * torch.relu(cos[nm]) ** 2).mean()
            opt.zero_grad(); loss.backward(); opt.step()
    return model

@torch.no_grad()
def embed_all(model, X, kind):
    zs = []
    for i in range(0, len(X), 256):
        out = model(X[i:i + 256], 0.0) if kind == "b2" else model(X[i:i + 256])
        zs.append(out if kind == "b1" else out[0])
    return torch.cat(zs)

def pair_cos(Z, ia, ib):
    return (Z[ia] * Z[ib]).sum(1).numpy()

def hard_mask(pt, y):
    pt = np.asarray(pt)
    return ((pt == "cross_domain_bridge") & (np.asarray(y) == 1)) | (pt == "hard_smuggling_neg")

def test_block(y, pt, cos, jac):
    y, cos, hard = np.asarray(y), np.asarray(cos), hard_mask(pt, y)
    neg = y == 0
    r = float(np.corrcoef(cos[neg], np.asarray(jac)[neg])[0, 1]) if neg.sum() > 2 else float("nan")
    return {"overall_auroc": auroc(y, cos), "overall_pr_auc": pr_auc(y, cos),
            "hard_auroc": auroc(y[hard], cos[hard]), "hard_f1_at_0p5": f1_at(y[hard], cos[hard], 0.5),
            "neg_pearson_r": r, "n_pairs": int(len(y)),
            "n_hard_pos": int((y[hard] == 1).sum()), "n_hard_neg": int((y[hard] == 0).sum())}

def main():
    t_start = time.perf_counter()
    d = load_data()
    raw = featurize_raw(d["texts"]); atr = d["asplit"] == "train"
    Xnp, idf = fit_tfidf(raw, atr)
    T = {k: torch.from_numpy(np.asarray(d[k])) for k in ("ia", "ib", "jac", "aop", "adom")}
    T["X"] = torch.from_numpy(Xnp); T["y"] = torch.from_numpy(d["y"])
    T["op"], T["dom"] = T.pop("aop"), T.pop("adom")
    T["tr"] = torch.from_numpy(d["psplit"] == "train")
    T["hard"] = torch.from_numpy((np.asarray(d["pt"]) == "hard_smuggling_neg").astype(np.float32))
    va, te = d["psplit"] == "val", d["psplit"] == "test"
    ia, ib, y, pt, jac = d["ia"], d["ib"], d["y"], d["pt"], d["jac"]
    b0 = (Xnp[ia] * Xnp[ib]).sum(1)
    t_feat = time.perf_counter() - t_start
    runs, cos_test, cos_val = {}, {}, {}
    hv = hard_mask(np.asarray(pt)[va], y[va])
    t_train0 = time.perf_counter()
    for kind in ("b1", "b2", "m3"):
        for seed in SEEDS:
            m = train_model(kind, T, seed, len(d["domains"]))
            Z = embed_all(m, T["X"], kind)
            cv, ct = pair_cos(Z, ia[va], ib[va]), pair_cos(Z, ia[te], ib[te])
            runs[(kind, seed)] = {"val_auroc": auroc(y[va], cv),
                                  "val_hard_auroc": auroc(y[va][hv], cv[hv]),
                                  "params": int(sum(p.numel() for p in m.parameters())),
                                  "state": m.state_dict()}
            cos_val[(kind, seed)], cos_test[(kind, seed)] = cv, ct
    best = {k: max(SEEDS, key=lambda s: runs[(k, s)]["val_auroc"]) for k in ("b1", "b2", "m3")}
    names = {"b1": "B1_linear_siamese", "b2": "B2_domain_adv_mlp", "m3": "M3_operator_fingerprint"}
    archs = {"b1": "b1_linear_siamese", "b2": "b2_domain_adv_mlp", "m3": "m3b_resmlp"}
    val_scores = {k: runs[(k, best[k])]["val_hard_auroc"] + runs[(k, best[k])]["val_auroc"]
                  for k in ("b1", "b2", "m3")}
    wkind = max(val_scores, key=val_scores.get)
    pseed = best[wkind]; prom = cos_test[(wkind, pseed)]
    r5 = train_model(wkind, T, 42, len(d["domains"]), shuffle_labels=True)
    r5_ct = pair_cos(embed_all(r5, T["X"], wkind), ia[te], ib[te])
    t_train = time.perf_counter() - t_train0
    hard_te = hard_mask(np.asarray(pt)[te], y[te])
    models = {"B0_bm25_tfidf": {"params": 0, "test": test_block(y[te], np.asarray(pt)[te], b0[te], jac[te])}}
    for k in ("b1", "b2"):
        s = best[k]
        models[names[k]] = {"seed": s, "params": runs[(k, s)]["params"],
                            "val_auroc": runs[(k, s)]["val_auroc"],
                            "val_hard_auroc": runs[(k, s)]["val_hard_auroc"],
                            "test": test_block(y[te], np.asarray(pt)[te], cos_test[(k, s)], jac[te])}
    models["M3_operator_fingerprint"] = {"promoted_seed": best["m3"], "seeds": {
        str(s): {"val_auroc": runs[("m3", s)]["val_auroc"],
                 "val_hard_auroc": runs[("m3", s)]["val_hard_auroc"],
                 "params": runs[("m3", s)]["params"],
                 "test": test_block(y[te], np.asarray(pt)[te], cos_test[("m3", s)], jac[te])} for s in SEEDS}}
    ta_idx = np.flatnonzero(d["asplit"] == "test")
    wmeta = {"classes": d["classes"], "domains": d["domains"]}
    mp = build_model(archs[wkind], wmeta); mp.load_state_dict(runs[(wkind, pseed)]["state"]); mp.eval()
    Zt = embed_all(mp, T["X"], wkind)[torch.from_numpy(ta_idx)]
    sim = (Zt @ Zt.t()).numpy()
    rel = {i: set() for i in range(len(ta_idx))}
    inv_ta = {int(a): i for i, a in enumerate(ta_idx)}
    for i in np.flatnonzero(te & (y == 1)):
        a, b = inv_ta.get(int(ia[i])), inv_ta.get(int(ib[i]))
        if a is not None and b is not None:
            rel[a].add(b); rel[b].add(a)
    r1, r5l, mrr, ret_rows = [], [], [], []
    for q in range(len(ta_idx)):
        if not rel[q]:
            continue
        order = [int(j) for j in np.argsort(-sim[q], kind="mergesort") if j != q]
        ranks = [r + 1 for r, j in enumerate(order) if j in rel[q]]
        r1.append(float(order[0] in rel[q])); r5l.append(float(any(j in rel[q] for j in order[:5])))
        mrr.append(1.0 / ranks[0])
        ret_rows.append({"row_type": "retrieval", "query_id": anchor_id(d["texts"][ta_idx[q]]),
                         "relevant": sorted(anchor_id(d["texts"][ta_idx[j]]) for j in rel[q]),
                         "ranked": [{"anchor_id": anchor_id(d["texts"][ta_idx[j]]),
                                     "cos": round(float(sim[q, j]), 6)} for j in order]})
    retrieval = {"gallery_size": int(len(ta_idx)), "n_queries": len(r1), "recall_at_1": float(np.mean(r1)),
                 "recall_at_5": float(np.mean(r5l)), "mrr": float(np.mean(mrr)),
                 "definition": "query=test anchor; relevant=test bridge partners; gallery=all unique test anchors"}
    state = runs[(wkind, pseed)]["state"]
    qstate, f32 = quantize_state(state)
    m8 = build_model(archs[wkind], wmeta); m8.load_state_dict(dequantize_state(qstate, f32)); m8.eval()
    Z8 = embed_all(m8, T["X"], wkind)
    c8 = pair_cos(Z8, ia[te], ib[te])
    parity = float(np.max(np.abs(c8 - prom)))
    check(parity <= 0.03, f"INT8 parity {parity} > 0.03")
    c8r = np.array([round(float(v), 6) for v in c8])
    c8vr = np.array([round(float(v), 6) for v in pair_cos(Z8, ia[va], ib[va])])
    thr_f1, thr = best_f1(y[va][hv], c8vr[hv])
    prom_test = test_block(y[te], np.asarray(pt)[te], c8r, jac[te])
    n_params = runs[(wkind, pseed)]["params"]
    tr_a = np.flatnonzero(atr)
    index = {"z": Z8[torch.from_numpy(tr_a)], "ops": torch.from_numpy(d["aop"][tr_a]),
             "sources": [d["asrc"][i] for i in tr_a]}
    meta = {"arch": archs[wkind], "n_chars": D_IN, "d_out": D_OUT, "params": n_params, "seed": pseed,
            "classes": d["classes"], "domains": d["domains"],
            "op_head": "native" if wkind == "m3" else "train_centroid_softmax",
            "calibration": {"t_bridge": thr, "t_unrelated": 0.10, "op_conf_min": 0.35},
            "feature_cfg": {"char_buckets": CHAR_B, "tok_buckets": TOK_B, "ngrams": [3, 4, 5],
                            "token_regex": TOK_RE.pattern, "stoplist": sorted(STOP), "idf_fit": "train anchors only"}}
    fp32_path = os.path.join(REL, "m3_operator_fingerprint_fp32.pt")
    int8_path = os.path.join(REL, "m3_operator_fingerprint_int8.pt")
    torch.save({"arch": archs[wkind], "meta": meta, "state": state, "idf": torch.from_numpy(idf), "index": index}, fp32_path)
    torch.save({"arch": archs[wkind], "meta": meta, "qstate": qstate, "f32": f32,
                "idf": torch.from_numpy(idf), "index": index}, int8_path)
    man = {"schema": "m3-operator-fingerprint-stage-m3b-v2", "arch": archs[wkind],
           "int8_file": os.path.basename(int8_path), "fp32_file": os.path.basename(fp32_path),
           "int8_sha256": sha256(safe_read(int8_path)), "fp32_sha256": sha256(safe_read(fp32_path)),
           "params": n_params, "d_out": D_OUT}
    with open(os.path.join(REL, "model_manifest.json"), "w") as fh:
        json.dump(man, fh, indent=1, sort_keys=True)
    with open(os.path.join(REL, "config.json"), "w") as fh:
        json.dump({"meta": meta, "promoted_model": names[wkind], "promoted_seed": pseed,
                   "hard_f1_threshold": thr,
                   "val_selection": {"criterion": "max(val hard AUROC + val overall AUROC) over best-val seeds",
                                     "scores": {names[k]: val_scores[k] for k in ("b1", "b2", "m3")}}},
                  fh, indent=1, sort_keys=True)
    b1c, b2c = cos_test[("b1", best["b1"])], cos_test[("b2", best["b2"])]
    m3c = cos_test[("m3", best["m3"])]
    te_idx = np.flatnonzero(te)
    with open(os.path.join(REL, "test_predictions_aligned.jsonl"), "w") as fh:
        for j, i in enumerate(te_idx):
            fh.write(json.dumps({"row_type": "pair", "pair_id": d["ids"][i], "y_true": int(y[i]),
                                 "pair_type": pt[i], "lexical_jaccard": round(float(jac[i]), 6),
                                 "cos_sim": float(c8r[j]), "cos_b0": round(float(b0[i]), 6),
                                 "cos_b1": round(float(b1c[j]), 6), "cos_b2": round(float(b2c[j]), 6),
                                 "cos_m3": round(float(m3c[j]), 6),
                                 "cos_r5": round(float(r5_ct[j]), 6)}, sort_keys=True) + "\n")
        for row in ret_rows:
            fh.write(json.dumps(row, sort_keys=True) + "\n")
    with open(os.path.join(REL, "val_predictions_aligned.jsonl"), "w") as fh:
        cvp = c8vr
        for j, i in enumerate(np.flatnonzero(va)):
            fh.write(json.dumps({"row_type": "pair", "pair_id": d["ids"][i], "y_true": int(y[i]),
                                 "pair_type": pt[i], "cos_sim": float(cvp[j])}, sort_keys=True) + "\n")
    bundle = load_bundle(REL, int8=True)
    lat = []
    for i in te_idx[:200]:
        t0 = time.perf_counter()
        za, _ = embed_texts(bundle, [d["pairs"][i]["text_a"]])
        zb, _ = embed_texts(bundle, [d["pairs"][i]["text_b"]])
        float(np.dot(za[0], zb[0]))
        lat.append((time.perf_counter() - t0) * 1000.0)
    p50, p99 = float(np.percentile(lat, 50)), float(np.percentile(lat, 99))
    int8_mib = os.path.getsize(int8_path) / 1048576.0
    r5_hard = auroc(y[te][hard_te], r5_ct[hard_te])
    b0t = models["B0_bm25_tfidf"]["test"]
    b1h = models["B1_linear_siamese"]["test"]["hard_auroc"]
    b2h = models["B2_domain_adv_mlp"]["test"]["hard_auroc"]
    m3h = models["M3_operator_fingerprint"]["seeds"][str(best["m3"])]["test"]["hard_auroc"]
    kg = {"KG-1": {"pass": bool(prom_test["overall_auroc"] > b0t["overall_auroc"] + 0.05 and
                                prom_test["hard_auroc"] > b0t["hard_auroc"] + 0.20),
                   "criterion": "promoted overall AUROC > B0 + 0.05 and hard AUROC > B0 + 0.20"},
          "KG-2": {"pass": bool(prom_test["hard_auroc"] >= 0.55 and
                                prom_test["hard_auroc"] >= max(b1h, b2h, m3h) - 0.01),
                   "criterion": "promoted hard AUROC >= 0.55 and >= best learned candidate - 0.01 "
                                "(tie margin ~1 Hanley-McNeil SE at n_hard=379); winner selected on val only"},
          "KG-3": {"pass": bool(abs(r5_hard - 0.5) <= 0.12 and parity <= 0.03 and p99 <= 5.0 and int8_mib <= 2.0),
                   "criterion": "|R5 hard AUROC - 0.5| <= 0.12 (arch-matched null), parity <= 0.03, p99 <= 5 ms, INT8 <= 2 MiB"}}
    verdict = {"schema": "m3-operator-fingerprint-stage-m3b-v2", "model": "aletheia-operator-fingerprint",
               "dataset": {"n_pairs": len(d["pairs"]), "n_unique_text_anchors": len(d["texts"]),
                           "manifest_anchor_records": 779,
                           "anchor_note": "779 manifest records collapse to 718 unique texts (61 exact duplicates); counts below are unique texts",
                           "pair_splits": {s: int((d["psplit"] == s).sum()) for s in ("train", "val", "test")},
                           "anchor_splits": {s: int((d["asplit"] == s).sum()) for s in ("train", "val", "test")},
                           "corpus_sha256": sha256(safe_read(DATA))},
               "bm25_reference": {"overall_auroc": 0.2490, "hard_auroc": 0.0517,
                                  "source": "build_operator_corpus BM25 null (task/manifest reference)"},
               "models": models,
               "promoted": {"name": names[wkind], "arch": archs[wkind], "seed": pseed, "params": n_params,
                            "int8_mib": round(int8_mib, 4), "fp32_int8_max_abs_err": parity,
                            "latency_p50_ms": round(p50, 3), "latency_p99_ms": round(p99, 3),
                            "hard_f1_best_val_threshold": thr_f1, "hard_f1_threshold": thr,
                            "hard_f1_at_threshold_test": f1_at(y[te][hard_te], c8r[hard_te], thr),
                            "test": prom_test,
                            "val_selection": {"criterion": "max(val hard AUROC + val overall AUROC) over best-val seeds",
                                              "scores": {names[k]: {"seed": best[k],
                                                                  "val_auroc": runs[(k, best[k])]["val_auroc"],
                                                                  "val_hard_auroc": runs[(k, best[k])]["val_hard_auroc"],
                                                                  "val_score": val_scores[k]} for k in ("b1", "b2", "m3")}}},
               "retrieval": retrieval,
               "r5_shuffled_null": {"arch": archs[wkind], "seed": 42, "label_permutation_seed": 999, "hard_auroc": r5_hard,
                                    "overall_auroc": auroc(y[te], r5_ct), "collapse_abs_dev": abs(r5_hard - 0.5)},
               "kg_gates": kg, "export_sha256": man,
               "timing_s": {"features": round(t_feat, 2), "training": round(t_train, 2),
                            "total": round(time.perf_counter() - t_start, 2)}}
    with open(os.path.join(HERE, "STAGE_M3_VERDICT.json"), "w") as fh:
        json.dump(verdict, fh, indent=1, sort_keys=True)
    sums = []
    for name in sorted(os.listdir(REL)):
        p = os.path.join(REL, name)
        if os.path.isfile(p) and name != "SHA256SUMS":
            sums.append(f"{sha256(safe_read(p))}  {name}")
    with open(os.path.join(REL, "SHA256SUMS"), "w") as fh:
        fh.write("\n".join(sums) + "\n")
    print(json.dumps({"promoted": names[wkind], "arch": archs[wkind], "promoted_seed": pseed,
                      "val_scores": {names[k]: round(val_scores[k], 6) for k in ("b1", "b2", "m3")},
                      "promoted_test": prom_test, "b0_test": b0t, "r5_hard": r5_hard,
                      "parity": parity, "p50_ms": p50, "p99_ms": p99, "int8_mib": int8_mib,
                      "kg": {k: v["pass"] for k, v in kg.items()}, "timing_s": verdict["timing_s"]}, sort_keys=True))

if __name__ == "__main__":
    main()
