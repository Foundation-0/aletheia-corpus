#!/usr/bin/env python3
"""M5b clean-slate fast vectorized trainer (Track S254 / EXP-Q122). CPU-only, zero bare asserts.
Train-fit vocab/scalers ONLY; B0/B1/B2/M5 (3 seeds) + same-arch R5 shuffled-label null; id-aligned
held-out test metrics; promotes on val mean macro-F1 (Law-3); exports INT8 JSON/FP32/config/preds/
SHA256SUMS under $HOME/hf-releases. R5-leaked goal rows quarantined fail-closed (builder frozen).
Advisory only: Tier-0 Lean kernel remains the accept authority.
"""
from __future__ import annotations
import base64, hashlib, json, os, re, sys, tempfile, time
from collections import Counter
from pathlib import Path
os.environ["CUDA_VISIBLE_DEVICES"] = ""
os.environ.setdefault("OMP_NUM_THREADS", "4"); os.environ.setdefault("MKL_NUM_THREADS", "4")
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import numpy as np
import torch
import torch.nn as nn
import torch.nn.functional as Fn
import build_lean_corpus as blc
torch.set_num_threads(4)
HERE = Path(__file__).resolve().parent
EXPORT = Path.home() / "hf-releases" / "aletheia-micromodels" / "m5-lean-triage"
CORPUS = EXPORT / "data" / "lean_triage_corpus.jsonl"
TIERS, FAMS = list(blc.TIERS), list(blc.FAMILIES)
ROUTES = ["ROUTE_PROVER_05B", "ESCALATE_FRONTIER", "UNCERTAIN"]
SEEDS, D_TXT, D_B1, DM, NE, HE = [42, 137, 2026], 241, 2048, 192, 8, 48
SCHEMA = "m5-lean-triage-stage-m5b-v1"
FORBID = (":= by", "by omega", "by decide", "by simp", "by exact", "sorry", "admit")
PAIRS = {"(": ")", "[": "]", "{": "}", "\u27e8": "\u27e9"}; CLOSERS = set(PAIRS.values())
def check(cond, msg):
    if not cond: raise RuntimeError(msg)
def sha(b): return hashlib.sha256(b).hexdigest()
def jdump(p, obj): p.write_text(json.dumps(obj, indent=1, sort_keys=True))
def r5_leak(g):
    if any(t in g for t in FORBID) or re.search(r"\bby\b", g): return True
    depth = 0
    for i, ch in enumerate(g):
        if ch in PAIRS: depth += 1
        elif ch in CLOSERS: depth = max(0, depth - 1)
        elif ch == ":" and depth == 0 and g.startswith(":=", i): return True
    return False
def macro_f1(yt, yp, c):
    cm = np.zeros((c, c), np.int64); np.add.at(cm, (yt, yp), 1)
    tp = cm.diagonal(); fp = cm.sum(0) - tp; fn = cm.sum(1) - tp
    p = np.divide(tp, tp + fp, out=np.zeros(c), where=tp + fp > 0)
    r = np.divide(tp, tp + fn, out=np.zeros(c), where=tp + fn > 0)
    return float(np.divide(2 * p * r, p + r, out=np.zeros(c), where=p + r > 0).mean())
def auroc(scores, pos):
    pos = np.asarray(pos, bool); n1 = int(pos.sum()); n0 = len(pos) - n1
    if not n1 or not n0: return 0.5
    order = np.argsort(scores, kind="mergesort"); s = scores[order]
    _, inv, cnt = np.unique(s, return_inverse=True, return_counts=True)
    avg = np.concatenate([[0], np.cumsum(cnt)[:-1]]) + (cnt - 1) / 2.0 + 1.0
    ranks = np.empty(len(s)); ranks[order] = avg[inv]
    return float((ranks[pos].sum() - n1 * (n1 + 1) / 2) / (n1 * n0))
def macro_auroc(yt, probs, c): return float(np.mean([auroc(probs[:, k], yt == k) for k in range(c)]))
def load_corpus():
    man = json.loads((HERE / "dataset_manifest.json").read_text())
    raw = CORPUS.read_bytes()
    check(sha(raw) == man["corpus_sha256"], "corpus SHA-256 mismatch (fail-closed)")
    rows = [json.loads(l) for l in raw.decode().splitlines() if l.strip()]
    check(len(rows) == man["n_theorems"], "corpus count mismatch")
    leak = [r for r in rows if r5_leak(r["goal_text"])]
    q = {"schema_version": SCHEMA, "reason": "R5 proof-term leak in goal_text (builder frozen; fix deferred)",
         "n_total": len(leak), "ids": sorted(r["id"] for r in leak),
         "by_split": {s: sum(1 for r in leak if r["split"] == s) for s in ("train", "val", "test")},
         "corpus_sha256": man["corpus_sha256"]}
    jdump(HERE / "r5_quarantine.json", q)
    qids = set(q["ids"]); kept = [r for r in rows if r["id"] not in qids]
    sp = {s: [r for r in kept if r["split"] == s] for s in ("train", "val", "test")}
    sets = {s: {r["track_group"] for r in sp[s]} for s in sp}
    fsets = {s: {(r["track_group"], r["file"]) for r in sp[s]} for s in sp}
    rsets = {s: {r["file"] for r in sp[s]} for s in sp}
    for a in sp:
        for b in sp:
            if a < b:
                check(not (sets[a] & sets[b]), f"track leakage {a}/{b} (fail-closed)")
                check(not (fsets[a] & fsets[b]), f"source-file leakage {a}/{b} (fail-closed)")
                check(not (rsets[a] & rsets[b]), f"source-relpath leakage {a}/{b} (fail-closed)")
    return man, rows, sp, q
def term_counts(text):
    low = " ".join(text.split()).lower()
    c = Counter(low[i:i + 3] for i in range(len(low) - 2)); c.update(blc._TOKEN_RE.findall(text)); return c
def fit_vocab(train_rows):
    df = Counter()
    for r in train_rows: df.update(set(term_counts(r["goal_text"])))
    order = sorted(df.items(), key=lambda kv: (-kv[1], kv[0]))[:D_B1]
    vocab = {t: i for i, (t, _) in enumerate(order)}
    idf = np.log((1 + len(train_rows)) / (1 + np.array([df[t] for t, _ in order]))) + 1.0
    return vocab, idf.astype(np.float32)
def text_vec(text, vocab, idf):
    v = np.zeros(D_B1, np.float32)
    for t, c in term_counts(text).items():
        j = vocab.get(t)
        if j is not None: v[j] = (1.0 + np.log(c)) * idf[j]
    n = np.linalg.norm(v); return v / n if n > 0 else v
def tensorize(sp, man):
    keys = man["feature_keys"]; vocab, idf = fit_vocab(sp["train"])
    num = {s: np.array([[float(r["features"][k]) for k in keys] for r in sp[s]], np.float32) for s in sp}
    mu, sd = num["train"].mean(0), num["train"].std(0).clip(min=1e-6)
    T = torch.from_numpy; out = {}
    for s in sp:
        tb = np.stack([text_vec(r["goal_text"], vocab, idf) for r in sp[s]])
        tx = tb[:, :D_TXT]; tx = tx / np.maximum(np.linalg.norm(tx, axis=1, keepdims=True), 1e-9)
        x = np.concatenate([(num[s] - mu) / sd, tx], 1).astype(np.float32)
        out[s] = {"x": T(x), "x_b1": T(tb),
                  "y_t": T(np.array([TIERS.index(r["proof_tier"]) for r in sp[s]], np.int64)),
                  "y_f": T(np.array([FAMS.index(r["tactic_family"]) for r in sp[s]], np.int64)),
                  "y_l": T(np.array([r["proof_lines_log1p"] for r in sp[s]], np.float32))}
    return out, {"vocab": sorted(vocab, key=vocab.get), "idf": idf.tolist(), "num_mean": mu.tolist(),
                 "num_std": sd.tolist(), "feature_keys": keys}
def featurize_text(text, cfg):
    vocab = {t: i for i, t in enumerate(cfg["vocab"])}
    tb = text_vec(text, vocab, np.array(cfg["idf"], np.float32))
    tx = tb[:D_TXT]; tx = tx / max(np.linalg.norm(tx), 1e-9)
    f = blc.goal_features(" ".join(text.split()))
    num = (np.array([float(f[k]) for k in cfg["feature_keys"]], np.float32)
           - np.array(cfg["num_mean"], np.float32)) / np.array(cfg["num_std"], np.float32)
    return torch.from_numpy(np.concatenate([num, tx]).astype(np.float32)[None, :]), torch.from_numpy(tb[None, :])
class LinearHead(nn.Module):
    def __init__(self, din=D_B1):
        super().__init__()
        self.ht, self.hf, self.hl = nn.Linear(din, 3), nn.Linear(din, 6), nn.Linear(din, 1)
    def forward(self, x): return self.ht(x), self.hf(x), self.hl(x)
class DenseMLP(nn.Module):
    def __init__(self):
        super().__init__()
        self.net = nn.Sequential(nn.Linear(D_TXT + 15, 896), nn.GELU(), nn.Dropout(0.1))
        self.ht, self.hf, self.hl = nn.Linear(896, 3), nn.Linear(896, 6), nn.Linear(896, 1)
    def forward(self, x):
        h = self.net(x); return self.ht(h), self.hf(h), self.hl(h)
class ErgoMoE(nn.Module):
    """Ergo-inspired micro sigmoid-MoE: non-gated ReLU^2 experts, top-2 sigmoid routing + sqrt(2)
    scale, aux-free router_bias load balance, per-expert output RMSNorm before residual sum."""
    def __init__(self):
        super().__init__()
        self.proj = nn.Linear(D_TXT + 15, DM)
        self.W1 = nn.Parameter(torch.randn(NE, DM, HE) * 0.05); self.b1 = nn.Parameter(torch.zeros(NE, HE))
        self.W2 = nn.Parameter(torch.randn(NE, HE, DM) * 0.05); self.b2 = nn.Parameter(torch.zeros(NE, DM))
        self.sh1, self.sh2 = nn.Linear(DM, DM), nn.Linear(DM, DM)
        self.router = nn.Linear(DM, NE, bias=False)
        self.router_bias = nn.Parameter(torch.zeros(NE), requires_grad=False)
        self.norm_w = nn.Parameter(torch.ones((NE + 1) * DM))
        self.ht, self.hf, self.hl = nn.Linear(DM, 3), nn.Linear(DM, 6), nn.Linear(DM, 1)
        self.last_load = torch.full((NE,), 1.0 / NE)
    def forward(self, x):
        h = self.proj(x)
        e = Fn.relu(torch.einsum("bi,eih->beh", h, self.W1) + self.b1).square()
        e = torch.einsum("beh,eho->beo", e, self.W2) + self.b2
        w = self.norm_w.view(NE + 1, DM)
        en = e * torch.rsqrt(e.pow(2).mean(-1, keepdim=True) + 1e-6) * w[:NE]
        s = self.sh2(Fn.relu(self.sh1(h)).square())
        sn = s * torch.rsqrt(s.pow(2).mean(-1, keepdim=True) + 1e-6) * w[NE]
        tv, ti = torch.sigmoid(self.router(h) + self.router_bias).topk(2, dim=-1)
        sel = torch.zeros_like(tv.new_zeros(x.shape[0], NE)).scatter_(
            1, ti, tv / tv.sum(-1, keepdim=True).clamp(min=1e-6) * (2 ** 0.5))
        self.last_load = (sel.sum(0) / sel.sum().clamp(min=1e-6)).detach()
        y = h + (en * sel.unsqueeze(-1)).sum(1) + sn
        return self.ht(y), self.hf(y), self.hl(y)
def seeded(cls, seed):
    torch.manual_seed(seed); np.random.seed(seed); return cls()
def fit_linear(te):
    m = seeded(LinearHead, 42); X, y = te["train"]["x_b1"], te["train"]
    for head, yy, reg in ((m.ht, y["y_t"], True), (m.hf, y["y_f"], True), (m.hl, y["y_l"], False)):
        W, b = head.weight, head.bias
        opt = torch.optim.LBFGS([W, b], lr=0.5, max_iter=50, history_size=20, line_search_fn="strong_wolfe")
        def closure():
            opt.zero_grad(); out = X @ W.t() + b
            loss = Fn.cross_entropy(out, yy) if reg else Fn.mse_loss(out.squeeze(1), yy)
            (loss + 1e-5 * W.pow(2).sum()).backward(); return loss
        opt.step(closure)
    return m.eval()
def fit_net(model, tr, va, epochs, bs, seed):
    opt = torch.optim.Adam([p for p in model.parameters() if p.requires_grad], lr=2e-3, weight_decay=1e-4)
    g = torch.Generator().manual_seed(seed); n = len(tr["y_t"]); best = (-1.0, None)
    yt_v, yf_v = va["y_t"].numpy(), va["y_f"].numpy()
    for _ in range(epochs):
        model.train(); perm = torch.randperm(n, generator=g)
        for i in range(0, n, bs):
            b = {k: v[perm[i:i + bs]] for k, v in tr.items()}
            lt, lf, ll = model(b["x"])
            loss = Fn.cross_entropy(lt, b["y_t"]) + Fn.cross_entropy(lf, b["y_f"]) + 0.5 * Fn.mse_loss(ll.squeeze(1), b["y_l"])
            opt.zero_grad(); loss.backward(); opt.step()
            if isinstance(model, ErgoMoE):
                with torch.no_grad(): model.router_bias += 0.01 * (1.0 / NE - model.last_load)
        model.eval()
        with torch.no_grad(): lt, lf, _ = model(va["x"])
        vs = 0.5 * (macro_f1(yt_v, lt.argmax(1).numpy(), 3) + macro_f1(yf_v, lf.argmax(1).numpy(), 6))
        if vs > best[0]: best = (vs, {k: v.detach().clone() for k, v in model.state_dict().items()})
    model.load_state_dict(best[1]); model.eval(); return best[0]
@torch.no_grad()
def predict(model, x):
    lt, lf, ll = model(x)
    return torch.softmax(lt, 1).numpy(), torch.softmax(lf, 1).numpy(), ll.squeeze(1).numpy()
def b0_predict(sp):
    tr = sp["train"]; lens = sorted(r["features"]["goal_char_len"] for r in tr)
    q33, q66, med = lens[int(0.33 * (len(lens) - 1))], lens[int(0.66 * (len(lens) - 1))], lens[len(lens) // 2]
    med_l = {t: float(np.median([r["proof_lines_log1p"] for r in tr if r["proof_tier"] == t])) for t in TIERS}
    def tier(f): return 0 if f["goal_char_len"] <= q33 else (1 if f["goal_char_len"] <= q66 else 2)
    def fam(f):
        if f["n_arith"] > 0: return FAMS.index("TF_OMEGA_ARITH")
        if f["n_forall"] + f["n_exists"] > 0: return FAMS.index("TF_INDUCTION_CASES")
        if f["n_eq"] > 0: return FAMS.index("TF_DECIDE_RFL" if f["goal_char_len"] <= med else "TF_SIMP_RW")
        return FAMS.index("TF_TERM_OR_OTHER")
    pt = [tier(r["features"]) for r in sp["test"]]; pf = [fam(r["features"]) for r in sp["test"]]
    pl = np.array([med_l[TIERS[t]] for t in pt], np.float32)
    return np.eye(3)[pt], np.eye(6)[pf], pl, {"q33": q33, "q66": q66, "median": med}
def quantize(state):
    q, sc, fp, shp = {}, {}, {}, {}
    for k, v in state.items():
        v = v.detach().float()
        if v.ndim >= 2:
            s = v.abs().amax(dim=-1, keepdim=True).clamp(min=1e-8) / 127.0
            q[k] = base64.b64encode(torch.round(v / s).clamp(-127, 127).to(torch.int8).numpy().tobytes()).decode()
            sc[k] = s.squeeze(-1).flatten().tolist(); shp[k] = list(v.shape)
        else: fp[k] = v.tolist()
    return {"qstate": q, "scales": sc, "fp32": fp, "shapes": shp}
def dequantize(payload):
    out = {}
    for k, b in payload["qstate"].items():
        shp = payload["shapes"][k]
        t = torch.from_numpy(np.frombuffer(base64.b64decode(b), np.int8).reshape(shp).copy())
        out[k] = t.float() * torch.tensor(payload["scales"][k]).reshape(shp[:-1] + [1])
    for k, v in payload["fp32"].items(): out[k] = torch.tensor(v, dtype=torch.float32)
    return out
def load_model(mdir=None):
    mdir = Path(mdir) if mdir else EXPORT
    def rd(name, cap=64_000_000):
        fd = os.open(mdir / name, os.O_RDONLY | getattr(os, "O_NOFOLLOW", 0))
        with os.fdopen(fd, "rb") as fh: raw = fh.read(cap + 1)
        check(len(raw) <= cap, f"input too large: {name}"); return raw
    cfg_raw = rd("config.json", 8_000_000)
    sums = dict((n.lstrip("*"), h) for h, n in (l.split(None, 1) for l in rd("SHA256SUMS", 4_000_000).decode().splitlines() if l.strip()))
    check("config.json" in sums and sha(cfg_raw) == sums["config.json"],
          "config.json SHA-256 mismatch vs SHA256SUMS (vocab/IDF/scaler tamper outside meta keys?)")
    cfg = json.loads(cfg_raw.decode())
    raw = rd("model_int8.json"); h = sha(raw)
    check(h == cfg["int8_sha256"], f"checkpoint SHA-256 mismatch vs config: {h}")
    check("model_int8.json" in sums and h == sums["model_int8.json"], "checkpoint SHA-256 mismatch vs SHA256SUMS")
    payload = json.loads(raw.decode())
    for k in ("params", "promoted", "promoted_seed", "schema_version", "corpus_sha256", "route_tau"):
        check(payload["meta"].get(k) == cfg.get(k), f"meta/config mismatch on {k} (joint swap?)")
    cls = {"B1_tfidf_linear": LinearHead, "B2_dense_mlp": DenseMLP, "M5_ergo_micro_moe": ErgoMoE}[cfg["promoted"]]
    model = cls(); model.load_state_dict(dequantize(payload)); model.eval()
    return model, cfg, payload["meta"], h
def route_pred(pt, tau): return np.where(pt.max(1) < tau, 2, np.where(pt.argmax(1) < 2, 0, 1))
def calibrate_route(pt, yt):
    true_r = np.where(yt < 2, 0, 1); best = (0.5, -1.0)
    for tau in np.arange(0.35, 0.96, 0.05):
        f = macro_f1(true_r, route_pred(pt, float(tau)), 3)
        if f > best[1]: best = (round(float(tau), 2), f)
    return best[0]
def metrics(yt, pt, yf, pf, yl, pl, tau):
    pt, pf = np.round(pt, 6), np.round(pf, 6); yp, yp_f = pt.argmax(1), pf.argmax(1)
    rp = route_pred(pt, tau); rt = np.where(yt < 2, 0, 1); ss = float(((yl - yl.mean()) ** 2).sum())
    return {"proof_tier": {"macro_f1": macro_f1(yt, yp, 3), "accuracy": float((yt == yp).mean()), "macro_auroc": macro_auroc(yt, pt, 3)},
            "tactic_family": {"macro_f1": macro_f1(yf, yp_f, 6), "accuracy": float((yf == yp_f).mean()), "macro_auroc": macro_auroc(yf, pf, 6)},
            "proof_lines_log1p": {"mae": float(np.abs(yl - pl).mean()), "r2": float(1 - ((yl - pl) ** 2).sum() / ss) if ss > 0 else 0.0},
            "route": {"accuracy": float((rt == rp).mean()), "macro_f1": macro_f1(rt, rp, 3), "uncertain_frac": float((rp == 2).mean()),
                      "coverage_accuracy": float((rt[rp != 2] == rp[rp != 2]).mean()) if (rp != 2).any() else 0.0}}
def main():
    t0 = time.time(); man, rows, sp, q = load_corpus()
    te, fcfg = tensorize(sp, man)
    b0_full = blc._b0_length_heur(rows)
    check(b0_full["proof_tier"] == man["b0_length_heur"]["proof_tier"], "B0 replication mismatch (tier)")
    check(b0_full["tactic_family"] == man["b0_length_heur"]["tactic_family"], "B0 replication mismatch (family)")
    t_fit0 = time.time()
    pt0, pf0, pl0, b0_thr = b0_predict(sp)
    b1 = fit_linear(te); t_b1 = time.time() - t_fit0
    pv1, fv1, lv1 = predict(b1, te["test"]["x_b1"])
    vp1, vf1, _ = predict(b1, te["val"]["x_b1"])
    v1 = 0.5 * (macro_f1(te["val"]["y_t"].numpy(), vp1.argmax(1), 3) + macro_f1(te["val"]["y_f"].numpy(), vf1.argmax(1), 6))
    cands = {"B1_tfidf_linear": (v1, 42, b1, "x_b1")}; seed_val = {"B1_tfidf_linear": v1}
    t_net0 = time.time()
    for name, cls, ep, bs in (("B2_dense_mlp", DenseMLP, 16, 64), ("M5_ergo_micro_moe", ErgoMoE, 16, 64)):
        for sd in SEEDS:
            m = seeded(cls, sd); vs = fit_net(m, te["train"], te["val"], ep, bs, sd)
            seed_val[f"{name}:seed{sd}"] = vs
            if name not in cands or vs > cands[name][0]: cands[name] = (vs, sd, m, "x")
    t_nets = time.time() - t_net0
    promoted = max(cands, key=lambda k: cands[k][0]); pval, pseed, pmodel, px = cands[promoted]
    ptr, _, _ = predict(pmodel, te["train"][px])
    tau = calibrate_route(np.round(ptr, 6), te["train"]["y_t"].numpy())
    r5tr = dict(te["train"]); perm = torch.randperm(len(r5tr["y_t"]), generator=torch.Generator().manual_seed(1234))
    for k in ("y_t", "y_f", "y_l"): r5tr[k] = r5tr[k][perm]
    t_null0 = time.time()
    if promoted == "B1_tfidf_linear": null = fit_linear({"train": r5tr})
    else:
        null = seeded(type(pmodel), 42)
        fit_net(null, r5tr, te["val"], 16, 64, 42)
    t_null = time.time() - t_null0; train_wall = time.time() - t0
    yt, yf, yl = (te["test"][k].numpy() for k in ("y_t", "y_f", "y_l"))
    preds = {"B0_length_heur": (pt0, pf0, pl0), "B1_tfidf_linear": (pv1, fv1, lv1), "R5_null": predict(null, te["test"][px])}
    for name in ("B2_dense_mlp", "M5_ergo_micro_moe"): preds[name] = predict(cands[name][2], te["test"][cands[name][3]])
    fp_state = {k: v.detach().clone() for k, v in pmodel.state_dict().items()}
    payload = quantize(fp_state)
    meta = {"params": sum(v.numel() for v in fp_state.values()), "promoted": promoted, "promoted_seed": pseed,
            "schema_version": SCHEMA, "corpus_sha256": man["corpus_sha256"], "route_tau": tau, "tiers": TIERS, "families": FAMS,
            "int8_scheme": "per-row symmetric weights-only INT8 (biases/norms FP32)"}
    payload["meta"] = meta
    iq = type(pmodel)(); iq.load_state_dict(dequantize(payload)); iq.eval()
    pti, fti, lti = predict(iq, te["test"][px]); preds[promoted + "_int8"] = (pti, fti, lti)
    models = {k: metrics(yt, v[0], yf, v[1], yl, v[2], tau) for k, v in preds.items()}
    fp_pt, fp_pf, _ = predict(pmodel, te["test"][px])
    agree = float(((np.round(fp_pt, 6).argmax(1) == np.round(pti, 6).argmax(1)) & (np.round(fp_pf, 6).argmax(1) == np.round(fti, 6).argmax(1))).mean())
    max_err_tier = float(np.abs(np.round(fp_pt, 6) - np.round(pti, 6)).max())
    max_err_fam = float(np.abs(np.round(fp_pf, 6) - np.round(fti, 6)).max())
    lat = []
    for r in sp["test"][:200]:
        t1 = time.perf_counter(); xb, xb1 = featurize_text(r["goal_text"], dict(fcfg, **meta))
        with torch.no_grad(): iq(xb if px == "x" else xb1)
        lat.append((time.perf_counter() - t1) * 1000)
    p50, p99 = float(np.percentile(lat, 50)), float(np.percentile(lat, 99))
    EXPORT.mkdir(parents=True, exist_ok=True)
    jdump(EXPORT / "model_int8.json", payload)
    jdump(EXPORT / "model_fp32.json", {"meta": meta, "state": {k: v.tolist() for k, v in fp_state.items()}})
    cfg = dict(fcfg, **meta)
    cfg["architecture"] = {"B1_tfidf_linear": "train-fit char3+token TF-IDF 2048 -> LBFGS linear heads",
                           "B2_dense_mlp": "dense GELU MLP 256->896->heads",
                           "M5_ergo_micro_moe": "Ergo-inspired ReLU^2 micro sigmoid-MoE: 8 routed top-2 + 1 shared expert, per-expert RMSNorm, aux-free router_bias"}[promoted]
    cfg["training"] = {"epochs": 16, "batch_size": 64, "seeds": SEEDS,
                       "fit_split": "train", "val_selection": "mean(tier,family) macro-F1", "lr": 2e-3}
    cfg["int8_sha256"] = sha((EXPORT / "model_int8.json").read_bytes())
    cfg["fp32_sha256"] = sha((EXPORT / "model_fp32.json").read_bytes())
    cfg["r5_quarantine"] = q
    jdump(EXPORT / "config.json", cfg)
    mdef = ("macro_f1 over all classes (zero-support=0); macro_auroc one-vs-rest rank statistic; route: tier TRIVIAL/MEDIUM->ROUTE_PROVER_05B, "
            "HARD->ESCALATE_FRONTIER, max tier prob < route_tau -> UNCERTAIN (tau fit on TRAIN promoted probs); lines target log1p; "
            "B0 probs one-hot; all metrics on R5-retained test")
    pred_path = EXPORT / "test_predictions_aligned.jsonl"
    with pred_path.open("w") as fh:
        fh.write(json.dumps({"_meta": {"schema_version": SCHEMA, "n_test": len(sp["test"]), "corpus_sha256": man["corpus_sha256"],
            "tiers": TIERS, "families": FAMS, "routes": ROUTES, "promoted": promoted, "promoted_seed": pseed,
            "route_tau": tau, "metric_definitions": mdef, "r5_quarantine_n": q["n_total"]}}, sort_keys=True) + "\n")
        for i, r in enumerate(sp["test"]):
            fh.write(json.dumps({"id": r["id"], "track_group": r["track_group"],
                "y_true": {"proof_tier": r["proof_tier"], "tactic_family": r["tactic_family"], "proof_lines_log1p": r["proof_lines_log1p"]},
                "models": {k: {"tier_probs": np.round(v[0][i], 6).tolist(), "fam_probs": np.round(v[1][i], 6).tolist(),
                               "tier_pred": TIERS[int(np.round(v[0][i], 6).argmax())], "fam_pred": FAMS[int(np.round(v[1][i], 6).argmax())],
                               "lines_pred": round(float(v[2][i]), 6),
                               "route_pred": ROUTES[int(route_pred(np.round(v[0][i:i + 1], 6), tau)[0])]} for k, v in preds.items()}}, sort_keys=True) + "\n")
    sums = {p.name: sha(p.read_bytes()) for p in (EXPORT / "model_int8.json", EXPORT / "model_fp32.json", EXPORT / "config.json", pred_path)}
    sums["data/lean_triage_corpus.jsonl"] = man["corpus_sha256"]
    (EXPORT / "SHA256SUMS").write_text("".join(f"{h}  {n}\n" for n, h in sorted(sums.items())))
    int8_mib = (EXPORT / "model_int8.json").stat().st_size / 2 ** 20
    with tempfile.TemporaryDirectory() as td:
        tmp = Path(td)
        jdump(tmp / "config.json", dict(cfg, int8_sha256="0" * 64))
        (tmp / "model_int8.json").write_bytes((EXPORT / "model_int8.json").read_bytes())
        (tmp / "SHA256SUMS").write_bytes((EXPORT / "SHA256SUMS").read_bytes())
        try: load_model(tmp); bad_ok = False
        except RuntimeError as e: bad_ok = "SHA-256" in str(e)
    pm, b0m, null_m = models[promoted], models["B0_length_heur"], models["R5_null"]
    kg1 = {"tier_f1_lift_vs_b0": pm["proof_tier"]["macro_f1"] - b0m["proof_tier"]["macro_f1"],
           "family_f1_lift_vs_b0": pm["tactic_family"]["macro_f1"] - b0m["tactic_family"]["macro_f1"],
           "tier_lift_ge_0.05": pm["proof_tier"]["macro_f1"] >= b0m["proof_tier"]["macro_f1"] + 0.05,
           "family_lift_ge_0.05": pm["tactic_family"]["macro_f1"] >= b0m["tactic_family"]["macro_f1"] + 0.05,
           "lines_mae_le_b0": pm["proof_lines_log1p"]["mae"] <= b0m["proof_lines_log1p"]["mae"],
           "promoted_beats_b0_val": pval > 0.5 * (b0_full["proof_tier"]["macro_f1"] + b0_full["tactic_family"]["macro_f1"])}
    kg1["pass"] = all(v for v in kg1.values() if isinstance(v, bool))
    kg2 = {"int8_mib": int8_mib, "int8_le_4mib": int8_mib <= 4.0,
           "m5_int8_le_2mib": (int8_mib <= 2.0) if promoted == "M5_ergo_micro_moe" else True,
           "p99_ms": p99, "p99_lt_3ms": p99 < 3.0, "label_agreement": agree, "agreement_ge_0.98": agree >= 0.98,
           "max_abs_err_tier_probs": max_err_tier, "max_abs_err_fam_probs": max_err_fam,
           "train_wall_seconds": round(train_wall, 2), "train_le_60s": train_wall <= 60.0, "gpu": 0}
    kg2["pass"] = all(v for v in kg2.values() if isinstance(v, bool))
    kg3 = {"corpus_sha_verified": True, "track_disjoint_verified": True, "r5_quarantine_n": q["n_total"],
           "b0_manifest_replication_exact": True, "corrupted_sha_fail_closed": bad_ok, "null_tier_f1": null_m["proof_tier"]["macro_f1"],
           "null_collapses": null_m["proof_tier"]["macro_f1"] < 0.45 and null_m["proof_tier"]["macro_f1"] < pm["proof_tier"]["macro_f1"] - 0.10,
           "cli_smoke_verified_by": "test_lean_triage.py"}
    kg3["pass"] = all(v for v in kg3.values() if isinstance(v, bool))
    verdict = {"schema_version": SCHEMA, "generated_utc": time.strftime("%Y-%m-%dT%H:%M:%SZ", time.gmtime()),
               "corpus_sha256": man["corpus_sha256"], "n_test": len(sp["test"]), "n_train": len(sp["train"]), "n_val": len(sp["val"]),
               "r5_quarantine": q, "models": models, "seed_val_macro_f1": seed_val, "promoted": promoted, "promoted_seed": pseed,
               "promoted_val_mean_macro_f1": pval, "route_tau": tau,
               "params": {k: sum(v.numel() for v in cands[k][2].state_dict().values()) for k in cands},
               "promoted_params": meta["params"], "int8_mib": int8_mib, "latency_ms": {"p50": p50, "p99": p99},
               "int8_fp32": {"label_agreement": agree, "max_abs_err_tier_probs": max_err_tier,
                             "max_abs_err_fam_probs": max_err_fam}, "kg": {"KG-1": kg1, "KG-2": kg2, "KG-3": kg3},
               "metric_definitions": mdef, "train_wall_seconds": round(train_wall, 2),
               "phase_seconds": {"b1": round(t_b1, 2), "b2_m5_nets": round(t_nets, 2), "null": round(t_null, 2)},
               "total_wall_seconds": round(time.time() - t0, 2), "b0_thresholds_retained_train": b0_thr, "weights_loaded": 0, "sha256": sums}
    jdump(HERE / "STAGE_M5_VERDICT.json", verdict)
    print(json.dumps({"promoted": promoted, "seed": pseed, "val": round(pval, 4), "test_tier_f1": pm["proof_tier"]["macro_f1"],
                      "test_family_f1": pm["tactic_family"]["macro_f1"], "int8_mib": round(int8_mib, 3), "p99_ms": round(p99, 3),
                      "agreement": agree, "train_wall_s": round(train_wall, 2), "phases": verdict["phase_seconds"],
                      "kg": {k: v["pass"] for k, v in verdict["kg"].items()}, "quarantined": q["n_total"]}, sort_keys=True))
    return 0
if __name__ == "__main__":
    raise SystemExit(main())
