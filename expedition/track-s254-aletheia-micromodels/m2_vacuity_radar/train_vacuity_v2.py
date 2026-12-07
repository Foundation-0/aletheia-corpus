#!/usr/bin/env python3
"""M2-v2 clean-slate fast vectorized trainer (Track S254 / EXP-Q122). CPU-only, zero bare asserts.
Pre-tensorizes corpus v2 once; B0/B1/B2/M2 (3 seeds) + R5 null; id-aligned held-out test metrics;
exports promoted INT8/FP32/config/predictions/SHA256SUMS under ~/hf-releases. Advisory only.

Blinded-audit fixes (M2_V2_BLIND_AUDIT_SUMMARY): frozen class-conditional B0 null (bvc.naive_hits);
seed-before-construction; per-channel weights-only INT8 (biases/norms FP32); correct-class per-slice
TP/FP/FN (FPR-aware vs real_clean) + real-catch/FPR kill gate; principled val calibration with recorded
purities; NaN-guarded empty slices; TemporaryDirectory probe cleanup; scrubbed KG-3 probe rc/stderr;
B1/B2 line Top-3 reported n/a (no learned line head).
"""
from __future__ import annotations
import hashlib, json, os, re, shutil, subprocess, sys, tempfile, time, zlib
from collections import Counter
from pathlib import Path
os.environ["CUDA_VISIBLE_DEVICES"] = ""
os.environ.setdefault("OMP_NUM_THREADS", "4")
os.environ.setdefault("MKL_NUM_THREADS", "4")
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import numpy as np
import torch
import torch.nn as nn
import torch.nn.functional as Fn
import build_vacuity_corpus as bvc
torch.set_num_threads(4)
HERE = Path(__file__).resolve().parent
EXPORT = Path.home() / "hf-releases" / "aletheia-micromodels" / "m2-vacuity-radar"
CORPUS = EXPORT / "data" / "vacuity_corpus_v2.jsonl"
CLASSES = ["CLEAN", "V01_TAUTOLOGY", "V02_SELF_THROW_R5", "V03_HARDCODED_PASS", "V04_SILENT_SKIP",
           "V05_FLOAT_IN_EXACT_Q", "V06_BARE_ASSERT_R4", "V07_EVAL_REFLECTION_BYPASS",
           "V08_NONSTRICT_JSON_BOOL", "V09_UNBOUNDED_IO_OR_MOCK_LEAK", "V10_LEAN_AXIOM_ESCAPE",
           "V11_METRIC_GAMING_OR_LEAK", "V12_DEAD_MUTANT_ORACLE"]
CID = {c: i for i, c in enumerate(CLASSES)}
MAXL, FEAT, BAG, D, SEEDS = 48, 40, 768, 224, [42, 137, 2026]
KW = [r"\bsorry\b", r"\badmit\b", r"\baxiom\b", r"\bopaque\b", r"native_decide", r"\btheorem\b",
      r"\blemma\b", r"\bdef\b", r"\bby\b", r"\bexact\b", r"\bsimp\b", r"\bassert\b",
      r"\beval\(|\bexec\(", r"getattr|setattr|__import__|compile\(", r"\bfloat\(|\bround\(",
      r"json\.loads|strict\s*=\s*False", r"\bopen\(|os\.environ|tempfile", r"\bmock|patch\(|MagicMock",
      r"except[^\n]*:\s*(pass|continue)", r"\bpass\b", r"return\s+True|return\s+1\b",
      r"if\s+False|require_ok\(False\)", r"(\w+)\s*==\s*\1\b", r"\bor\s+True\b|\band\s+False\b"]
KWR = [re.compile(p) for p in KW]
TOKRE = re.compile(r"[A-Za-z_]\w+|\d+\.?\d*|[^\sA-Za-z0-9_]")
HOME_RE = re.compile(r"/home/[A-Za-z0-9_.\-]+")
def check(cond, msg):
    if not cond:
        raise RuntimeError(msg)
def scrub(s):
    return HOME_RE.sub("<HOME>", s)
def sha(b):
    return hashlib.sha256(b).hexdigest()
def jdump(p, obj):
    p.write_text(json.dumps(obj, indent=1, sort_keys=True))
def line_feats(ln):
    s, n = ln.strip(), len(ln)
    al = sum(c.isalpha() for c in ln); dg = sum(c.isdigit() for c in ln)
    pu = sum(not c.isalnum() and not c.isspace() for c in ln)
    base = [min(n / 120, 1), min((n - len(ln.lstrip())) / 12, 1), float(not s),
            float(s.startswith(("#", "--", "/-"))), dg / max(n, 1), al / max(n, 1),
            (sum(c.isupper() for c in ln) / al if al else 0.0), pu / max(n, 1)]
    toks = TOKRE.findall(ln); hb = [0.0] * 8
    for t in toks:
        h = zlib.crc32(t.encode()); hb[h & 7] += 1.0 if (h >> 3) & 1 else -1.0
    return base + [float(bool(r.search(ln))) for r in KWR] + [v / max(len(toks), 1) for v in hb]
def extract(row):
    text = row["snippet"]; lines = text.split("\n")[:MAXL]
    lf = np.zeros((MAXL, FEAT), np.float32)
    for i, ln in enumerate(lines):
        lf[i] = line_feats(ln)
    low = text.lower()
    grams = Counter(low[i:i + k] for k in (3, 4, 5) for i in range(len(low) - k + 1))
    return {"lf": lf, "nlines": len(lines), "grams": grams, "toks": Counter(TOKRE.findall(text)),
            "lean": float(row["language"] == "lean"), "chars": len(text)}
def hash_bag(grams, toks, cd, td, norm=True):
    v = np.zeros(cd + td, np.float32)
    for g, c in grams.items():
        h = zlib.crc32(g.encode()); v[h % cd] += (1.0 if (h >> 3) & 1 else -1.0) * float(np.log1p(c))
    for t, c in toks.items():
        h = zlib.crc32(t.encode()); v[cd + h % td] += (1.0 if (h >> 3) & 1 else -1.0) * float(np.log1p(c))
    if norm:
        nr = np.linalg.norm(v); v = v / nr if nr > 0 else v
    return v
def struct_vec(e):
    v = e["lf"][:e["nlines"]]
    return np.concatenate([v.mean(0), v.max(0), [e["nlines"] / MAXL, e["lean"],
                                               min(e["chars"] / 2000, 1)]]).astype(np.float32)
def load_corpus():
    man = json.loads((HERE / "dataset_manifest.json").read_text())
    raw = CORPUS.read_bytes()
    check(sha(raw) == man["corpus_sha256"], "corpus SHA-256 mismatch (fail-closed)")
    rows = [json.loads(l) for l in raw.decode().splitlines() if l.strip()]
    check(len(rows) == man["n_total"] == 1915, "corpus count != 1915")
    sp = {s: [r for r in rows if r["split"] == s] for s in ("train", "val", "test")}
    for s, n in man["split_counts"].items():
        check(len(sp[s]) == n, f"split count {s}")
    for key in ("track_group", "source_file", "snippet"):
        sets = {s: {(sha(r[key].encode()) if key == "snippet" else r[key]) for r in sp[s]} for s in sp}
        for a in sp:
            for b in sp:
                if a < b:
                    check(not (sets[a] & sets[b]), f"{key} leakage {a}/{b} (fail-closed)")
    check(len({r["track_group"] for r in rows}) == man["n_track_groups"] == 143, "track groups != 143")
    for s, n in man["real_audit_catch_split_counts"].items():
        check(sum(r["origin"] == "real_audit_catch" for r in sp[s]) == n, f"catch count {s}")
    return man, sp
def tensorize(rows, exs):
    n = len(rows); mask = np.zeros((n, MAXL), np.float32); line_y = np.zeros((n, MAXL), np.float32)
    for i, r in enumerate(rows):
        nl = exs[i]["nlines"]; mask[i, :nl] = 1.0
        for spn in r.get("spans") or []:
            line_y[i, max(int(spn["start_line"]) - 1, 0):min(int(spn["end_line"]), MAXL, nl)] = 1.0
    T = torch.from_numpy
    return {"lines": T(np.stack([e["lf"] for e in exs])), "mask": T(mask),
            "bag": T(np.stack([hash_bag(e["grams"], e["toks"], 512, 256) for e in exs])),
            "struct": T(np.stack([struct_vec(e) for e in exs])),
            "y": T(np.array([CID[r.get("label", "CLEAN")] for r in rows], np.int64)), "line_y": T(line_y),
            "w": T(np.array([2.0 if r.get("origin") == "real_audit_catch" else 1.0 for r in rows], np.float32))}
def single_batch(text, language):
    row = {"snippet": text, "language": language, "spans": []}
    return tensorize([row], [extract(row)])
class Radar(nn.Module):
    def __init__(self):
        super().__init__()
        self.proj = nn.Linear(FEAT, D)
        self.c1 = nn.Conv1d(D, D, 3, padding=1, dilation=1)
        self.c2 = nn.Conv1d(D, D, 3, padding=2, dilation=2)
        self.n1, self.n2 = nn.LayerNorm(D), nn.LayerNorm(D)
        self.bagp = nn.Linear(BAG, D); self.aw = nn.Linear(D, D); self.av = nn.Linear(D, 1)
        self.head = nn.Sequential(nn.Linear(2 * D, 256), nn.GELU(), nn.Dropout(0.1), nn.Linear(256, 13))
        self.lh = nn.Sequential(nn.Linear(D, 64), nn.GELU(), nn.Linear(64, 1))
    def forward(self, b):
        h = self.proj(b["lines"])
        h = self.n1(h + Fn.gelu(self.c1(h.transpose(1, 2)).transpose(1, 2)))
        h = self.n2(h + Fn.gelu(self.c2(h.transpose(1, 2)).transpose(1, 2)))
        bp = self.bagp(b["bag"])
        e = self.av(torch.tanh(self.aw(h) + bp.unsqueeze(1))).squeeze(-1)
        a = torch.softmax(e.masked_fill(b["mask"] == 0, -1e9), dim=1)
        logits = self.head(torch.cat([(a.unsqueeze(-1) * h).sum(1), bp], 1))
        return logits, torch.sigmoid(self.lh(h).squeeze(-1)) * b["mask"]
class StructMLP(nn.Module):
    def __init__(self):
        super().__init__()
        self.net = nn.Sequential(nn.Linear(83, 448), nn.GELU(), nn.Dropout(0.1),
                                 nn.Linear(448, 224), nn.GELU(), nn.Linear(224, 13))
    def forward(self, b):
        return self.net(b["struct"]), None
def seeded(cls, seed):
    torch.manual_seed(seed); np.random.seed(seed)
    return cls()
def fit(model, tr, epochs, seed, lr):
    opt = torch.optim.Adam(model.parameters(), lr=lr, weight_decay=1e-4)
    g = torch.Generator().manual_seed(seed); n = len(tr["y"]); model.train()
    for _ in range(epochs):
        perm = torch.randperm(n, generator=g)
        for i in range(0, n, 64):
            b = {k: v[perm[i:i + 64]] for k, v in tr.items()}
            logits, pl = model(b)
            loss = (Fn.cross_entropy(logits, b["y"], reduction="none") * b["w"]).mean()
            if pl is not None:
                lm = b["line_y"] * torch.log(pl + 1e-7) + (1 - b["line_y"]) * torch.log(1 - pl + 1e-7)
                loss = loss - 0.5 * (lm * b["mask"]).sum() / b["mask"].sum().clamp(min=1)
            opt.zero_grad(); loss.backward(); opt.step()
    model.eval(); return model
@torch.no_grad()
def predict(model, te):
    logits, pl = model(te)
    return torch.softmax(logits, 1).numpy(), (pl.numpy() if pl is not None else None)
def b0_predict(rows):
    priority = list(bvc.CLASSES)
    out = []
    for r in rows:
        text = r["snippet"]; hits = bvc.naive_hits(text)
        cls = next((c for c in priority if c in hits), None)
        ci = CID[cls] if cls else 0
        pv = np.full(13, 0.02 / 12); pv[ci] = 0.98
        ls = np.zeros(MAXL, np.float32)
        for i, ln in enumerate(text.split("\n")[:MAXL]):
            ls[i] = sum(1 for rx in bvc.NAIVE_PATTERNS.values() if rx.search(ln))
        out.append((pv, ls))
    return out
def b0_keyword_recalls(rows):
    out = {}
    for origin in ("ast_mutant_obfuscated", "ast_mutant_direct", "real_audit_catch"):
        sub = [r for r in rows if r["origin"] == origin and r.get("label", "CLEAN") != "CLEAN"]
        out[origin] = (sum(1 for r in sub if r["label"] in bvc.naive_hits(r["snippet"])) / len(sub)) if sub else 0.0
    return out
def macro_f1(yt, yp):
    cm = np.zeros((13, 13), np.int64); np.add.at(cm, (yt, yp), 1)
    tp = cm.diagonal(); fp = cm.sum(0) - tp; fn = cm.sum(1) - tp; sup = tp + fn > 0
    p = np.divide(tp, tp + fp, out=np.zeros(13), where=tp + fp > 0)
    r = np.divide(tp, tp + fn, out=np.zeros(13), where=sup)
    f = np.divide(2 * p * r, p + r, out=np.zeros(13), where=p + r > 0)
    return float(f[sup].mean()) if sup.any() else 0.0
def auroc(scores, pos):
    pos = np.asarray(pos, bool); n1 = int(pos.sum()); n0 = len(pos) - n1
    if not n1 or not n0:
        return None
    order = np.argsort(scores, kind="mergesort"); s = scores[order]
    _, inv, cnt = np.unique(s, return_inverse=True, return_counts=True)
    avg = np.concatenate([[0], np.cumsum(cnt)[:-1]]) + (cnt - 1) / 2.0 + 1.0
    ranks = np.empty(len(s)); ranks[order] = avg[inv]
    return float((ranks[pos].sum() - n1 * (n1 + 1) / 2) / (n1 * n0))
def macro_auroc(yt, probs):
    vals = [auroc(probs[:, c], yt == c) for c in range(13)]
    vals = [v for v in vals if v is not None]
    return float(np.mean(vals)) if vals else 0.0
def top3_lines(ls, nlines):
    idx = np.argsort(-np.round(ls[:nlines], 4), kind="mergesort")[:3]
    return [{"line": int(i) + 1, "score": round(float(ls[i]), 4)} for i in idx]
def span_set(r):
    s = set()
    for spn in r.get("spans") or []:
        s.update(range(max(int(spn["start_line"]) - 1, 0), min(int(spn["end_line"]), MAXL)))
    return s
def slice_metrics(rows, yt, yp, top3):
    org = np.array([r["origin"] for r in rows])
    obf, catch, clean = org == "ast_mutant_obfuscated", org == "real_audit_catch", org == "real_clean"
    correct = (yp == yt) & (yt != 0)
    flagged = yp != 0
    def slice_prf(pos_mask):
        tp = int((correct & pos_mask).sum()); fp = int((flagged & clean).sum())
        fn = int((pos_mask & ~correct).sum())
        p = tp / (tp + fp) if (tp + fp) else 0.0
        r = tp / (tp + fn) if (tp + fn) else 0.0
        f = 2 * p * r / (p + r) if (p + r) else 0.0
        return {"precision": p, "recall": r, "f1": f, "tp": tp, "fp": fp, "fn": fn}
    om, cm = slice_prf(obf), slice_prf(catch)
    hits = []
    if top3 is not None:
        for r, t3 in zip(rows, top3):
            ss = span_set(r)
            if ss:
                hits.append(bool({t["line"] - 1 for t in t3} & ss))
    return {"obfuscated": {"n": int(obf.sum()), "recall": om["recall"], "precision": om["precision"], "f1": om["f1"]},
            "real_audit_catch": {"n": int(catch.sum()), "recall": cm["recall"], "precision": cm["precision"], "f1": cm["f1"]},
            "real_clean": {"n": int(clean.sum()), "fpr": float(flagged[clean].mean()) if clean.any() else 0.0},
            "line_top3_hit": float(np.mean(hits)) if hits else None, "line_top3_n": len(hits)}
def quantize(state):
    q, sc, fp = {}, {}, {}
    for k, v in state.items():
        v = v.detach().float()
        if v.ndim >= 2:
            s = v.abs().amax(dim=tuple(range(1, v.ndim))).clamp(min=1e-8) / 127.0
            shape = [1] * v.ndim; shape[0] = -1
            q[k] = torch.round(v / s.reshape(shape)).clamp(-127, 127).to(torch.int8); sc[k] = s
        else:
            fp[k] = v.clone()
    return q, sc, fp
def dequantize(payload):
    out = {}
    for k, t in payload["qstate"].items():
        s = payload["scales"][k]; shape = [1] * t.ndim; shape[0] = -1
        out[k] = t.float() * s.reshape(shape)
    for k, v in payload.get("fp32", {}).items():
        out[k] = v.float()
    return out
def calibrate(pv, yt):
    tc, ts, tc_pur, ts_pur = 0.20, 0.70, None, None
    for t in np.arange(0.05, 0.50, 0.05):
        sel = pv <= t
        if sel.sum():
            pur = float((yt[sel] == 0).mean())
            if pur >= 0.98:
                tc, tc_pur = float(t), pur
    for t in np.arange(0.50, 0.96, 0.05):
        sel = pv >= t
        if sel.sum():
            pur = float((yt[sel] != 0).mean())
            if pur >= 0.95:
                ts, ts_pur = float(t), pur; break
    return {"t_clean": round(tc, 2), "t_suspect": round(ts, 2), "min_conf": 0.40,
            "val_clean_purity": tc_pur, "val_suspect_precision": ts_pur}
def main():
    t0 = time.time(); man, sp = load_corpus()
    exs = {s: [extract(r) for r in sp[s]] for s in sp}
    te = {s: tensorize(sp[s], exs[s]) for s in sp}; t_extract = time.time() - t0
    Xtr = np.stack([hash_bag(e["grams"], e["toks"], 6144, 2048, False) for e in exs["train"]])
    idf = np.log((1 + len(Xtr)) / (1 + (Xtr != 0).sum(0))) + 1.0; b1mats = {}
    for s in sp:
        X = np.stack([hash_bag(e["grams"], e["toks"], 6144, 2048, False) for e in exs[s]]) * idf
        b1mats[s] = torch.from_numpy((X / np.maximum(np.linalg.norm(X, axis=1, keepdims=True), 1e-9)).astype(np.float32))
    torch.manual_seed(42)
    W = torch.zeros(8192, 13, requires_grad=True); bb = torch.zeros(13, requires_grad=True)
    opt = torch.optim.Adam([W, bb], lr=0.08, weight_decay=1e-4)
    for _ in range(150):
        loss = Fn.cross_entropy(b1mats["train"] @ W + bb, te["train"]["y"])
        opt.zero_grad(); loss.backward(); opt.step()
    probs_by = {"B1_tfidf_linear": torch.softmax(b1mats["test"] @ W + bb, 1).detach().numpy()}
    b2 = fit(seeded(StructMLP, 42), te["train"], 15, 42, 3e-3); probs_by["B2_struct_mlp"], _ = predict(b2, te["test"])
    seed_models, seed_val = {}, {}
    for sd in SEEDS:
        seed_models[sd] = fit(seeded(Radar, sd), te["train"], 15, sd, 3e-3)
        vp, _ = predict(seed_models[sd], te["val"]); seed_val[sd] = macro_f1(te["val"]["y"].numpy(), vp.argmax(1))
    promoted = max(SEEDS, key=lambda s: seed_val[s])
    r5tr = dict(te["train"]); perm = torch.randperm(len(r5tr["y"]), generator=torch.Generator().manual_seed(1234))
    r5tr["y"], r5tr["line_y"] = r5tr["y"][perm], r5tr["line_y"][perm]
    r5p, _ = predict(fit(seeded(Radar, 42), r5tr, 15, 42, 3e-3), te["test"])
    yt = te["test"]["y"].numpy(); r5_f1 = macro_f1(yt, r5p.argmax(1))
    model = seed_models[promoted]; fp_state = {k: v.detach().clone() for k, v in model.state_dict().items()}
    pv_val, _ = predict(model, te["val"]); cal = calibrate(np.round(1 - pv_val[:, 0], 6), te["val"]["y"].numpy())
    q, sc, fp = quantize(fp_state)
    meta = {"classes": CLASSES, "max_lines": MAXL, "feat_dim": FEAT, "bag_dim": BAG, "d_model": D,
            "params": sum(v.numel() for v in fp_state.values()), "promoted_seed": promoted, "calibration": cal,
            "int8_scheme": "per-channel weights-only symmetric INT8 (biases/norms FP32)",
            "schema_version": "m2-vacuity-radar-stage-m2b-v2", "corpus_sha256": man["corpus_sha256"]}
    iq = Radar(); iq.load_state_dict(dequantize({"qstate": q, "scales": sc, "fp32": fp})); iq.eval()
    probs_by["M2_vacuity_radar"], plines = predict(iq, te["test"])
    b0 = b0_predict(sp["test"]); probs_by["B0_regex"] = np.stack([p for p, _ in b0])
    b0kw = b0_keyword_recalls(sp["test"])
    rows, nls = sp["test"], [e["nlines"] for e in exs["test"]]
    line_scores = {"B0_regex": np.stack([l for _, l in b0]), "M2_vacuity_radar": plines,
                   "B1_tfidf_linear": None, "B2_struct_mlp": None}
    models, per_ex, yps, rprobs = {}, {k: [] for k in probs_by}, {}, {}
    for name, pr in probs_by.items():
        pr = np.round(pr, 6); rprobs[name] = pr; yp = pr.argmax(1); yps[name] = yp
        t3 = [top3_lines(line_scores[name][i], nls[i]) for i in range(len(rows))] if line_scores[name] is not None else None
        m = slice_metrics(rows, yt, yp, t3)
        m["overall_macro_f1"] = macro_f1(yt, yp); m["overall_macro_auroc"] = macro_auroc(yt, pr); models[name] = m
        for i in range(len(rows)):
            per_ex[name].append({"y_pred": CLASSES[int(yp[i])], "p_vacuous": round(float(1 - pr[i, 0]), 6),
                                 "probs": pr[i].tolist(), "top3_lines": t3[i] if t3 is not None else None})
    models["B0_regex"]["obfuscated"]["keyword_recall"] = b0kw["ast_mutant_obfuscated"]
    models["B0_regex"]["real_audit_catch"]["keyword_recall"] = b0kw["real_audit_catch"]
    models["B0_regex"]["direct_keyword_recall"] = b0kw["ast_mutant_direct"]
    fp_probs, _ = predict(model, te["test"])
    agree = float((fp_probs.argmax(1) == yps["M2_vacuity_radar"]).mean())
    max_err = float(np.abs(fp_probs - rprobs["M2_vacuity_radar"]).max())
    lat = []
    for r in rows[:200]:
        t1 = time.perf_counter(); sb = single_batch(r["snippet"], r["language"])
        with torch.no_grad():
            iq(sb)
        lat.append((time.perf_counter() - t1) * 1000)
    p50, p99 = float(np.percentile(lat, 50)), float(np.percentile(lat, 99))
    EXPORT.mkdir(parents=True, exist_ok=True)
    int8_path, fp32_path = EXPORT / "m2_radar_int8.pt", EXPORT / "m2_radar_fp32.pt"
    torch.save({"meta": meta, "qstate": q, "scales": sc, "fp32": fp}, int8_path)
    torch.save({"meta": meta, "state": fp_state}, fp32_path)
    int8_sha, fp32_sha = sha(int8_path.read_bytes()), sha(fp32_path.read_bytes())
    int8_mib = int8_path.stat().st_size / 2 ** 20; pred_path = EXPORT / "test_predictions_aligned.jsonl"
    mdef = ("macro_f1 over classes with test support; macro_auroc one-vs-rest; slice recall=correct-class "
            "(y_pred==y_true); slice precision/F1=correct-class TP vs real_clean false alarms (FPR-aware); "
            "real_clean fpr=binary false-alarm rate; B0 keyword_recall=class-conditional frozen null "
            "(true label in naive_hits); KG-1 obf lift vs B0 frozen keyword null; line_top3 over examples "
            "with spans (B1/B2 n/a: no learned line head)")
    with pred_path.open("w") as fh:
        fh.write(json.dumps({"_meta": {"schema_version": meta["schema_version"], "n_test": len(rows),
            "corpus_sha256": man["corpus_sha256"], "classes": CLASSES, "promoted_seed": promoted,
            "calibration": cal, "metric_definitions": mdef}}, sort_keys=True) + "\n")
        for i, r in enumerate(rows):
            fh.write(json.dumps({"id": r["id"], "origin": r["origin"], "y_true": r["label"],
                "models": {k: per_ex[k][i] for k in per_ex}, "nlines": nls[i]}, sort_keys=True) + "\n")
    cfg = {"architecture": "dilated-conv1d(1,2)+line-attention hybrid",
           "dims": {"max_lines": MAXL, "feat_dim": FEAT, "bag_dim": BAG, "d_model": D},
           "training": {"epochs": 15, "batch_size": 64, "lr": 3e-3, "seeds": SEEDS, "catch_weight": 2.0,
                        "catch_weight_tuned_on": "val only", "seed_before_construction": True},
           "features": "40-dim line vector (8 stats + 24 keyword flags + 8 hashed token buckets); char 3-5 + token hashed bags 512+256; B1 tfidf 6144+2048 train-fit idf",
           "int8_scheme": meta["int8_scheme"], "calibration": cal, "classes": CLASSES,
           "corpus_sha256": man["corpus_sha256"], "schema_version": meta["schema_version"]}
    jdump(EXPORT / "config.json", cfg)
    manifest = {"int8_file": int8_path.name, "int8_sha256": int8_sha, "fp32_file": fp32_path.name,
                "fp32_sha256": fp32_sha, "params": meta["params"], "classes": CLASSES, "calibration": cal,
                "promoted_seed": promoted, "schema_version": meta["schema_version"],
                "int8_scheme": meta["int8_scheme"], "corpus_sha256": man["corpus_sha256"]}
    jdump(EXPORT / "model_manifest.json", manifest)
    sums = {p.name: sha(p.read_bytes()) for p in (int8_path, fp32_path, EXPORT / "config.json",
            EXPORT / "model_manifest.json", pred_path)}
    sums["data/vacuity_corpus_v2.jsonl"] = man["corpus_sha256"]
    (EXPORT / "SHA256SUMS").write_text("".join(f"{h}  {n}\n" for n, h in sorted(sums.items())))
    m2m, b0m, b1m = models["M2_vacuity_radar"], models["B0_regex"], models["B1_tfidf_linear"]
    kg1 = {"obf_lift_vs_b0": m2m["obfuscated"]["recall"] - b0kw["ast_mutant_obfuscated"],
           "obf_recall_ge_0.70": m2m["obfuscated"]["recall"] >= 0.70,
           "obf_precision_ge_0.85": m2m["obfuscated"]["precision"] >= 0.85,
           "macro_f1_ge_b1": m2m["overall_macro_f1"] >= b1m["overall_macro_f1"],
           "obf_f1_ge_b1": m2m["obfuscated"]["f1"] >= b1m["obfuscated"]["f1"],
           "line_top3_ge_0.65": (m2m["line_top3_hit"] or 0.0) >= 0.65,
           "real_catch_recall_ge_0.50": m2m["real_audit_catch"]["recall"] >= 0.50,
           "real_clean_fpr_le_0.25": m2m["real_clean"]["fpr"] <= 0.25}
    kg1["pass"] = kg1["obf_lift_vs_b0"] >= 0.40 and all(v for k, v in kg1.items() if k != "obf_lift_vs_b0")
    kg2 = {"int8_mib": int8_mib, "int8_le_4mib": int8_mib <= 4.0, "p99_ms": p99, "p99_le_15ms": p99 <= 15.0,
           "int8_fp32_max_abs_err": max_err, "err_le_0.05": max_err <= 0.05,
           "label_agreement": agree, "agreement_ge_0.98": agree >= 0.98, "gpu": 0}
    kg2["pass"] = all(v for v in kg2.values() if isinstance(v, bool))
    py, env = sys.executable, dict(os.environ, CUDA_VISIBLE_DEVICES="")
    smoke = subprocess.run([py, "-I", "-B", str(HERE / "vacuity_infer.py"), "--self-test"],
                           capture_output=True, text=True, env=env)
    with tempfile.TemporaryDirectory() as tmpd:
        tmp = Path(tmpd)
        jdump(tmp / "model_manifest.json", dict(manifest, int8_sha256="0" * 64))
        (tmp / int8_path.name).write_bytes(int8_path.read_bytes())
        shutil.copyfile(EXPORT / "SHA256SUMS", tmp / "SHA256SUMS")
        bad = subprocess.run([py, "-I", "-B", str(HERE / "vacuity_infer.py"), "--self-test", "--model-dir", str(tmp)],
                             capture_output=True, text=True, env=env)
    bad_tail = scrub(bad.stderr.strip().splitlines()[-1])[-300:] if bad.stderr.strip() else ""
    kg3 = {"r5_macro_f1": r5_f1, "r5_collapses_lt_0.15": r5_f1 < 0.15, "cli_self_test_ok": smoke.returncode == 0,
           "corrupted_sha_fail_closed": bad.returncode != 0 and "SHA-256" in bad.stderr,
           "cli_self_test_rc": smoke.returncode, "corrupted_sha_rc": bad.returncode,
           "corrupted_sha_stderr_tail": bad_tail}
    kg3["pass"] = all(v for k, v in kg3.items() if isinstance(v, bool))
    verdict = {"schema_version": meta["schema_version"],
               "generated_utc": time.strftime("%Y-%m-%dT%H:%M:%SZ", time.gmtime()),
               "corpus_sha256": man["corpus_sha256"], "n_test": len(rows), "classes": CLASSES,
               "models": models, "seed_val_macro_f1": seed_val, "promoted_seed": promoted,
               "r5_null": {"macro_f1": r5_f1, "collapsed": r5_f1 < 0.15},
               "kg": {"KG-1": kg1, "KG-2": kg2, "KG-3": kg3}, "params": meta["params"],
               "b2_params": sum(v.numel() for v in b2.state_dict().values()), "int8_mib": int8_mib,
               "latency_ms": {"p50": p50, "p99": p99},
               "int8_fp32": {"label_agreement": agree, "max_abs_err": max_err}, "calibration": cal,
               "int8_scheme": meta["int8_scheme"], "metric_definitions": mdef,
               "train_wall_seconds": round(time.time() - t0, 2), "extract_seconds": round(t_extract, 2),
               "sha256": {"int8": int8_sha, "fp32": fp32_sha, "predictions": sums[pred_path.name]}}
    jdump(HERE / "STAGE_M2_VERDICT.json", verdict)
    print(json.dumps({"promoted_seed": promoted, "seed_val": seed_val, "r5_f1": r5_f1,
        "models": {k: {"f1": v["overall_macro_f1"], "auroc": v["overall_macro_auroc"],
            "obf_recall": v["obfuscated"]["recall"], "obf_prec": v["obfuscated"]["precision"],
            "obf_f1": v["obfuscated"]["f1"], "catch_recall": v["real_audit_catch"]["recall"],
            "catch_f1": v["real_audit_catch"]["f1"], "clean_fpr": v["real_clean"]["fpr"],
            "top3": v["line_top3_hit"]} for k, v in models.items()},
        "b0_obf_keyword_null": b0kw["ast_mutant_obfuscated"],
        "kg": {k: v["pass"] for k, v in verdict["kg"].items()}, "params": meta["params"],
        "int8_mib": round(int8_mib, 3), "p50": round(p50, 3), "p99": round(p99, 3), "agree": agree,
        "max_err": round(max_err, 5), "wall_s": verdict["train_wall_seconds"],
        "extract_s": verdict["extract_seconds"], "cal": cal}, indent=1))
    check(kg1["pass"] and kg2["pass"] and kg3["pass"], "kill gate failure (fail-closed)")
if __name__ == "__main__":
    main()
