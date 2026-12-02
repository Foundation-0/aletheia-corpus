#!/usr/bin/env python3
"""M6 v2 root-cause diagnostic (scratch only; venv numpy/torch). Not a deliverable."""
import json, re, sys, time
from collections import Counter
import numpy as np
import torch
import torch.nn as nn
import torch.nn.functional as Fn

torch.set_num_threads(4)
ROWS = [json.loads(l) for l in open("scratch/m6_diag_corpus.jsonl") if l.strip()]
MAN = json.load(open("scratch/m6_diag_manifest.json"))
LANES = ["LANE_ML_QUANT_INFERENCE", "LANE_FORMAL_LEAN_MATH", "LANE_SYSTEMS_UI_HOOKS",
         "LANE_UPSTREAM_PR_OPS", "LANE_EXCAVATION_RESEARCH"]
SP = {s: [r for r in ROWS if r["split"] == s] for s in ("train", "val", "test")}
WORD = re.compile(r"[a-z0-9_]+")
ci = [re.compile(p, re.IGNORECASE) for p in MAN["tier0_patterns_ci"]]
cs = [re.compile(p) for p in MAN["tier0_patterns_cs"]]


def terms(text, char_k=(3, 4, 5), word_bigram=True):
    low = " ".join(text.split()).lower()
    c = Counter()
    for k in char_k:
        c.update(low[i:i + k] for i in range(len(low) - k + 1))
    w = WORD.findall(low)
    c.update(w)
    if word_bigram:
        c.update("W2:" + a + " " + b for a, b in zip(w, w[1:]))
    return c


def fit_vocab(train, D):
    df = Counter()
    for r in train:
        df.update(set(terms(r["text"])))
    order = sorted(df.items(), key=lambda kv: (-kv[1], kv[0]))[:D]
    vocab = {t: i for i, (t, _) in enumerate(order)}
    idf = np.log((1 + len(train)) / (1 + np.array([df[t] for t, _ in order]))) + 1.0
    return vocab, idf.astype(np.float32)


def vec(text, vocab, idf):
    v = np.zeros(len(vocab), np.float32)
    for t, c in terms(text).items():
        j = vocab.get(t)
        if j is not None:
            v[j] = (1.0 + np.log(c)) * idf[j]
    n = np.linalg.norm(v)
    return v / n if n > 0 else v


def macro_f1(yt, yp, c):
    cm = np.zeros((c, c), np.int64); np.add.at(cm, (yt, yp), 1)
    tp = cm.diagonal(); fp = cm.sum(0) - tp; fn = cm.sum(1) - tp
    p = np.divide(tp, tp + fp, out=np.zeros(c), where=tp + fp > 0)
    r = np.divide(tp, tp + fn, out=np.zeros(c), where=tp + fn > 0)
    return float(np.divide(2 * p * r, p + r, out=np.zeros(c), where=p + r > 0).mean())


def labels(rows):
    return (np.array([LANES.index(r["task_lane"]) for r in rows]),
            np.array([r["h4_ml_restricted"] for r in rows]),
            np.array([r["needs_batch_or_long_budget"] for r in rows]))


def report(name, model, X, key="x"):
    yl, yh, yb = labels(SP["test"])
    with torch.no_grad():
        pl, ph, pb = model(X["test"])
    pl, ph, pb = pl.softmax(1).numpy(), ph.softmax(1).numpy(), pb.softmax(1).numpy()
    lf = macro_f1(yl, pl.argmax(1), 5); hf = macro_f1(yh, ph.argmax(1), 2); bf = macro_f1(yb, pb.argmax(1), 2)
    dis = np.array([r["disguised_h4"] for r in SP["test"]])
    dr = float((ph.argmax(1)[dis] == 1).mean())
    vl, vh, vb = labels(SP["val"])
    with torch.no_grad():
        ql, qh, qb = model(X["val"])
    vc = float(np.mean([macro_f1(vl, ql.argmax(1).numpy(), 5), macro_f1(vh, qh.argmax(1).numpy(), 2),
                        macro_f1(vb, qb.argmax(1).numpy(), 2)]))
    print(f"{name:28s} val={vc:.4f} test_lane={lf:.4f} h4={hf:.4f} bud={bf:.4f} dis_recall={dr:.3f} ({int((ph.argmax(1)[dis]==1).sum())}/26)")
    return vc, lf, hf, bf, dr


def class_w(y, c):
    cnt = np.bincount(y, minlength=c).astype(np.float32)
    w = len(y) / (c * np.maximum(cnt, 1))
    return torch.tensor(w / w.mean())


def fit_linear(X, te, D, balanced=True, l2=1e-4):
    torch.manual_seed(42)
    hl, hh, hb = nn.Linear(D, 5), nn.Linear(D, 2), nn.Linear(D, 2)
    yl, yh, yb = te["train"]["y"]
    for head, yy, c in ((hl, yl, 5), (hh, yh, 2), (hb, yb, 2)):
        cw = class_w(yy.numpy(), c) if balanced else None
        W, b = head.weight, head.bias
        opt = torch.optim.LBFGS([W, b], lr=0.5, max_iter=80, history_size=20, line_search_fn="strong_wolfe")
        xx = X["train"]
        def closure():
            opt.zero_grad()
            loss = Fn.cross_entropy(xx @ W.t() + b, yy, weight=cw) + l2 * W.pow(2).sum()
            loss.backward(); return loss
        opt.step(closure)
    m = nn.Module(); m.hl, m.hh, m.hb = hl, hh, hb
    m.forward = lambda x: (hl(x), hh(x), hb(x))
    return m


class B2(nn.Module):
    def __init__(self, D, H, drop=0.3):
        super().__init__()
        self.net = nn.Sequential(nn.Linear(D, H), nn.GELU(), nn.Dropout(drop))
        self.hl, self.hh, self.hb = nn.Linear(H, 5), nn.Linear(H, 2), nn.Linear(H, 2)
    def forward(self, x):
        h = self.net(x); return self.hl(h), self.hh(h), self.hb(h)


def fit_net(m, X, te, epochs=40, lr=2e-3, wd=1e-3, bs=64, balanced=True):
    yl, yh, yb = te["train"]["y"]
    cw = [class_w(y.numpy(), c) if balanced else None for y, c in ((yl, 5), (yh, 2), (yb, 2))]
    opt = torch.optim.Adam(m.parameters(), lr=lr, weight_decay=wd)
    g = torch.Generator().manual_seed(42); n = len(yl); best = (-1, None)
    for ep in range(epochs):
        m.train(); perm = torch.randperm(n, generator=g)
        for i in range(0, n, bs):
            idx = perm[i:i + bs]
            pl, ph, pb = m(X["train"][idx])
            loss = (Fn.cross_entropy(pl, yl[idx], weight=cw[0]) + Fn.cross_entropy(ph, yh[idx], weight=cw[1])
                    + Fn.cross_entropy(pb, yb[idx], weight=cw[2]))
            opt.zero_grad(); loss.backward(); opt.step()
        m.eval()
        vl, vh, vb = labels(SP["val"])
        with torch.no_grad():
            ql, qh, qb = m(X["val"])
        vc = float(np.mean([macro_f1(vl, ql.argmax(1).numpy(), 5), macro_f1(vh, qh.argmax(1).numpy(), 2),
                            macro_f1(vb, qb.argmax(1).numpy(), 2)]))
        if vc > best[0]:
            best = (vc, {k: v.detach().clone() for k, v in m.state_dict().items()})
    m.load_state_dict(best[1]); m.eval(); return best[0]


def main():
    print("n train/val/test:", {s: len(SP[s]) for s in SP})
    # B0 lane baseline
    B0_KW = {"LANE_ML_QUANT_INFERENCE": r"\b(?:model|train\w*|quant\w*|inference|tensor\w*|checkpoint\w*|gpu|neural|lora|epoch\w*|weights?)\b",
             "LANE_FORMAL_LEAN_MATH": r"\b(?:lean|theorem\w*|proof\w*|mathlib|lemma\w*|sorry|axiom\w*|formaliz\w*)\b",
             "LANE_SYSTEMS_UI_HOOKS": r"\b(?:hook\w*|ui|desktop|widget\w*|bar|keybind\w*|monitor\w*|shell|window\w*|systemd)\b",
             "LANE_UPSTREAM_PR_OPS": r"\b(?:pr|pull request|upstream|issue\w*|merge|fork\w*|commit\w*|branch\w*|release\w*|ci)\b",
             "LANE_EXCAVATION_RESEARCH": r"\b(?:portal\w*|audit\w*|excavat\w*|ledger\w*|survey\w*|dossier\w*|research|claim\w*|frontier\w*|receipt\w*)\b"}
    B0C = {k: re.compile(v, re.IGNORECASE) for k, v in B0_KW.items()}
    def b0lane(t):
        sc = {k: len(p.findall(t)) for k, p in B0C.items()}
        b = max(sc.values())
        return next((k for k in LANES if sc[k] == b), LANES[3]) if b else LANES[3]
    yl, yh, yb = labels(SP["test"])
    b0l = np.array([LANES.index(b0lane(r["text"])) for r in SP["test"]])
    print("B0 test lane F1:", round(macro_f1(yl, b0l, 5), 4))

    for D in (2048, 4096):
        vocab, idf = fit_vocab(SP["train"], D)
        X = {s: torch.from_numpy(np.stack([vec(r["text"], vocab, idf) for r in SP[s]])) for s in SP}
        te = {s: {"y": tuple(torch.from_numpy(a) for a in labels(SP[s]))} for s in SP}
        print(f"\n=== D={D} word12+char345 ===")
        m = fit_linear(X, te, D, balanced=True)
        report(f"B1_linear_bal_D{D}", m, X)
        for H in (64, 128):
            torch.manual_seed(42); np.random.seed(42)
            b2 = B2(D, H, drop=0.3)
            fit_net(b2, X, te, epochs=40, wd=1e-3)
            report(f"B2_H{H}_D{D}", b2, X)
    # featurization latency pure-python estimate
    t0 = time.perf_counter()
    for r in SP["test"]:
        terms(r["text"])
    dt = (time.perf_counter() - t0) / len(SP["test"]) * 1000
    print(f"\npure-python terms() mean ms/test-row: {dt:.3f}")


if __name__ == "__main__":
    main()
