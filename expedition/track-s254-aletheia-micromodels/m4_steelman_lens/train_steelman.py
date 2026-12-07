"""Clean-slate fast M4b trainer for aletheia-steelman-lens (CPU-only, vectorized).

Fits vocab/TF-IDF/scaler on TRAIN ONLY, pre-tensorizes once, trains B1/B2/M4 x3 seeds
plus an R5 shuffled-label null, exports INT8 + ID-aligned test predictions + SHA256SUMS,
and writes STAGE_M4_VERDICT.json. No bare asserts; weights/preds live under $HOME/hf-releases.
"""
from __future__ import annotations

import json
import sys
import time
from datetime import datetime, timezone
from pathlib import Path

import numpy as np
import torch

sys.path.insert(0, str(Path(__file__).resolve().parent))
import steelman_infer as SI  # noqa: E402

torch.set_num_threads(8)
SEEDS = [42, 137, 2026]
TRACK = Path(__file__).resolve().parent
REL = SI.release_dir()
MODELS = ["B0_keyword", "B1_tfidf_linear", "B2_concat_mlp", "M4_steelman_lens", "R5_shuffled_null"]


def need(cond, msg):
    if not cond:
        raise RuntimeError(msg)


def load_rows():
    rows = [json.loads(ln) for ln in SI.corpus_path().read_text().splitlines() if ln.strip()]
    need(len(rows) == 2943, f"expected 2943 rows, got {len(rows)}")
    return rows


def slice_metrics(y2, y5, p2, p5, pred2, pred5, origin, mask):
    out = {}
    for head, yt, pp, pr in (("l2", y2, p2, pred2), ("l5", y5, p5, pred5)):
        out[head] = {"macro_f1": SI.macro_f1(yt[mask], pr[mask]),
                     "macro_auroc": SI.macro_auroc(yt[mask], pp[mask])}
    out["n"] = int(mask.sum())
    return out


def main():
    t0 = time.perf_counter()
    need(not torch.cuda.is_available(), "CUDA must be unavailable (CPU-only guard)")
    rows = load_rows()
    split = np.array([r["split"] for r in rows])
    origin = np.array([r["origin"] for r in rows])
    tr = torch.tensor(np.where(split == "train")[0], dtype=torch.long)
    va = torch.tensor(np.where(split == "val")[0], dtype=torch.long)
    te = np.where(split == "test")[0]
    need(len(tr) == 1913 and len(va) == 441 and len(te) == 589, "split sizes mismatch")
    y2 = torch.tensor([SI.LABELS_L2.index(r["l2_label"]) for r in rows], dtype=torch.long)
    y5 = torch.tensor([SI.LABELS_L5.index(r["l5_label"]) for r in rows], dtype=torch.long)

    feat = SI.Featurizer(2048).fit([rows[i] for i in tr.numpy()])
    tp = time.perf_counter()
    T = feat.transform(rows)
    tensor_secs = time.perf_counter() - tp
    V = len(feat.vocab)

    # B0 keyword baseline (deterministic, all rows)
    b0 = [SI.keyword_baseline(r["claim_text"], r["evidence_excerpt"]) for r in rows]
    preds = {"B0_keyword": (np.array([b[0] for b in b0])[te], np.array([b[1] for b in b0])[te],
                            np.stack([b[2] for b in b0])[te], np.stack([b[3] for b in b0])[te], None)}

    # B1 linear (single deterministic seed)
    b1 = SI.TfidfLinear(V)
    b1, b1_val = SI.fit_classifier(b1, "B1", T, y2, y5, tr, va, 42, epochs=30, bs=256, lr=0.05)
    preds["B1_tfidf_linear"] = SI.evaluate(b1, "B1", T, torch.tensor(te))

    # B2 concat MLP x3 seeds, promote best val
    b2_best, b2_val, b2_seed = None, -1.0, None
    for s in SEEDS:
        m = SI.ConcatMLP(V)
        m, vf = SI.fit_classifier(m, "B2", T, y2, y5, tr, va, s)
        if vf > b2_val:
            b2_best, b2_val, b2_seed = m, vf, s
    preds["B2_concat_mlp"] = SI.evaluate(b2_best, "B2", T, torch.tensor(te))

    # M4 dual-stream x3 seeds, promote best val
    m4_best, m4_val, m4_seed, m4_seedvals = None, -1.0, None, {}
    for s in SEEDS:
        m = SI.DualStreamLens(V)
        m, vf = SI.fit_classifier(m, "M4", T, y2, y5, tr, va, s)
        m4_seedvals[str(s)] = vf
        if vf > m4_val:
            m4_best, m4_val, m4_seed = m, vf, s
    preds["M4_steelman_lens"] = SI.evaluate(m4_best, "M4", T, torch.tensor(te))

    # R5 shuffled-label null: same promoted architecture, train labels permuted (seed 2026)
    rng = np.random.default_rng(2026)
    y2n, y5n = y2.clone(), y5.clone()
    trn = tr.numpy()
    y2n[tr] = y2[tr][torch.tensor(rng.permutation(len(trn)))]
    y5n[tr] = y5[tr][torch.tensor(rng.permutation(len(trn)))]
    null = SI.DualStreamLens(V)
    null, _ = SI.fit_classifier(null, "M4", T, y2n, y5n, tr, va, 42)
    preds["R5_shuffled_null"] = SI.evaluate(null, "M4", T, torch.tensor(te))
    train_secs = time.perf_counter() - t0

    # Abstention threshold calibrated on VAL (max coverage s.t. confident-acc >= 0.95)
    _, _, _, _, ab_va = SI.evaluate(m4_best, "M4", T, va)
    o2v, o5v, _, _, _ = SI.evaluate(m4_best, "M4", T, va)
    corr_va = (o2v == y2[va].numpy()) & (o5v == y5[va].numpy())
    conf_va = ab_va[:, 1]
    tau, best_cov = 0.5, -1.0
    for cand in np.arange(0.30, 0.96, 0.05):
        m = conf_va >= cand
        if m.sum() == 0:
            continue
        acc = corr_va[m].mean()
        cov = m.mean()
        if acc >= 0.95 and cov > best_cov:
            tau, best_cov = float(cand), float(cov)
    te_idx = torch.tensor(te)
    p2, p5, pp2, pp5, ab = preds["M4_steelman_lens"]
    conf_te = ab[:, 1]
    conf_mask = conf_te >= tau
    corr_te = (p2 == y2[te].numpy()) & (p5 == y5[te].numpy())

    # INT8 export + agreement + latency
    REL.mkdir(parents=True, exist_ok=True)
    ck = REL / "m4_steelman_lens_int8.pt"
    meta = {"model": "aletheia-steelman-lens", "promoted_seed": m4_seed, "abstain_tau": tau,
            "labels_l2": SI.LABELS_L2, "labels_l5": SI.LABELS_L5, "train_only_fit": True}
    SI.save_int8(ck, m4_best, feat, meta)
    qmodel, qfeat, _ = SI.load_int8(ck)
    qp2, qp5, qpp2, qpp5, _ = SI.evaluate(qmodel, "M4", T, te_idx)
    agree = float(np.mean((qp2 == p2) & (qp5 == p5)))
    max_err = float(max(np.abs(qpp2 - pp2).max(), np.abs(qpp5 - pp5).max()))
    lat = []
    for i in range(210):
        r = rows[te[i % len(te)]]
        ts = time.perf_counter()
        SI.predict_pair(qmodel, qfeat, r["claim_text"], r["evidence_excerpt"], tau)
        dt = (time.perf_counter() - ts) * 1000
        if i >= 10:
            lat.append(dt)
    p50, p99 = float(np.percentile(lat, 50)), float(np.percentile(lat, 99))
    mib = ck.stat().st_size / (1024 * 1024)

    # ID-aligned test predictions (all models) + metrics
    real = origin[te] == "real_expedition"
    overall = np.ones(len(te), dtype=bool)
    pred_rows, metrics = [], {}
    for name in MODELS:
        d2, d5, pr2, pr5, _ = preds[name]
        metrics[name] = {"test": {
            "real_expedition": slice_metrics(y2[te].numpy(), y5[te].numpy(), pr2, pr5, d2, d5, origin[te], real),
            "overall": slice_metrics(y2[te].numpy(), y5[te].numpy(), pr2, pr5, d2, d5, origin[te], overall)}}
    for j, i in enumerate(te):
        r = rows[i]
        entry = {"id": r["id"], "origin": r["origin"], "group_id": r["group_id"],
                 "l2_true": int(y2[i]), "l5_true": int(y5[i]), "models": {}}
        for name in MODELS:
            d2, d5, pr2, pr5, _ = preds[name]
            entry["models"][name] = {"l2_pred": int(d2[j]), "l5_pred": int(d5[j]),
                                     "l2_probs": pr2[j].tolist(), "l5_probs": pr5[j].tolist()}
        entry["abstain"] = {"flag": "CONFIDENT" if conf_mask[j] else "UNCERTAIN",
                            "prob_confident": float(conf_te[j])}
        pred_rows.append(entry)
    pred_path = REL / "test_predictions_aligned.jsonl"
    pred_path.write_text("".join(json.dumps(e) + "\n" for e in pred_rows))

    corpus_sha = SI.sha256_file(SI.corpus_path())
    sums = {ck.name: SI.sha256_file(ck), pred_path.name: SI.sha256_file(pred_path),
            "data/steelman_corpus.jsonl": corpus_sha}
    (REL / "SHA256SUMS").write_text("".join(f"{h}  {n}\n" for n, h in sums.items()))

    def params(m):
        return int(sum(p.numel() for p in m.parameters()))

    b0_l2_real = metrics["B0_keyword"]["test"]["real_expedition"]["l2"]["macro_f1"]
    b0_l5_all = metrics["B0_keyword"]["test"]["overall"]["l5"]["macro_f1"]
    m4_l2_real = metrics["M4_steelman_lens"]["test"]["real_expedition"]["l2"]["macro_f1"]
    m4_l5_all = metrics["M4_steelman_lens"]["test"]["overall"]["l5"]["macro_f1"]
    kg1 = bool(m4_l2_real > b0_l2_real and m4_l5_all > b0_l5_all)
    kg2 = bool(mib <= 22.0 and p99 <= 15.0 and agree >= 0.98 and max_err <= 0.03)
    null_l2 = metrics["R5_shuffled_null"]["test"]["overall"]["l2"]["macro_f1"]
    null_l5 = metrics["R5_shuffled_null"]["test"]["overall"]["l5"]["macro_f1"]

    verdict = {
        "schema": "m4-steelman-lens-stage-m4b-v1",
        "generated_utc": datetime.now(timezone.utc).isoformat(),
        "model": "aletheia-steelman-lens", "device": "cpu",
        "corpus_sha256": corpus_sha, "n_total": len(rows),
        "splits": {"train": len(tr), "val": len(va), "test": len(te)},
        "vocab_size": V, "tensorize_secs": round(tensor_secs, 3), "train_secs": round(train_secs, 3),
        "seeds": SEEDS, "promoted_seed": m4_seed, "m4_seed_val_f1": m4_seedvals,
        "b2_promoted_seed": b2_seed, "b1_val_f1": b1_val,
        "params": {"B1_tfidf_linear": params(b1), "B2_concat_mlp": params(b2_best),
                   "M4_steelman_lens": params(m4_best)},
        "models": metrics,
        "reference_b0": {"l2_real_macro_f1": 0.5838, "l5_real_macro_f1": 0.7472,
                         "l2_overall_macro_f1": 0.5787, "l5_overall_macro_f1": 0.7926},
        "abstention": {"tau": tau, "test_coverage_confident": float(conf_mask.mean()),
                       "test_acc_confident": float(corr_te[conf_mask].mean()) if conf_mask.any() else None,
                       "test_acc_uncertain": float(corr_te[~conf_mask].mean()) if (~conf_mask).any() else None},
        "int8": {"path": str(ck), "mib": round(mib, 4), "sha256": sums[ck.name],
                 "agreement": agree, "max_abs_err": max_err, "p50_ms": round(p50, 4), "p99_ms": round(p99, 4)},
        "r5_null": {"l2_overall_macro_f1": null_l2, "l5_overall_macro_f1": null_l5,
                    "shuffle_seed": 2026, "near_chance": bool(null_l2 <= 0.45 and null_l5 <= 0.45)},
        "kg": {
            "KG1": {"pass": kg1, "m4_l2_real": m4_l2_real, "b0_l2_real": b0_l2_real,
                    "m4_l5_overall": m4_l5_all, "b0_l5_overall": b0_l5_all,
                    "l2_real_target_0.6838_met": bool(m4_l2_real >= 0.6838),
                    "l5_overall_target_0.8726_met": bool(m4_l5_all >= 0.8726)},
            "KG2": {"pass": kg2, "mib": round(mib, 4), "p99_ms": round(p99, 4),
                    "agreement": agree, "max_abs_err": max_err, "weights_in_expedition": 0},
            "KG3": {"status": "pending_test_run"}},
        "artifacts": {"checkpoint": str(ck), "predictions": str(pred_path),
                      "sha256sums": str(REL / "SHA256SUMS"), "sums": sums},
        "caveats": ["real-only L5_VOCAB_SMUGGLING test support=1 (Law-3); overall support=20",
                    "B0_keyword is a clean-slate reimplementation; manifest reference numbers reported separately",
                    "advisory-only: Tier-0 Lean kernel checks remain the sole accept authority"],
    }
    (TRACK / "STAGE_M4_VERDICT.json").write_text(json.dumps(verdict, indent=2) + "\n")

    print(f"tensorize={tensor_secs:.2f}s train={train_secs:.2f}s V={V} promoted_seed={m4_seed}")
    print(f"params M4={params(m4_best)} B2={params(b2_best)} B1={params(b1)}")
    print(f"INT8 {mib:.3f} MiB agree={agree:.4f} max_err={max_err:.5f} p50={p50:.3f} p99={p99:.3f} ms")
    print(f"KG1={kg1} KG2={kg2} null_l2={null_l2:.4f} null_l5={null_l5:.4f} tau={tau:.2f}")
    for name in MODELS:
        mr = metrics[name]["test"]["real_expedition"]
        mo = metrics[name]["test"]["overall"]
        print(f"{name:20s} real L2={mr['l2']['macro_f1']:.4f} L5={mr['l5']['macro_f1']:.4f} | "
              f"all L2={mo['l2']['macro_f1']:.4f} L5={mo['l5']['macro_f1']:.4f}")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
