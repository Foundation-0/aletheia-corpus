#!/usr/bin/env python3
"""Val-only p_vacuous threshold check for M2-v2 (frozen INT8 checkpoint, ZERO retrain).

Val predictions were not exported; they are derived live, id-aligned, from the
SHA-256-verified INT8 checkpoint on the val split ONLY. Test is never touched.
Advisory analysis: STAGE_M2_VERDICT.json and the shipped calibration stay unchanged.
"""
from __future__ import annotations

import json
import os
import sys

os.environ["CUDA_VISIBLE_DEVICES"] = ""
sys.path.insert(0, os.path.join(os.path.expanduser("~"), "Projects", "expedition",
                                "track-s254-aletheia-micromodels", "m2_vacuity_radar"))

import numpy as np
import torch

import vacuity_infer as vi
import train_vacuity_v2 as tvv

torch.set_num_threads(4)


def main() -> None:
    model, meta, sha = vi.load_model()
    _, sp = tvv.load_corpus()
    rows = sp["val"]
    te = tvv.tensorize(rows, [tvv.extract(r) for r in rows])
    pq, pl = tvv.predict(model, te)
    yt = te["y"].numpy()
    pv = 1.0 - pq[:, 0]
    yp0 = pq.argmax(1)
    top3 = [tvv.top3_lines(pl[i], int(te["mask"][i].sum())) for i in range(len(rows))]
    base = tvv.slice_metrics(rows, yt, yp0, top3)
    base_f1 = tvv.macro_f1(yt, yp0)
    out = {"model_sha256": sha, "n_val": len(rows),
           "shipped_calibration": meta["calibration"],
           "default_argmax": {"obf_precision": base["obfuscated"]["precision"],
                              "obf_recall": base["obfuscated"]["recall"],
                              "obf_f1": base["obfuscated"]["f1"],
                              "val_macro_f1": base_f1},
           "sweep": []}
    for t in np.arange(0.50, 0.96, 0.05):
        t = round(float(t), 2)
        yp = np.where(pv >= t, yp0, 0)
        sm = tvv.slice_metrics(rows, yt, yp, top3)
        f1 = tvv.macro_f1(yt, yp)
        out["sweep"].append({"t_suspect": t,
                             "obf_precision": sm["obfuscated"]["precision"],
                             "obf_recall": sm["obfuscated"]["recall"],
                             "obf_f1": sm["obfuscated"]["f1"],
                             "val_macro_f1": f1,
                             "macro_f1_no_hurt": bool(f1 >= base_f1 - 1e-12),
                             "obf_precision_ge_0.85": bool(sm["obfuscated"]["precision"] >= 0.85)})
    ok = [s for s in out["sweep"] if s["obf_precision_ge_0.85"] and s["macro_f1_no_hurt"]]
    out["val_calibrated_candidate"] = ok[0] if ok else None
    print(json.dumps(out, indent=1, sort_keys=True))


if __name__ == "__main__":
    main()
