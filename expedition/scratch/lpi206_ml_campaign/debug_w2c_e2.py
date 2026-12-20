#!/usr/bin/env python3
"""Debug E2 scale/confound diagnostics for W2C (scratch, not part of suite)."""
import os, sys
os.environ["HF_HUB_OFFLINE"] = "1"
os.environ["CUDA_VISIBLE_DEVICES"] = ""
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import numpy as np
import importlib.util
spec = importlib.util.spec_from_file_location(
    "probe", os.path.join(os.path.dirname(os.path.abspath(__file__)),
                          "probe_w2c_universal_cathedral.py"))
P = importlib.util.module_from_spec(spec)
spec.loader.exec_module(P)

bat = P.build_battery()
texts = [e["text"] for e in bat]

recs = {}
for name, repo in [("qwen05", "Qwen/Qwen2.5-0.5B"), ("smollm2", "HuggingFaceTB/SmolLM2-360M")]:
    path = P.snapshot_path(repo)
    tok, mdl = P.load_hf(path, False)
    recs[name] = P.extract_hf(tok, mdl, texts)
    del mdl
    import gc; gc.collect()

A, B = recs["qwen05"], recs["smollm2"]
MA, MB = A["mean"], B["mean"]
n = MA.shape[0]
cacheA = P.build_pca_cache(MA, "qwen05")
cacheB = P.build_pca_cache(MB, "smollm2")

for k in (8, 16, 32):
    print(f"--- k={k} ---")
    for g in (0.0, 0.5, 1.0):
        lA = int(round(g * (MA.shape[1] - 1)))
        lB = int(round(g * (MB.shape[1] - 1)))
        X = MA[:, lA, :]; Y = MB[:, lB, :]
        Xc, Yc = P.center_rows(X), P.center_rows(Y)
        Xp = Xc @ cacheA[lA][:, :k]
        Yp = Yc @ cacheB[lB][:, :k]
        a = float(np.sum(Xp ** 2)); b = float(np.sum(Yp ** 2))
        M = Xp.T @ Yp
        sv = np.linalg.svd(M, compute_uv=False)
        Q, res_O = P.procrustes_O(Xp, Yp)
        # scale-normalized variants
        Xn = Xp / np.sqrt(a); Yn = Yp / np.sqrt(b)
        Qn, res_On = P.procrustes_O(Xn, Yn)
        cka_k = P.linear_cka(Xp, Yp)
        # null
        rng = np.random.default_rng(0)
        null_res = []
        null_resn = []
        for _ in range(20):
            Yperm = Yp[rng.permutation(n)]
            _, rp = P.procrustes_O(Xp, Yperm)
            null_res.append(rp)
            Ypermn = Yperm / np.sqrt(b)
            _, rpn = P.procrustes_O(Xn, Ypermn)
            null_resn.append(rpn)
        print(f"g={g}: ||Xp||^2={a:.3e} ||Yp||^2={b:.3e} ratio={a/b:.3f} "
              f"nucM={sv.sum():.3e} sv[0]={sv[0]:.3e} sv[-1]={sv[-1]:.3e} "
              f"resO={res_O:.4f} resO_norm={res_On:.4f} cka_k={cka_k:.4f} "
              f"nullResO={np.mean(null_res):.4f} nullResO_norm={np.mean(null_resn):.4f} "
              f"detQ={int(np.sign(np.linalg.det(Q)))} detQn={int(np.sign(np.linalg.det(Qn)))}")
