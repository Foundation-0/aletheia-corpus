#!/usr/bin/env python3
"""LPI-332 T1 $0 probe: Turing (1948) condition measures as closed-form
per-layer quantization-damage predictors on real Qwen2.5-1.5B.

For each of the 28 layers x 7 projections:
  H = X^T X (2048 calibration tokens, fp32), damped Hd = H + lam*I,
  lam = 0.01 * mean(diag(H)).
  Turing 1948 measures:
    M(H) = n * max|H_ij| * max|(Hd^-1)_ij|     (entrywise max-norm condition)
    N(H) = (1/n) * ||H||_F * ||Hd^-1||_F       (Frobenius condition)
  Controls (modern NLA):
    kappa2(Hd), Cholesky growth g = max|R_ij|/max|H_ij|, diag(Hd^-1) stats.
Per-layer damage: ternary RTN (per-row alpha = max|w|) applied to ONE layer
at a time; damage_l = PPL_l - PPL_base on 4x256 WT2 targets.
Gate: Spearman rho between per-layer damage rank and each measure rank.
  PASS (survive as N1 closed-form predictor): rho >= 0.7 for M or N.
  KILL: rho < 0.5 for all measures.
"""
import os, json, hashlib, time
os.environ["HF_HUB_OFFLINE"] = "1"
os.environ["TOKENIZERS_PARALLELISM"] = "false"
os.environ["PYTORCH_CUDA_ALLOC_CONF"] = "expandable_segments:True"
import torch
import numpy as np
import pyarrow.parquet as pq
from scipy.stats import spearmanr

t0 = time.time()
torch.manual_seed(332)
DEV = "cuda"
torch.backends.cuda.matmul.allow_tf32 = False
torch.backends.cudnn.allow_tf32 = False

SNAP = os.path.expanduser(
    "~/.cache/huggingface/hub/models--Qwen--Qwen2.5-1.5B/snapshots/8faed761d45a263340a0528343f099c05c9a4323")
WT_DIR = os.path.expanduser(
    "~/.cache/huggingface/hub/datasets--Salesforce--wikitext/snapshots/"
    "b08601e04326c79dfdd32d625aee71d232d685c3/wikitext-2-raw-v1")

from transformers import AutoModelForCausalLM, AutoTokenizer
tok = AutoTokenizer.from_pretrained(SNAP, local_files_only=True)
model = AutoModelForCausalLM.from_pretrained(SNAP, local_files_only=True,
                                             torch_dtype=torch.bfloat16).to(DEV).eval()
NL = len(model.model.layers)
PROJS = ["q_proj", "k_proj", "v_proj", "o_proj", "gate_proj", "up_proj", "down_proj"]

def get_proj(l, name):
    m = model.model.layers[l]
    return getattr(m.self_attn, name) if name.endswith(("q_proj", "k_proj", "v_proj", "o_proj")) \
        else getattr(m.mlp, name)

# ---- calibration activations (2048 tokens = 4 x 512) ----
texts = [t for t in pq.read_table(os.path.join(WT_DIR, "train-00000-of-00001.parquet"))
         .column("text").to_pylist() if len(t) > 400][:4]
acts = {(l, p): [] for l in range(NL) for p in PROJS}
hooks = []
def mkhook(l, p):
    def f(mod, inp, out):
        acts[(l, p)].append(inp[0].detach().to("cpu", torch.float32))
    return f
for l in range(NL):
    for p in PROJS:
        hooks.append(get_proj(l, p).register_forward_hook(mkhook(l, p)))
with torch.no_grad():
    for t in texts:
        ids = tok(t, return_tensors="pt").input_ids.to(DEV)[:, :512]
        model(ids)
for h in hooks:
    h.remove()
X = {k: torch.cat(v, 0) for k, v in acts.items() if v}
print(f"[acts] collected {sum(v.shape[0] for v in X.values())} rows t={time.time()-t0:.1f}s", flush=True)

# ---- per-projection Hessians + Turing measures ----
def measures(H, w):
    n = H.shape[0]
    lam = 0.01 * H.diagonal().mean().item()
    Hd = H + lam * torch.eye(n, device=DEV)
    R = torch.linalg.cholesky(Hd)          # lower
    Hinv = torch.cholesky_solve(torch.eye(n, device=DEV), R)
    maxH = H.abs().max().item()
    maxHi = Hinv.abs().max().item()
    M = n * maxH * maxHi
    N = (H.norm() * Hinv.norm() / n).item()
    # kappa2 via power iteration for lambda_max(H); lambda_min(H)=0 (rank<=2048)
    v = torch.randn(n, device=DEV)
    v = v / v.norm()
    for _ in range(60):
        v = H @ v
        v = v / v.norm()
    lmax = float(v @ (H @ v))
    kap = (lmax + lam) / lam
    growth = float(R.abs().max() / maxH)
    d = Hinv.diagonal()
    return {"M": M, "N": N, "kappa2": kap, "growth": growth,
            "lam": lam, "lmax": lmax,
            "diagHinv_min": float(d.min()), "diagHinv_mean": float(d.mean()),
            "diagHinv_max": float(d.max()),
            "maxH": maxH, "maxHinv": maxHi}

proj_meas = {}
for l in range(NL):
    for p in PROJS:
        Xl = X[(l, p)].to(DEV)
        H = Xl.T @ Xl
        w = get_proj(l, p).weight.data.float()
        proj_meas[f"{l}.{p}"] = measures(H, w)
        del Xl, H
        torch.cuda.empty_cache()
    print(f"[H] layer {l} done t={time.time()-t0:.1f}s", flush=True)

# ---- per-layer damage: ternary RTN one layer at a time ----
eval_texts = [t for t in pq.read_table(os.path.join(WT_DIR, "test-00000-of-00001.parquet"))
              .column("text").to_pylist() if len(t) > 200][:4]
eval_ids = [tok(t, return_tensors="pt").input_ids.to(DEV)[:, :256] for t in eval_texts]

def ppl():
    tot, cnt = 0.0, 0
    with torch.no_grad():
        for ids in eval_ids:
            out = model(ids, labels=ids)
            tot += float(out.loss) * (ids.shape[1] - 1)
            cnt += ids.shape[1] - 1
    return float(torch.exp(torch.tensor(tot / cnt)))

base_ppl = ppl()
print(f"[ppl] base={base_ppl:.4f} t={time.time()-t0:.1f}s", flush=True)

damage = {}
orig = {}
for l in range(NL):
    for p in PROJS:
        mod = get_proj(l, p)
        orig[(l, p)] = mod.weight.data.clone()
        w = mod.weight.data
        alpha = w.abs().amax(dim=1, keepdim=True).clamp_min(1e-8)
        q = torch.round(w / alpha).clamp(-1, 1)
        mod.weight.data = (q * alpha).to(w.dtype)
    dmg = ppl() - base_ppl
    damage[l] = dmg
    for p in PROJS:
        get_proj(l, p).weight.data = orig[(l, p)]
    print(f"[dmg] layer {l}: +{dmg:.4f} t={time.time()-t0:.1f}s", flush=True)

# ---- aggregate per layer (max over projections) + Spearman ----
keys = ["M", "N", "kappa2", "growth", "diagHinv_min", "diagHinv_mean", "maxHinv"]
agg = {k: [] for k in keys}
dmg_list = []
for l in range(NL):
    dmg_list.append(damage[l])
    for k in keys:
        agg[k].append(max(proj_meas[f"{l}.{p}"][k] for p in PROJS))

rhos = {}
for k in keys:
    r, p = spearmanr(agg[k], dmg_list)
    rhos[k] = {"rho": float(r), "p": float(p)}

results = {
    "base_ppl": base_ppl, "damage_per_layer": {str(l): damage[l] for l in range(NL)},
    "agg_measures": {k: agg[k] for k in keys},
    "spearman": rhos,
    "proj_measures_L0_L26_L27": {f"{l}.{p}": proj_meas[f"{l}.{p}"]
                                 for l in [0, 26, 27] for p in PROJS},
    "wall_seconds": time.time() - t0,
}
out = os.path.join(os.path.dirname(os.path.abspath(__file__)), "t1_probe_results.json")
with open(out, "w") as f:
    json.dump(results, f, indent=2)
sha = hashlib.sha256(open(out, "rb").read()).hexdigest()
self_sha = hashlib.sha256(open(os.path.abspath(__file__), "rb").read()).hexdigest()
print(json.dumps(rhos, indent=1), flush=True)
print("damage:", {l: round(damage[l], 3) for l in range(NL)}, flush=True)
print(f"[receipt] results_sha256={sha}")
print(f"[receipt] script_sha256={self_sha}")
print(f"[done] wall={time.time()-t0:.1f}s")
