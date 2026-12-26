#!/usr/bin/env python3
"""LPI-332 verification + extensions for the T2a probe.

Checks (must all pass before the T2a kill is trusted):
  V1 bound validity:   ub_v >= z_v - fp32slack for all v,h,k
  V2 k=d limit:        prune(k=1536) == (V-1)/V
  V3 energy:           sum s_j^2 == sum_v ||e_v||^2
  V4 orthonormality:   ||V^T V - I||_max small
  V5 rotation exact:   Z == (H V)(E_0 V)^T up to fp32
Extensions:
  E1 T5 near-tie sweep down to FP16/BF16 rounding regimes (c <= 0.005)
  E2 T2b Good-Turing on FULL wikitext-2 (train estimate / test measure)
  E3 repaired variant: isotropic k-means cluster bound
       ub_C = h.mu_C + ||h|| * R_C  (G5/LPI-331 shape), k=1024 clusters,
     measured prune ratio + mean radius vs row norm (tests the sqrt(d)
     looseness prediction for centroid bounds).
"""
import os, json, hashlib, time, math
os.environ["HF_HUB_OFFLINE"] = "1"
os.environ["TOKENIZERS_PARALLELISM"] = "false"
os.environ["PYTORCH_CUDA_ALLOC_CONF"] = "expandable_segments:True"
import torch
import numpy as np
import pyarrow.parquet as pq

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
V, d = model.lm_head.weight.shape

# hidden states (same protocol as probe)
texts = [t for t in pq.read_table(os.path.join(WT_DIR, "test-00000-of-00001.parquet"))
         .column("text").to_pylist() if len(t) > 200][:24]
hiddens, hook_out = [], []
def hook(mod, inp, out):
    hook_out.append(out.detach())
h = model.model.norm.register_forward_hook(hook)
with torch.no_grad():
    for t in texts:
        ids = tok(t, return_tensors="pt").input_ids.to(DEV)[:, :512]
        if ids.shape[1] < 64:
            continue
        hook_out.clear()
        model(ids)
        hs = hook_out[-1][0].float()
        idx = torch.linspace(0, hs.shape[0] - 1, steps=min(48, hs.shape[0])).long()
        hiddens.append(hs[idx].cpu())
h.remove()
H = torch.cat(hiddens, 0)
if H.shape[0] > 256:
    H = H[torch.linspace(0, H.shape[0] - 1, 256).long()]
N = H.shape[0]
Hd = H.to(DEV)

E0 = model.lm_head.weight.data
E0f = E0.float()
G = torch.zeros(d, d, dtype=torch.float32, device=DEV)
rowE = torch.empty(V, dtype=torch.float32, device=DEV)
bs = 4096
for i in range(0, V, bs):
    cf = E0f[i:i + bs]
    G += cf.T @ cf
    rowE[i:i + bs] = (cf * cf).sum(1)
evals, Vv = torch.linalg.eigh(G)
s2 = evals.flip(0).clamp_min(0)
Vv = Vv.flip(1)
del G, evals

Z = torch.empty(N, V, dtype=torch.float32, device=DEV)
for i in range(0, N, 32):
    Z[i:i + 32] = Hd[i:i + 32] @ E0f.T
m, amax = Z.max(1)

checks = {}
# V3 energy
checks["V3_energy_relerr"] = float(abs(s2.sum() - rowE.sum()) / rowE.sum())
# V4 orthonormality
Gt = Vv.T @ Vv
checks["V4_orth_max_err"] = float((Gt - torch.eye(d, device=DEV)).abs().max())
# V5 rotation exactness (full basis)
Cf = torch.empty(V, d, dtype=torch.float32, device=DEV)
for i in range(0, V, bs):
    Cf[i:i + bs] = E0f[i:i + bs] @ Vv
Zr = (Hd @ Vv) @ Cf.T
checks["V5_rotation_relerr"] = float((Zr - Z).abs().max() / Z.abs().max())
del Zr, Cf
torch.cuda.empty_cache()

# V1 + V2: bound validity and k=d limit
Ks = [64, 256, 768]
Vk = {k: Vv[:, :k].contiguous() for k in Ks + [d]}
C = {k: torch.empty(V, k, dtype=torch.float32, device=DEV) for k in Ks}
for k in Ks:
    for i in range(0, V, bs):
        C[k][i:i + bs] = E0f[i:i + bs] @ Vk[k]
cum = {k: torch.cumsum(C[k] * C[k], 1) for k in Ks}
T = {k: torch.sqrt((rowE - cum[k][:, k - 1]).clamp_min(0)) for k in Ks}
del cum
HH = {k: Hd @ Vk[k] for k in Ks}
hE = (Hd * Hd).sum(1)

v1_worst = -1e9
prune_full = None
for k in Ks:
    htail = torch.sqrt((hE - (HH[k] * HH[k]).sum(1)).clamp_min(0))
    for i in range(0, N, 64):
        Sl = HH[k][i:i + 64] @ C[k][:, :k].T
        ub = Sl + htail[i:i + 64, None] * T[k][None, :]
        v1_worst = max(v1_worst, float((Z[i:i + 64] - ub).max()))
        del Sl, ub
checks["V1_max_z_minus_ub"] = v1_worst   # must be <= fp32 slack (~1e-3)

# V2: k = d  =>  ub == z exactly, prune = frac(z < m)
Cd = torch.empty(V, d, dtype=torch.float32, device=DEV)
for i in range(0, V, bs):
    Cd[i:i + bs] = E0f[i:i + bs] @ Vv
Hd_full = Hd @ Vv
pr = []
for i in range(0, N, 64):
    ub = Hd_full[i:i + 64] @ Cd.T          # == Z chunk
    pr.append((ub < m[i:i + 64, None]).float().mean(1))
prune_full = float(torch.cat(pr).mean())
checks["V2_prune_at_k_eq_d"] = prune_full
checks["V2_expected"] = (V - 1) / V
del Cd, Hd_full
torch.cuda.empty_cache()
print("[checks]", json.dumps(checks, indent=1), flush=True)

# ---- E1: T5 near-tie sweep incl. FP16/BF16 regimes ----
Zsc = Z.scatter(1, amax[:, None], float("-inf"))
m2 = Zsc.max(1).values
gap2 = (m - m2).cpu().numpy()
h1 = Hd.abs().sum(1).cpu().numpy()
eabs = E0f.abs().mean().item()
near_tie = {}
for c in [0.0005, 0.001, 0.002, 0.005, 0.01, 0.02, 0.05, 0.1]:
    near_tie[f"c={c}"] = float((gap2 > 2 * c * eabs * h1).mean())
print("[e1] near_tie:", near_tie, flush=True)

# ---- E2: T2b Good-Turing on FULL wikitext-2 (train->test) ----
tr_text = " ".join(t for t in pq.read_table(os.path.join(WT_DIR, "train-00000-of-00001.parquet"))
                   .column("text").to_pylist() if t.strip())
te_text = " ".join(t for t in pq.read_table(os.path.join(WT_DIR, "test-00000-of-00001.parquet"))
                   .column("text").to_pylist() if t.strip())
tr_ids = tok(tr_text).input_ids
te_ids = tok(te_text).input_ids
from collections import Counter
ctr = Counter(tr_ids)
Ntok = len(tr_ids)
N1 = sum(1 for v in ctr.values() if v == 1)
N2 = sum(1 for v in ctr.values() if v == 2)
P0_gt = N1 / Ntok
top16k = set(w for w, _ in ctr.most_common(16000))
oov16k = sum(1 for t in te_ids if t not in top16k) / len(te_ids)
train_types = set(ctr.keys())
unseen = sum(1 for t in te_ids if t not in train_types) / len(te_ids)
# Good-Turing adjusted count for r=1: r* = (r+1) N_{r+1}/N_r
gt_r1 = 2 * N2 / N1 if N1 else None
t2b = {"N_train": Ntok, "N_test": len(te_ids), "n_types": len(ctr),
       "N1": N1, "N2": N2, "P0_good_turing": P0_gt,
       "actual_unseen_mass_test": unseen, "actual_oov_mass_top16k": oov16k,
       "good_turing_r1_adjusted": gt_r1}
print("[e2] t2b:", json.dumps(t2b, indent=1), flush=True)

# ---- E3: isotropic k-means cluster bound (repaired variant) ----
K = 1024
sub = E0f[torch.randperm(V, device=DEV)[:16384]]
# k-means++-ish init: random subset
cent = sub[torch.randperm(sub.shape[0], device=DEV)[:K]].clone()
for it in range(12):
    d2 = torch.cdist(sub, cent) ** 2          # [16384, K]
    assign = d2.argmin(1)
    for j in range(K):
        mask = assign == j
        if mask.any():
            cent[j] = sub[mask].mean(0)
    if it % 4 == 3:
        print(f"[e3] kmeans iter {it} t={time.time()-t0:.1f}s", flush=True)
# assign all rows, compute radii
R = torch.zeros(K, device=DEV)
cnt = torch.zeros(K, device=DEV)
row_assign = torch.empty(V, dtype=torch.long, device=DEV)
for i in range(0, V, bs):
    chunk = E0f[i:i + bs]
    d2 = torch.cdist(chunk, cent) ** 2
    a = d2.argmin(1)
    row_assign[i:i + bs] = a
    dmin = d2.gather(1, a[:, None]).squeeze(1).sqrt()
    for j in range(K):
        mm = a == j
        if mm.any():
            R[j] = torch.maximum(R[j], dmin[mm].max())
            cnt[j] += int(mm.sum())
mean_row_norm = rowE.sqrt().mean().item()
# bound per cluster for each h: ub_C = h.mu_C + ||h||*R_C
hN = Hd.norm(dim=1)                             # [N]
prune_cl = []
for i in range(0, N, 64):
    hc = Hd[i:i + 64] @ cent.T                  # [c, K]
    ub = hc + hN[i:i + 64, None] * R[None, :]
    keep = ub >= m[i:i + 64, None]              # clusters NOT pruned
    # prune ratio = fraction of rows in pruned clusters
    pruned_rows = (1 - keep.float()) @ cnt / V
    prune_cl.append(pruned_rows)
prune_cluster = float(torch.cat(prune_cl).mean())
e3 = {"K": K, "mean_radius": float(R.mean()), "mean_row_norm": mean_row_norm,
      "radius_over_rownorm": float(R.mean() / mean_row_norm),
      "min_cluster_size": int(cnt.min()), "max_cluster_size": int(cnt.max()),
      "prune_ratio_cluster_bound": prune_cluster,
      "hbm_speedup_model": float(d / (K * d / V + (1 - prune_cluster) * d))}
print("[e3]", json.dumps(e3, indent=1), flush=True)

results = {"checks": checks, "t5_near_tie_sweep": near_tie, "t2b_full": t2b,
           "e3_cluster_bound": e3, "wall_seconds": time.time() - t0}
out = os.path.join(os.path.dirname(os.path.abspath(__file__)), "t2a_verify_results.json")
with open(out, "w") as f:
    json.dump(results, f, indent=2)
sha = hashlib.sha256(open(out, "rb").read()).hexdigest()
self_sha = hashlib.sha256(open(os.path.abspath(__file__), "rb").read()).hexdigest()
print(f"[receipt] verify_results_sha256={sha}")
print(f"[receipt] verify_script_sha256={self_sha}")
print(f"[done] wall={time.time()-t0:.1f}s")
