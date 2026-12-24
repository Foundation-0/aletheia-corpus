#!/usr/bin/env python3
"""LPI-332 T2a/T5/T2b $0 probe on real Qwen2.5-1.5B weights (RTX 3080, offline).

T2a: SVD-ordered partial-dimension exact Cauchy-Schwarz lm_head pruning.
     Rotate E_0 (V x d) and hidden states h into the right-singular basis of
     E_0 (exact Gram G = E_0^T E_0). For each k, stream only the first k
     rotated dims; ub_v = h_head.e_v,head + ||h_tail||*||e_v,tail||;
     oracle prune ratio = frac_v(ub_v < max_z) (KL = 0 by construction:
     pruned rows provably cannot beat the true top-1).
T5 : near-tie mass: frac of h where argmax not certifiable under entrywise
     |dE| <= delta: top2_gap <= 2*delta*||h||_1.
T2b: Good-Turing P_0 = N_1/N vs actual held-out OOV mass (16K draft vocab).

FP32, TF32 off, seed 332. Memory-tight ordering for 8 GiB card.
"""
import os, json, hashlib, time
os.environ["HF_HUB_OFFLINE"] = "1"
os.environ["TOKENIZERS_PARALLELISM"] = "false"
os.environ["PYTORCH_CUDA_ALLOC_CONF"] = "expandable_segments:True"
import torch
import numpy as np
import pyarrow.parquet as pq

t0 = time.time()
torch.manual_seed(332)
np.random.seed(332)
DEV = "cuda"
torch.backends.cuda.matmul.allow_tf32 = False
torch.backends.cudnn.allow_tf32 = False

SNAP = os.path.expanduser(
    "~/.cache/huggingface/hub/models--Qwen--Qwen2.5-1.5B/snapshots/8faed761d45a263340a0528343f099c05c9a4323")
WT = os.path.expanduser(
    "~/.cache/huggingface/hub/datasets--Salesforce--wikitext/snapshots/"
    "b08601e04326c79dfdd32d625aee71d232d685c3/wikitext-2-raw-v1/test-00000-of-00001.parquet")

from transformers import AutoModelForCausalLM, AutoTokenizer

tok = AutoTokenizer.from_pretrained(SNAP, local_files_only=True)
model = AutoModelForCausalLM.from_pretrained(
    SNAP, local_files_only=True, torch_dtype=torch.bfloat16)
model = model.to(DEV).eval()

V, d = model.lm_head.weight.shape
print(f"[setup] V={V} d={d} layers={len(model.model.layers)} t={time.time()-t0:.1f}s", flush=True)

# ---------------- 1. real hidden states (post final RMSNorm) -------------------
texts = [t for t in pq.read_table(WT).column("text").to_pylist() if len(t) > 200][:24]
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
print(f"[hidden] N={N} t={time.time()-t0:.1f}s", flush=True)

# ---------------- 2. E_0 fp32, exact Gram, singular basis -----------------------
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
tot = s2.sum().item()
Ks = [64, 128, 256, 384, 512, 768]
kmax = max(Ks)
f_k = {k: float(s2[:k].sum().item() / tot) for k in Ks}
s_top = float(s2[0].sqrt().item())
del G, evals
print(f"[svd] f_k={ {k: round(v,4) for k,v in f_k.items()} } t={time.time()-t0:.1f}s", flush=True)

# ---------------- 3. exact logits Z (before allocating C) ----------------------
Z = torch.empty(N, V, dtype=torch.float32, device=DEV)
for i in range(0, N, 32):
    Z[i:i + 32] = Hd[i:i + 32] @ E0f.T
m, amax = Z.max(1)
Zsc = Z.scatter(1, amax[:, None], float("-inf"))
m2 = Zsc.max(1).values
gap2 = (m - m2).cpu().numpy()
sigma_z = Z.std(1).cpu().numpy()
med_z = Z.median(1).values.cpu().numpy()
h1 = Hd.abs().sum(1).cpu().numpy()
eabs = E0f.abs().mean().item()
del Zsc

# ---------------- 4. rotated rows C = E_0 V_k, then free E0f -------------------
Vk = Vv[:, :kmax].contiguous()
C = torch.empty(V, kmax, dtype=torch.float32, device=DEV)
for i in range(0, V, bs):
    C[i:i + bs] = E0f[i:i + bs] @ Vk
del E0f
torch.cuda.empty_cache()

cum = torch.cumsum(C * C, 1)
T = {k: torch.sqrt((rowE - cum[:, k - 1]).clamp_min(0)) for k in Ks}
del cum
torch.cuda.empty_cache()
print(f"[rot] C,T done t={time.time()-t0:.1f}s", flush=True)

# ---------------- 5. T5 near-tie -------------------------------------------------
near_tie = {}
for c in [0.01, 0.02, 0.05, 0.1, 0.2]:
    delta = c * eabs
    near_tie[f"c={c}"] = float((gap2 > 2 * delta * h1).mean())
nt_ratio = gap2 / (h1 * eabs)
nt_pct = {str(p): float(np.percentile(nt_ratio, p)) for p in [1, 5, 25, 50, 75, 95]}

# ---------------- 6. T2a bound pruning per k (chunked over h) -------------------
HH = Hd @ Vk
hE = (Hd * Hd).sum(1)
hcum = torch.cumsum(HH * HH, 1)

prune, loose, g_k, frac75 = {}, {}, {}, {}
CH = 64
for k in Ks:
    htail = torch.sqrt((hE - hcum[:, k - 1]).clamp_min(0))
    pr_sum, lo_sum, ge75 = 0.0, 0.0, 0
    for i in range(0, N, CH):
        Sl = HH[i:i + CH, :k] @ C[:, :k].T                    # [c, V]
        ub = Sl + htail[i:i + CH, None] * T[k][None, :]
        pr = (ub < m[i:i + CH, None]).float().mean(1)
        pr_sum += float(pr.sum())
        ge75 += int((pr >= 0.75).sum())
        lo_sum += float((ub - Z[i:i + CH]).mean() * (ub.shape[0]))
        del Sl, ub
    prune[k] = pr_sum / N
    loose[k] = lo_sum / N
    g_k[k] = float((hcum[:, k - 1] / hE).mean())
    frac75[k] = ge75 / N
    print(f"[t2a] k={k} prune={prune[k]:.4f} g_k={g_k[k]:.4f} "
          f"frac_h_ge75={frac75[k]:.4f} loose={loose[k]:.4f} t={time.time()-t0:.1f}s",
          flush=True)

surv = [k for k in Ks if prune[k] >= 0.75]
min_k_75 = min(surv) if surv else None
hbm = {k: float(d / (k + (1 - prune[k]) * (d - k))) for k in Ks}

# ---------------- 7. T2b Good-Turing OOV (split-half) ---------------------------
all_text = " ".join(texts)
ids_all = tok(all_text).input_ids
half = len(ids_all) // 2
tr, te = ids_all[:half], ids_all[half:]
from collections import Counter
ctr = Counter(tr)
Ntok = len(tr)
N1 = sum(1 for v in ctr.values() if v == 1)
P0_gt = N1 / Ntok
top16k = set(w for w, _ in ctr.most_common(16000))
oov_actual = sum(1 for t in te if t not in top16k) / len(te)
train_types = set(ctr.keys())
unseen_mass = sum(1 for t in te if t not in train_types) / len(te)

results = {
    "model": "Qwen/Qwen2.5-1.5B", "V": V, "d": d, "N_hidden": N,
    "seed": 332, "tf32": False, "dtype_compute": "fp32",
    "f_k_energy": f_k, "s_top": s_top,
    "g_k_h_concentration": g_k,
    "prune_oracle": prune, "frac_h_prune_ge_0.75": frac75,
    "min_k_for_75pct": min_k_75,
    "bound_looseness_mean_ub_minus_z": loose,
    "hbm_read_speedup_model": hbm,
    "logit_stats": {
        "sigma_z_mean": float(sigma_z.mean()),
        "m_minus_median_mean": float((m.cpu().numpy() - med_z).mean()),
        "gap2_mean": float(gap2.mean()),
        "gap2_over_h1_eabs_pct": nt_pct,
    },
    "t5_near_tie_certifiable_frac": near_tie,
    "t2b_good_turing": {
        "N_train_tokens": Ntok, "N1_singletons": N1, "P0_good_turing": P0_gt,
        "actual_oov_mass_top16k": oov_actual,
        "actual_unseen_type_mass": unseen_mass,
        "n_types_train": len(ctr),
    },
    "wall_seconds": time.time() - t0,
}
out = os.path.join(os.path.dirname(os.path.abspath(__file__)), "t2a_probe_results.json")
with open(out, "w") as f:
    json.dump(results, f, indent=2)
sha = hashlib.sha256(open(out, "rb").read()).hexdigest()
sha_self = hashlib.sha256(open(os.path.abspath(__file__), "rb").read()).hexdigest()
print(json.dumps(results, indent=2), flush=True)
print(f"[receipt] results_sha256={sha}", flush=True)
print(f"[receipt] script_sha256={sha_self}", flush=True)
print(f"[done] wall={time.time()-t0:.1f}s", flush=True)
