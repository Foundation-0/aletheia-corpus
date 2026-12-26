#!/usr/bin/env python3
"""W18-HF-BLUEPRINT-V2 exact memory arithmetic (pure Fraction, no floats in results).

Every parameter count is the live HF safetensors total captured in this campaign
(w18_hf_v2_scout.json) or the W18-GAP1 census for Glimmer. Every attention geometry
is from the live config.json / params.json (w18_hf_v2_configs.json + params.json).

Conventions: 1 GiB = 2^30 B, 1 MiB = 2^20 B. KV bytes/token/layer = 2 * n_kv_heads *
head_dim * dtype_bytes (K and V). Sliding layers cap at min(ctx, window). Hybrid linear
layers hold a constant recurrent state instead of a growing KV.

Budget model (documented assumption, not a measurement):
  peak = weights + kv + runtime_reserve
  runtime_reserve covers CUDA/Metal context + compute buffers + allocator slack and is
  scaled with context: 0.35 GiB at 4K, 0.75 GiB at 32K (0.25 GiB context + 0.10 GiB per 4K
  of context, floor 0.35).
"""
from fractions import Fraction as F

GIB = 2 ** 30
MIB = 2 ** 20

# ---------------------------------------------------------------- models
# P = live safetensors total params. KV geometry from live config.
MODELS = {
    "gemma4_E2B_it": dict(P=5123178051, L=35, full=6, sliding=29, win=512, kvh=1, hd=256, kv_shared=20),
    "gemma4_E4B_it": dict(P=7996156490, L=42, full=7, sliding=35, win=512, kvh=2, hd=256, kv_shared=18),
    "gemma4_26B_A4B": dict(P=25805936206, L=30, full=6, sliding=24, win=1024, kvh=8, hd=256, kv_shared=0),
    "gemma4_31B": dict(P=31273088876, L=60, full=12, sliding=48, win=1024, kvh=16, hd=256, kv_shared=0),
    "glimmer_1p5_30B": dict(P=29776626688, L=None, kv_note="V1 roadmap measured: Q8 KV 0.29 GiB @32k"),
    "inkling2_mini": dict(P=26388646440, L=24, full=4, sliding=20, win=1024, kvh=8, hd=128),
    "mistral5nano_95B_A7B": dict(P=95200000000, L=72, kvh=1, hd=256, kv_dtype=1, dsa_indexer=4 * 128),
    "qwen4_35B_A3B": dict(P=56823261843, L=40, full=10, sliding=0, win=0, kvh=2, hd=256),
    "devstral_small2_24B": dict(P=24011361280, L=40, full=40, sliding=0, win=0, kvh=8, hd=128),
}

# Mistral 5 Nano hybrid pattern letters from params.json
M5N_PATTERN = "M-M-M*EMEMEM*EMEMEMEM*EMEMEMEM*EMEMEMEM*EMEMEMEM*EMEMEMEM*EMEMEM*EMEM-M-"
M5N_E = M5N_PATTERN.count("E")          # literal pattern reading
M5N_M = M5N_PATTERN.count("M")
M5N_E_UPPER = M5N_E + 12                # 60 pattern letters vs n_layers=72: unassigned worst case
M5N_PATTERN_TOTAL = M5N_M + M5N_E

# Qwen4: 30 linear-attention layers, GDN-style recurrent state (fp32 upper bound)
QWEN4_LINEAR_LAYERS = 30
QWEN4_STATE_PER_LAYER = 32 * 128 * 128 * 4  # v_heads * v_dim * k_dim * fp32


def kib(n):
    return F(n, 1024)


def kv_bytes_per_token(m, dtype_bytes=2):
    """Full KV bytes/token across all KV-holding layers (sliding capped separately)."""
    if "kvh" not in m:
        return None
    return 2 * m["kvh"] * m["hd"] * dtype_bytes


def kv_at(m, ctx, dtype_bytes=2, e_layers=None):
    if m.get("name") == "mistral5nano":
        e = e_layers or M5N_E
        per = 2 * m["kvh"] * m["hd"] * dtype_bytes * e
        idx = m["dsa_indexer"] * dtype_bytes * e
        return F(per) * ctx, F(idx) * ctx
    if "kvh" not in m:
        return None
    per_layer = 2 * m["kvh"] * m["hd"] * dtype_bytes
    slide = min(ctx, m["win"]) if m["sliding"] else ctx
    return F(m["full"] * ctx + m["sliding"] * slide) * per_layer


def weights(m, bpw):
    return F(m["P"]) * F(bpw) / 8


def runtime_reserve(ctx):
    return (F(35, 100) + F(10, 100) * F(max(0, ctx - 4096), 4096)) * GIB


def peak(m, bpw, ctx, dtype_bytes=2, extra=F(0)):
    w = weights(m, bpw)
    kv = kv_at(m, ctx, dtype_bytes)
    if isinstance(kv, tuple):
        kv = kv[0] + kv[1]
    kv = kv or F(0)
    extra_const = F(0)
    if m is MODELS["qwen4_35B_A3B"]:
        extra_const = F(QWEN4_LINEAR_LAYERS * QWEN4_STATE_PER_LAYER)
    return w + kv + runtime_reserve(ctx) + extra_const + extra


def max_bpw(m, budget_gib, ctx, dtype_bytes=2, extra=F(0)):
    """Largest weight bpw whose peak fits the budget (exact, 0.01 resolution)."""
    budget = F(budget_gib) * GIB
    kv = kv_at(m, ctx, dtype_bytes)
    if isinstance(kv, tuple):
        kv = kv[0] + kv[1]
    kv = kv or F(0)
    extra_const = F(QWEN4_LINEAR_LAYERS * QWEN4_STATE_PER_LAYER) if m is MODELS["qwen4_35B_A3B"] else F(0)
    room = budget - kv - runtime_reserve(ctx) - extra_const - extra
    if room <= 0:
        return None
    bpw = room * 8 / F(m["P"])
    return F(int(bpw * 100), 100)


BUDGETS = {
    "3080_8GB(7.2GiB target)": F(72, 10),
    "3080_10GB(90%)": F(9),
    "3080_12GB(90%)": F(108, 10),
    "M1Max_32GB(24GiB safe)": F(24),
    "M1Max_64GB(48GiB safe)": F(48),
}

MODELS["mistral5nano_95B_A7B"]["name"] = "mistral5nano"

print("# W18-HF-BLUEPRINT-V2 exact arithmetic (Fraction, no floats)\n")
print(f"Mistral-5-Nano hybrid pattern: {M5N_M} M-layers + {M5N_E} E-layers = {M5N_M + M5N_E} (config has 72)\n")

print("## 1. KV cache at 4K / 32K (F16 KV unless noted)\n")
print("| model | KV B/token/layer | KV @4K | KV @32K | KV @32K Q8_0 | KV @32K Q4_0 |")
print("|---|---:|---:|---:|---:|---:|")
for name, m in MODELS.items():
    if "kvh" not in m:
        print(f"| {name} | n/a | n/a | n/a | n/a | n/a |")
        continue
    if name.startswith("mistral5nano"):
        k16_4 = kv_at(m, 4096, 2); k16_32 = kv_at(m, 32768, 2)
        k8_32 = kv_at(m, 32768, 1)
        k4_32 = tuple(t // 2 for t in k8_32)
        fmt = lambda t: f"{float(t[0]) / MIB:.1f} + {float(t[1]) / MIB:.1f} idx MiB"
        print(f"| {name} | {2 * m['kvh'] * m['hd']} (+idx {m['dsa_indexer']}) | {fmt(k16_4)} | {fmt(k16_32)} | {fmt(k8_32)} | {fmt(k4_32)} |")
        up = kv_at(m, 32768, 1, e_layers=M5N_E_UPPER)
        print(f"| {name} (upper: {M5N_E_UPPER} E) | {2 * m['kvh'] * m['hd']} (+idx) | - | - | {float(up[0]) / MIB:.1f} + {float(up[1]) / MIB:.1f} idx MiB | - |")
    else:
        b = kv_bytes_per_token(m, 2)
        k4 = kv_at(m, 4096); k32 = kv_at(m, 32768)
        k32q8 = kv_at(m, 32768, 1); k32q4 = kv_at(m, 32768, 1) // 2
        print(f"| {name} | {b} | {float(k4)/MIB:.1f} MiB | {float(k32)/MIB:.1f} MiB | {float(k32q8)/MIB:.1f} MiB | {float(k32q4)/MIB:.1f} MiB |")

print("\n## 2. Max uniform weight bpw that fits each budget (exact)\n")
print("| model | buget | 4K ctx | 32K ctx |")
print("|---|---|---:|---:|")
for name, m in MODELS.items():
    for bname, budget in BUDGETS.items():
        r4 = max_bpw(m, budget, 4096)
        r32 = max_bpw(m, budget, 32768)
        f = lambda v: "n/a" if v is None else f"{float(v):.2f}"
        print(f"| {name} | {bname} | {f(r4)} | {f(r32)} |")

print("\n## 3. Candidate build weight sizes (exact GiB)\n")
BUILDS = [
    ("gemma4_E2B_it", 6.5), ("gemma4_E2B_it", 8.0),
    ("gemma4_E4B_it", 4.5), ("gemma4_E4B_it", 5.0), ("gemma4_E4B_it", 6.0),
    ("gemma4_26B_A4B", 2.0), ("gemma4_26B_A4B", 4.0), ("gemma4_26B_A4B", 6.0),
    ("gemma4_31B", 2.0), ("gemma4_31B", 4.0), ("gemma4_31B", 6.0), ("gemma4_31B", 8.0),
    ("glimmer_1p5_30B", 2.0), ("glimmer_1p5_30B", 4.0), ("glimmer_1p5_30B", 6.0), ("glimmer_1p5_30B", 8.0),
    ("inkling2_mini", 2.0), ("inkling2_mini", 3.0), ("inkling2_mini", 4.0), ("inkling2_mini", 6.0), ("inkling2_mini", 8.0),
    ("mistral5nano_95B_A7B", 2.0), ("mistral5nano_95B_A7B", 3.0), ("mistral5nano_95B_A7B", 4.0),
    ("mistral5nano_95B_A7B", 4.25), ("mistral5nano_95B_A7B", 4.5),
    ("qwen4_35B_A3B", 2.0), ("qwen4_35B_A3B", 3.0), ("qwen4_35B_A3B", 4.0), ("qwen4_35B_A3B", 6.0),
    ("devstral_small2_24B", 4.0), ("devstral_small2_24B", 4.5), ("devstral_small2_24B", 6.0), ("devstral_small2_24B", 8.0),
]
for name, bpw in BUILDS:
    m = MODELS[name]
    w = weights(m, bpw)
    print(f"| {name} @ {bpw} bpw | {float(w)/GIB:.2f} GiB |")

print("\n## 4. Effective bpw of live existing GGUF baselines (measured bytes / live params)\n")
BASELINES = [
    ("Inkling-2-Mini UD-IQ1_S", 7.23, "inkling2_mini"),
    ("Inkling-2-Mini UD-IQ2_XXS", 7.90, "inkling2_mini"),
    ("Inkling-2-Mini UD-Q2_K_XL", 8.51, "inkling2_mini"),
    ("Inkling-2-Mini UD-Q4_K_M", 15.47, "inkling2_mini"),
    ("Inkling-2-Mini Q8_0 (ggml)", 25.91, "inkling2_mini"),
    ("Qwen4 UD-IQ1_S", 19.81, "qwen4_35B_A3B"),
    ("Qwen4 UD-Q2_K_XL", 25.78, "qwen4_35B_A3B"),
    ("Qwen4 UD-Q4_K_M", 32.77, "qwen4_35B_A3B"),
    ("Qwen4 Q2_K (ggml)", 25.94, "qwen4_35B_A3B"),
    ("Qwen4 Q4_K_M (ggml)", 30.63, "qwen4_35B_A3B"),
    ("Devstral Q3_K_L", 11.55, "devstral_small2_24B"),
    ("Devstral Q4_K_M", 13.35, "devstral_small2_24B"),
    ("Mistral5Nano ggml-org Q2_K", 41.19, "mistral5nano_95B_A7B"),
    ("Mistral5Nano ggml-org MXFP4", 49.72, "mistral5nano_95B_A7B"),
    ("Mistral5Nano botdevhq MLX-64GB", 41.50, "mistral5nano_95B_A7B"),
    ("Mistral5Nano botdevhq MLX-48GB", 32.78, "mistral5nano_95B_A7B"),
    ("Mistral5Nano LookAtMyQuant-24GB", 23.91, "mistral5nano_95B_A7B"),
]
for label, gib, name in BASELINES:
    P = MODELS[name]["P"]
    bpw = F(gib) * GIB * 8 / F(P)
    print(f"| {label} | {gib:.2f} GiB | {float(bpw):.2f} bpw |")

print("\n## 5. Mistral 5 Nano: fits on M1 Max (exact peak at 32K ctx, fp8 KV)")
m = MODELS["mistral5nano_95B_A7B"]
for bname in ("M1Max_32GB(24GiB safe)", "M1Max_64GB(48GiB safe)"):
    b = BUDGETS[bname]
    for bpw in (2.0, 3.0, 4.0, 4.25, 4.5):
        p = peak(m, bpw, 32768, dtype_bytes=1)
        print(f"| {bpw:.2f} bpw | {float(weights(m, bpw))/GIB:.2f} GiB w | peak {float(p)/GIB:.2f} GiB | budget {float(b):.0f} GiB | {'FIT' if p <= b * GIB else 'NO'} |")

print("\n## 6. RTX 3080 8 GB: pure-GPU verdicts at 4K (exact peak)")
for name, bpw in (("gemma4_E2B_it", 6.5), ("gemma4_E2B_it", 8.0), ("gemma4_E4B_it", 5.0), ("gemma4_E4B_it", 6.0),
                  ("gemma4_26B_A4B", 2.0), ("gemma4_31B", 2.0), ("glimmer_1p5_30B", 2.0), ("inkling2_mini", 2.0),
                  ("qwen4_35B_A3B", 2.0), ("devstral_small2_24B", 2.0)):
    mm = MODELS[name]
    p = peak(mm, bpw, 4096)
    print(f"| {name} @ {bpw} bpw | peak {float(p)/GIB:.2f} GiB | {'FIT <=7.2' if p <= F(72, 10) * GIB else 'NO'} |")

print("\n## 7. Qwen4 MoE hybrid -ot: expert share of the 56.82B checkpoint (config arithmetic)")
# per-expert params per layer = 3 matrices * hidden * moe_inter
exp_per_layer = 3 * 2048 * 512
expert_total = exp_per_layer * 256 * 40
print(f"| routed expert params | {expert_total} ({float(F(expert_total, 56823261843)) * 100:.1f}% of live 56.82B) |")
print(f"| active experts/token 8/256 | {float(F(8, 256)) * 100:.2f}% of routed bytes read/token |")
for bpw in (3.0, 4.0):
    eb = F(expert_total) * F(bpw) / 8
    active = eb * F(8, 256)
    print(f"| experts @ {bpw} bpw | {float(eb)/GIB:.2f} GiB CPU | active/token {float(active)/2**20:.0f} MiB |")
print("\n## 8. Mistral 5 Nano base facts")
print("| base id | mistralai/NemoChonk-Nano-95B-A7B-Preview (mistralai/Mistral-5-Nano-95B-A7B redirects here) |")
print("| total params (README) | 95.2B | active | 6.7B |")
print("| stored precision | MXFP4 experts, 58.98 GiB repo bytes |")
print("| experts | 512, top-10 + 1 shared, expert_hidden 4096, latent 768 |")
print("| attention | 72 layers, 16 q heads / 1 kv head, hd 256, DSA topk 2048, fp8 KV |")
