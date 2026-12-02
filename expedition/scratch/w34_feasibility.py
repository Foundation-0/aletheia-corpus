#!/usr/bin/env python3
"""Wave-34 Track A: exact byte-level feasibility matrix for RTX 3080 Laptop (8 GiB) + 31 GiB host.

Pure stdlib, pure integer/Fraction arithmetic (zero IEEE-754 in the math path;
floats only at final display). Zero model weights downloaded or loaded.
All parameter totals verified live against HF API safetensors metadata on 2026-12-01.
Deterministic under python3 -I -B / -I -O -B / -I -B -W error.
"""
from __future__ import annotations

import json
from fractions import Fraction as F

MiB = 1 << 20
GiB = 1 << 30

# --- exact machine constants (task spec + S183 measured host) ---
VRAM_TOTAL = 8192 * MiB                      # 8,589,934,592 B (nvidia-smi verified)
VRAM_USABLE = F(36, 5) * GiB                 # 7.2 GiB after CUDA context (task budget)
HOST_RAM = 31 * GiB                          # 33,285,996,544 B (task spec)
MEMAVAIL_GUARD = 12 * GiB                    # keep MemAvailable >= 12 GiB
HOST_MODEL_BUDGET = HOST_RAM - MEMAVAIL_GUARD  # 19 GiB max for weights+workspace
WORKSPACE = 256 * MiB                        # activation/scratch reserve
STREAM_BW = 356_680_000_000                  # B/s, S183 measured STREAM Triad on this host
PCIE_BW = 16_000_000_000                     # B/s, Gen4 x16 effective (S183)
NVME_BW = 3_000_000_000                      # B/s, LAMQ-measured F_NOCACHE class floor
DISK_FREE = 699 * GiB                        # df verified 2026-12-01

BPWS = [F(3, 2), F(2), F(5, 2), F(3), F(7, 2), F(4)]
KV_BPWS = {"bf16": F(16), "siliq_3b": F(49, 16)}  # 3.0625 bpw = 49/16 (SiliQwen-3.0 verified)


def scale_overhead(params: int) -> F:
    """fp16 scale per group of 128 weights = 16 bits / 128 w = 1/8 bpw."""
    return F(params, 128) * 2


def weight_bytes(params: int, bpw: F) -> F:
    return F(params) * bpw / 8


# --- KV geometry: exact elements per token (full-attn) + fixed sliding/linear state ---
# Each entry: (full_layers, kv_tensors_per_layer, kv_heads, head_dim, fixed_state_elems, note)
# kv_tensors=1 when attention_k_eq_v (Gemma-4 31B/12B/26B share K=V), else 2.
KV = {
    "Qwen3.5-4B":        (8, 2, 4, 256, 24 * 32 * 128 * 128, "24 linear-attn layers, state 32x128x128/layer"),
    "Qwen3.5-9B":        (8, 2, 4, 256, 24 * 32 * 128 * 128, "24 linear-attn layers"),
    "Qwen3.5-27B":       (16, 2, 4, 256, 48 * 48 * 128 * 128, "48 linear-attn layers, state 48x128x128/layer"),
    "Qwen3.8-27B":       (16, 2, 4, 256, 48 * 48 * 128 * 128, "same geometry as Qwen3.5-27B"),
    "Qwen3-14B":         (40, 2, 8, 128, 0, "all full attention"),
    "Qwen3-30B-A3B":     (48, 2, 4, 128, 0, "all full attention"),
    "Qwen3.5-35B-A3B":   (10, 2, 2, 256, 30 * 32 * 128 * 128, "30 linear-attn layers (3:1), 10 full"),
    "gemma-4-E4B-it":    (7, 2, 2, 256, 17 * 2 * 2 * 256 * 512, "24 KV-producing layers (18 shared); 17 sliding producers @win512 (approx)"),
    "gemma-4-12B-it":    (8, 1, 1, 512, 40 * 8 * 256 * 1024, "K=V shared; global 1 head x512; 40 sliding @win1024"),
    "gemma-4-26B-A4B-it": (5, 1, 2, 512, 25 * 8 * 256 * 1024, "K=V shared; global 2 heads x512; 25 sliding @win1024"),
    "gemma-4-31B-it":    (10, 1, 4, 512, 50 * 16 * 256 * 1024, "K=V shared; global 4 heads x512; 50 sliding @win1024"),
    "Inkling-2-Mini":    (8, 2, 8, 128, 40 * 2 * 8 * 128 * 1024, "48 logical layers (3-pass loop): 8 full + 40 SWA@1024; conv states ~3.7 MiB extra (S183)"),
}


def kv_bytes(name: str, T: int, kv_bpw: F) -> F:
    full, tensors, heads, hd, fixed, _ = KV[name]
    per_tok = full * tensors * heads * hd
    elems = per_tok * T + fixed
    return F(elems) * kv_bpw / 8


# --- verified parameter totals (HF API safetensors, 2026-12-01) ---
MODELS = {
    "Qwen3.5-4B":        {"repo": "Qwen/Qwen3.5-4B", "params": 4_659_865_088, "kind": "dense-hybrid-linear", "largest_tensor_bf16": 248320 * 2560 * 2},
    "Qwen3.5-9B":        {"repo": "Qwen/Qwen3.5-9B", "params": 9_653_104_368, "kind": "dense-hybrid-linear", "largest_tensor_bf16": 248320 * 4096 * 2},
    "Qwen3.5-27B":       {"repo": "Qwen/Qwen3.5-27B", "params": 27_781_427_952, "kind": "dense-hybrid-linear", "largest_tensor_bf16": 248320 * 5120 * 2},
    "Qwen3.8-27B":       {"repo": "Qwen/Qwen3.8-27B", "params": 27_781_427_952, "kind": "dense-hybrid-linear", "largest_tensor_bf16": 248320 * 5120 * 2},
    "Qwen3-14B":         {"repo": "Qwen/Qwen3-14B", "params": 14_768_307_200, "kind": "dense", "largest_tensor_bf16": 151936 * 5120 * 2},
    "Qwen3-30B-A3B":     {"repo": "Qwen/Qwen3-30B-A3B", "params": 30_532_122_624, "kind": "moe", "largest_tensor_bf16": 151936 * 2048 * 2,
                          "expert_params": 48 * 128 * 3 * 2048 * 768, "active_expert_params": 48 * 8 * 3 * 2048 * 768},
    "Qwen3.5-35B-A3B":   {"repo": "Qwen/Qwen3.5-35B-A3B", "params": 35_951_822_704, "kind": "moe-hybrid-linear", "largest_tensor_bf16": 248320 * 2048 * 2,
                          "expert_params": 40 * 256 * 3 * 2048 * 512, "active_expert_params": 40 * 8 * 3 * 2048 * 512},
    "gemma-4-E4B-it":    {"repo": "google/gemma-4-E4B-it", "params": 7_996_156_490, "kind": "dense-matformer", "largest_tensor_bf16": 262144 * 2560 * 2},
    "gemma-4-12B-it":    {"repo": "google/gemma-4-12B-it", "params": 11_959_730_224, "kind": "dense", "largest_tensor_bf16": 262144 * 3840 * 2},
    "gemma-4-26B-A4B-it": {"repo": "google/gemma-4-26B-A4B-it", "params": 25_805_936_206, "kind": "moe", "largest_tensor_bf16": 262144 * 2816 * 2,
                          "expert_params": 30 * 128 * 3 * 2816 * 704, "active_expert_params": 30 * 8 * 3 * 2816 * 704},
    "gemma-4-31B-it":    {"repo": "google/gemma-4-31B-it", "params": 31_273_088_876, "kind": "dense", "largest_tensor_bf16": 262144 * 5376 * 2},
    "Inkling-2-Mini":    {"repo": "thinkingmachines/Inkling-2-Mini", "params": 26_386_412_544, "kind": "moe-looped", "largest_tensor_bf16": 201024 * 2304 * 2,
                          "expert_params": 24 * 128 * 3 * 2304 * 1152, "active_expert_params": 24 * 8 * 3 * 2304 * 1152},
}


def gib(x: F) -> str:
    return f"{float(x / GiB):.3f}"


def mib(x: F) -> str:
    return f"{float(x / MiB):.1f}"


def main() -> int:
    out = {"machine": {"vram_total_B": VRAM_TOTAL, "vram_usable_B": str(VRAM_USABLE),
                       "host_ram_B": HOST_RAM, "host_model_budget_B": HOST_MODEL_BUDGET,
                       "memavail_guard_B": MEMAVAIL_GUARD, "workspace_B": WORKSPACE,
                       "stream_bw_Bps": STREAM_BW, "disk_free_B": DISK_FREE},
             "pure_vram": [], "hybrid_moe": [], "quant_pass": [], "lora_qat": [], "roofline": []}

    for name, m in MODELS.items():
        p = m["params"]
        for bpw in BPWS:
            w = weight_bytes(p, bpw)
            ov = scale_overhead(p)
            for T in (4096, 8192):
                kv_b = kv_bytes(name, T, KV_BPWS["bf16"])
                kv_q = kv_bytes(name, T, KV_BPWS["siliq_3b"])
                tot_b = w + ov + kv_b + WORKSPACE
                tot_q = w + ov + kv_q + WORKSPACE
                out["pure_vram"].append({
                    "model": name, "bpw": str(bpw), "ctx": T,
                    "weights_B": str(w), "scale_overhead_B": str(ov),
                    "kv_bf16_B": str(kv_b), "kv_siliq3b_B": str(kv_q),
                    "total_bf16kv_B": str(tot_b), "total_siliqkv_B": str(tot_q),
                    "fits_bf16kv": tot_b <= VRAM_USABLE, "fits_siliqkv": tot_q <= VRAM_USABLE,
                    "total_bf16kv_GiB": gib(tot_b), "total_siliqkv_GiB": gib(tot_q),
                })
        # decode roofline upper bound (weights fully VRAM-resident, bandwidth-bound)
        for bpw in (F(2), F(3), F(4)):
            bpt = weight_bytes(p, bpw) + scale_overhead(p)
            out["roofline"].append({"model": name, "bpw": str(bpw),
                                    "bytes_per_token_B": str(bpt),
                                    "roofline_tok_s_upper": str(F(STREAM_BW) / bpt),
                                    "roofline_tok_s_display": f"{float(F(STREAM_BW) / bpt):.1f}"})

    # hybrid MoE: attention+embed+router pinned VRAM, hot experts VRAM, cold experts host RAM
    for name, m in MODELS.items():
        if "expert_params" not in m:
            continue
        ep = m["expert_params"]
        nep = m["params"] - ep
        for bpw in BPWS:
            we = weight_bytes(ep, bpw)
            wne = weight_bytes(nep, F(9, 2)) + scale_overhead(nep)  # 4.5 bpw backbone (S183 H1)
            kv = kv_bytes(name, 4096, KV_BPWS["siliq_3b"])
            # exact per-expert bytes from geometry
            geo = {"Qwen3-30B-A3B": (48, 128, 3 * 2048 * 768),
                   "Qwen3.5-35B-A3B": (40, 256, 3 * 2048 * 512),
                   "gemma-4-26B-A4B-it": (30, 128, 3 * 2816 * 704),
                   "Inkling-2-Mini": (24, 128, 3 * 2304 * 1152)}[name]
            L, E, per_e_params = geo
            per_e_b = weight_bytes(per_e_params, bpw) + F(per_e_params, 128) * 2
            vram_for_hot = VRAM_USABLE - wne - kv - WORKSPACE
            hot = int(vram_for_hot // per_e_b) if vram_for_hot > 0 else 0
            hot = min(hot, L * E)
            cold_b = we + scale_overhead(ep) - hot * per_e_b
            host_need = cold_b + 512 * MiB  # cold pool + staging
            out["hybrid_moe"].append({
                "model": name, "expert_bpw": str(bpw), "backbone_bpw": "9/2",
                "expert_params": ep, "nonexpert_params": nep,
                "backbone_VRAM_B": str(wne), "kv4k_siliq_B": str(kv),
                "per_expert_B": str(per_e_b), "hot_experts_fit": hot, "total_experts": L * E,
                "hot_fraction_pct": f"{float(F(hot, L * E)) * 100:.1f}",
                "cold_host_B": str(cold_b), "host_need_B": str(host_need),
                "fits_host_19GiB": host_need <= HOST_MODEL_BUDGET,
                "vram_used_B": str(wne + kv + WORKSPACE + hot * per_e_b),
                "vram_used_GiB": gib(wne + kv + WORKSPACE + hot * per_e_b),
                "cold_host_GiB": gib(cold_b),
            })

    # streaming quantization pass: peak host RAM = output so far + largest BF16 tensor + 512 MiB
    for name, m in MODELS.items():
        p = m["params"]
        src_bf16 = 2 * p
        for bpw in (F(2), F(3), F(4)):
            outb = weight_bytes(p, bpw) + scale_overhead(p)
            peak = outb + m["largest_tensor_bf16"] + 512 * MiB
            disk = src_bf16 + outb
            out["quant_pass"].append({
                "model": name, "target_bpw": str(bpw),
                "source_bf16_B": src_bf16, "output_B": str(outb),
                "peak_host_RAM_B": str(peak), "peak_host_RAM_GiB": gib(peak),
                "fits_host_budget": peak <= HOST_MODEL_BUDGET,
                "disk_needed_B": str(disk), "disk_needed_GiB": gib(disk),
                "fits_disk": disk <= DISK_FREE,
                "nvme_read_s_floor": str(F(src_bf16, NVME_BW)),
            })

    # LoRA-QAT (drost mechanics): attention-only r32 adapters, experts frozen.
    # trainable = r*(in+out) per target; GPU cost = adapter bf16 + grads bf16 + Adam fp32 (2 states)
    LORA_TARGETS = {
        "Qwen3.5-4B": (32, [(2560, 16 * 256), (2560, 4 * 256), (2560, 4 * 256), (16 * 256, 2560)], 8),
        "Qwen3.5-9B": (32, [(4096, 16 * 256), (4096, 4 * 256), (4096, 4 * 256), (16 * 256, 4096)], 8),
        "Qwen3.5-27B": (32, [(5120, 24 * 256), (5120, 4 * 256), (5120, 4 * 256), (24 * 256, 5120)], 16),
        "Qwen3.8-27B": (32, [(5120, 24 * 256), (5120, 4 * 256), (5120, 4 * 256), (24 * 256, 5120)], 16),
        "Qwen3-14B": (32, [(5120, 40 * 128), (5120, 8 * 128), (5120, 8 * 128), (40 * 128, 5120)], 40),
        "gemma-4-E4B-it": (32, [(2560, 8 * 256), (2560, 2 * 256), (2560, 2 * 256), (8 * 256, 2560)], 42),
        "gemma-4-12B-it": (32, [(3840, 16 * 256), (3840, 8 * 256), (3840, 8 * 256), (16 * 256, 3840)], 48),
        "gemma-4-31B-it": (32, [(5376, 32 * 256), (5376, 16 * 256), (5376, 16 * 256), (32 * 256, 5376)], 60),
        "gemma-4-26B-A4B-it": (32, [(2816, 16 * 256), (2816, 8 * 256), (2816, 8 * 256), (16 * 256, 2816)], 30),
        "Qwen3-30B-A3B": (32, [(2048, 32 * 128), (2048, 4 * 128), (2048, 4 * 128), (32 * 128, 2048)], 48),
        "Qwen3.5-35B-A3B": (32, [(2048, 16 * 256), (2048, 2 * 256), (2048, 2 * 256), (16 * 256, 2048)], 10),
        "Inkling-2-Mini": (32, [(2304, 24 * 128), (2304, 8 * 128), (2304, 8 * 128), (24 * 128, 2304), (2304, 24 * 128), (2304, 2304)], 24),
    }
    for name, (r, targets, n_layers) in LORA_TARGETS.items():
        trainable = r * sum(i + o for i, o in targets) * n_layers
        adapter_b = 2 * trainable
        train_state_b = 2 * trainable + 2 * trainable + 8 * trainable  # bf16 weights+grads + fp32 Adam m,v
        base3 = weight_bytes(MODELS[name]["params"], F(3)) + scale_overhead(MODELS[name]["params"])
        kv = kv_bytes(name, 4096, KV_BPWS["siliq_3b"])
        need = base3 + kv + train_state_b + 512 * MiB
        out["lora_qat"].append({
            "model": name, "lora_rank": r, "trainable_params": trainable,
            "adapter_bf16_B": adapter_b, "train_state_B": str(train_state_b),
            "base_3bpw_B": str(base3), "total_VRAM_need_B": str(need),
            "total_VRAM_need_GiB": gib(need), "fits_7p2GiB": need <= VRAM_USABLE,
        })

    with open("w34_feasibility_results.json", "w") as f:
        json.dump(out, f, indent=1, sort_keys=True)

    # --- console tables ---
    print("=== PURE-VRAM FIT (7.2 GiB usable; weights+scales+KV+256MiB workspace) ===")
    print(f"{'model':22s} {'bpw':>4s} {'ctx':>5s} {'totBF16KV GiB':>13s} {'fit':>4s} {'totSilqKV GiB':>13s} {'fit':>4s}")
    for r in out["pure_vram"]:
        if r["ctx"] == 4096:
            print(f"{r['model']:22s} {r['bpw']:>4s} {r['ctx']:>5d} {r['total_bf16kv_GiB']:>13s} {str(r['fits_bf16kv']):>4s} {r['total_siliqkv_GiB']:>13s} {str(r['fits_siliqkv']):>4s}")
    print("\n=== HYBRID MoE (4.5bpw backbone VRAM + 3.0625bpw KV@4K + hot experts VRAM, cold host) ===")
    for r in out["hybrid_moe"]:
        if r["expert_bpw"] in ("2", "3"):
            print(f"{r['model']:22s} exp@{r['expert_bpw']:>1s}bpw hot={r['hot_experts_fit']:>5d}/{r['total_experts']:<5d} ({r['hot_fraction_pct']:>5s}%) vram={r['vram_used_GiB']:>6s}GiB cold_host={r['cold_host_GiB']:>6s}GiB host_fit={r['fits_host_19GiB']}")
    print("\n=== STREAMING QUANT PASS (peak host RAM vs 19 GiB budget; disk vs 699 GiB) ===")
    for r in out["quant_pass"]:
        if r["target_bpw"] == "3":
            print(f"{r['model']:22s} ->3bpw peakRAM={r['peak_host_RAM_GiB']:>6s}GiB fit={str(r['fits_host_budget']):>5s} disk={r['disk_needed_GiB']:>6s}GiB fit={r['fits_disk']}")
    print("\n=== LoRA-QAT r32 attention-only (drost mechanics) GPU VRAM need ===")
    for r in out["lora_qat"]:
        print(f"{r['model']:22s} trainable={r['trainable_params']:>10,d} adapter={r['adapter_bf16_B']/1e6:7.1f}MB need={r['total_VRAM_need_GiB']:>6s}GiB fit={r['fits_7p2GiB']}")
    print("\n=== DECODE ROOFLINE UPPER BOUND (356.68 GB/s STREAM, weights VRAM-resident) ===")
    for r in out["roofline"]:
        if r["bpw"] == "3":
            print(f"{r['model']:22s} @3bpw {r['roofline_tok_s_display']:>7s} tok/s (bound, not measured)")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
