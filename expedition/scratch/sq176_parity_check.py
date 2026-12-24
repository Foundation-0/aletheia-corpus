#!/usr/bin/env python3
"""Exact numerical parity + Schmitt code parity + license check for SQ#176 + SiliGoedel-V3.1."""
import ast
import json
import math
from pathlib import Path

SNAP = Path.home() / ".cache" / "aletheia-snaps" / "sq176_audit"
STUDY = SNAP / "studies" / "siligoedel-v31-pcwsc-schmitt"
HF = SNAP / "hf_live"

s1 = json.loads((STUDY / "receipts" / "STAGE1_VERDICT.json").read_text())
a100 = json.loads((STUDY / "receipts" / "a100_head_to_head_telemetry.json").read_text())
lean = json.loads((STUDY / "receipts" / "lean_eval_80_report.json").read_text())
t2 = json.loads((STUDY / "receipts" / "track2_pcwsc_cloud_log_summary.json").read_text())
cb = json.loads((HF / "cloud_build_telemetry.json").read_text())
rtx = json.loads((HF / "rtx3080_8gb_3pass_nvml.json").read_text())
cfg = json.loads((HF / "config.json").read_text())

print("=== 1. lean_eval_80_report summary & gates ===")
print(json.dumps({
    "head_to_head_gates": lean["head_to_head_gates"],
    "summary_by_arm": lean["summary_by_arm"],
    "p6_leanchecker_fresh": lean["p6_leanchecker_fresh"],
    "unique_candidates_verified": lean["unique_candidates_verified"],
    "total_axiom_violations": lean["total_axiom_violations"],
}, indent=2))

print("\n=== 2. Check exact arithmetic derivations ===")
# Loop reduction
base_loops = 21
v31_loops = 15
red_pct = (base_loops - v31_loops) / base_loops * 100
print(f"Loop reduction: {base_loops} -> {v31_loops}, rel = -{red_pct:.6f}% (rounded 2dp: -{red_pct:.2f}%)")

# Tokens
tok_base = a100["arms"]["SiliGoedel_V3_Baseline"]["total_gen_tokens"]
tok_v31 = a100["arms"]["SiliGoedel_V3_1_Schmitt"]["total_gen_tokens"]
print(f"Tokens: {tok_base} -> {tok_v31}, delta = {tok_v31 - tok_base}, means = {tok_base/320:.4f} -> {tok_v31/320:.4f}")

# Wall & throughput
w_base = a100["arms"]["SiliGoedel_V3_Baseline"]["wall_seconds"]
w_v31 = a100["arms"]["SiliGoedel_V3_1_Schmitt"]["wall_seconds"]
print(f"Wall: {w_base} -> {w_v31}, delta = {w_v31 - w_base:.4f}; calc tok/s: {tok_base/w_base:.4f}, {tok_v31/w_v31:.4f}")

# NVML arithmetic
for arm_k in ("SiliGoedel_V3_Baseline", "SiliGoedel_V3_1_Schmitt"):
    nv = a100["arms"][arm_k]["nvml"]
    j_from_w_d = nv["nvml_avg_power_w"] * nv["duration_s"]
    j_per_tok = nv["energy_j_total"] / nv["tokens"]
    tok_per_j = nv["tokens"] / nv["energy_j_total"]
    wh = nv["energy_j_total"] / 3600.0
    print(f"NVML {arm_k}: avgW*dur={j_from_w_d:.2f} vs J_tot={nv['energy_j_total']:.4f}, J/tok={j_per_tok:.6f} (rec {nv['energy_j_per_tok']}), tok/J={tok_per_j:.6f} (rec {nv['energy_tok_per_j']}), Wh={wh:.6f} (rec {nv['energy_wh_run']})")

# Track 2 arithmetic
print("\n=== 3. Track 2 numbers & V3 teacher check ===")
print("cb bf16_teacher_eval:", cb.get("bf16_teacher_eval"))
print("cb zeroshot_quant_eval:", cb.get("zeroshot_quant_eval"))
print("cb final_quant_eval:", cb.get("final_quant_eval"))
print("s1 bf16_teacher_eval:", s1.get("bf16_teacher_eval"))
print("s1 zeroshot_quant_eval:", s1.get("zeroshot_quant_eval"))
print("s1 final_quant_eval:", s1.get("final_quant_eval"))
print("t2 comparison_vs_published_v3:", t2.get("comparison_vs_published_v3"))
print("t2 bf16_teacher_streamed:", t2.get("bf16_teacher_streamed"))
print("t2 zeroshot_pcwsc_drq:", t2.get("zeroshot_pcwsc_drq"))
print("t2 multicorpus_k1_lora:", t2.get("multicorpus_k1_lora"))
print("t2 archive_built_in_cloud:", t2.get("archive_built_in_cloud"))
v3_kld = t2["comparison_vs_published_v3"]["v3_zeroshot_numina_kld"]
t2_kld = t2["zeroshot_pcwsc_drq"]["numina_kld"]
print(f"Track 2 KLD ratio: {v3_kld} / {t2_kld} = {v3_kld/t2_kld:.6f}x")
print(f"exp(1.035945)={math.exp(1.035945):.4f}, exp(0.934498)={math.exp(0.934498):.4f}")

# Check config.json schmitt_loop_stabilizer
print("\n=== 4. HF config.json schmitt_loop_stabilizer & metadata ===")
print("config keys:", list(cfg.keys()))
print("schmitt_loop_stabilizer in config.json:", cfg.get("schmitt_loop_stabilizer"))
print("s1 schmitt config:", s1["schmitt_loop_stabilizer"]["config"])
print("config matches s1:", cfg.get("schmitt_loop_stabilizer") == s1["schmitt_loop_stabilizer"]["config"])

# Check Schmitt class parity between PR siligoedel_v31_core.py and HF verify_siligoedel_v3_1.py
print("\n=== 5. SchmittProofLoopStabilizer code comparison (PR vs HF) ===")
def extract_class(path: Path, name: str) -> str:
    src = path.read_text(encoding="utf-8")
    tree = ast.parse(src)
    lines = src.splitlines()
    for node in tree.body:
        if isinstance(node, ast.ClassDef) and node.name == name:
            return "\n".join(lines[node.lineno - 1 : node.end_lineno])
    return ""

for cls_name in ("SchmittConfig", "SchmittProofLoopStabilizer"):
    c_pr = extract_class(STUDY / "siligoedel_v31_core.py", cls_name)
    c_hf = extract_class(HF / "verify_siligoedel_v3_1.py", cls_name)
    print(f"  {cls_name}: PR={len(c_pr)} chars, HF={len(c_hf)} chars, exact_equal={c_pr == c_hf}")

# Check rtx3080 numbers mentioned in README
print("\n=== 6. RTX 3080 inherited numbers vs README ===")
print("rtx gates:", rtx.get("gates"))
for k in ("pass1_cold", "pass2_warm", "pass3_soaked"):
    blk = rtx.get(k, {})
    print(f"  {k}: load_s={blk.get('load_seconds')}, peak_vram_gib={blk.get('peak_allocated_gib') or blk.get('vram_peak_allocated_gib')}, peak_ram_gib={blk.get('peak_rss_gib') or blk.get('host_rss_peak_gib')}, tok_s={blk.get('tok_s') or blk.get('decode_tok_s')}, keys={list(blk.keys())}")

# Check per-trajectory Schmitt details in lean_eval_80_report or a100_head_to_head_telemetry
print("\n=== 7. Check Schmitt 8 latched / 7 genuine / 6 broken details ===")
for k, v in lean.items():
    if k not in ("oracle", "benchmark", "head_to_head_gates", "summary_by_arm", "p6_leanchecker_fresh", "receipt_sha256", "schema", "total_axiom_violations", "unique_candidates_verified"):
        print(f"  lean extra key {k}: {str(v)[:300]}")
for k, v in a100.items():
    if k not in ("ancestry", "arms", "energy_disclaimer", "eval_parity", "hardware", "receipt_sha256", "schema"):
        print(f"  a100 extra key {k}: type={type(v).__name__}, len={len(v) if hasattr(v, '__len__') else 'N/A'}")
