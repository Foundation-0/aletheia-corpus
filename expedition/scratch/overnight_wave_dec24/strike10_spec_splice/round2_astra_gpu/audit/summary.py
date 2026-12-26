import json
from pathlib import Path
v=json.load(open("STAGE1_VERDICT_STRIKE10.json"))
s=v["runs"]["splice"]
c=v["credit"]["canonical"]
def rates(key):
 return " / ".join(f'{c["table"][key][k]["throughput"]:.9f}' for k in ("credit","static4","streak","aimd","flat"))
def kl(n):
 b=s["blocks"][str(n)]
 return " / ".join(f'{b["scores"][k]["kl"]:.9f}' for k in ("naive","random","unwhitened","isotropic","metric"))+f' (naive/metric {b["ratio"]:.9f})'
summary=f"""# Qwen2.5-0.5B GPU audit
- [weft PR 521](https://github.com/Moissanite-Labs/weft/pull/521) OPEN, MERGEABLE, review required. Signed-off commit `9d4ddc2169a632caf6f3e1ccd1cf9b0670838ccd`.
- [Tracker update](https://github.com/Moissanite-Labs/quant/issues/140#issuecomment-8018792542). [Lean reference](https://github.com/Foundation-0/quotient-lp-bounds/pull/24) reports 304 theorems.
- Offline revision `060db6499f32faf8b98477b0a26969ef7d8b9987` on RTX 3080 Laptop 8 GiB. Calibration 96 fit + 32 tune, held-out 64 GSM8K + 32 CPython + 32 Lean.
- **K1 FAIL**. BF16 rank 32, 1,024 positions, KL in nats ordered naive / random / unwhitened / isotropic / LM-head Fisher.
- Four central layers {kl(4)}.
- Six central layers {kl(6)}. Both miss 2x and lose to unwhitened SVD.
- **K2 FAIL**. Spearman over 24 layers, floor 0.230434783, update curl 0.505217391, attention curl -0.269565217, joint 0.417228716 below 0.45.
- Coupled and additive both skip [9,10,12,13,18,21] zero-based, KL 0.724795427 and agreement 61.5234375%. Uniform naive 3.072944062, repaired 8.111261347.
- **K3 PASS**. 8,192 target-prefix draft matches tested, 72.25341796875% accepted individually. Good retention 98.0253273%. Worst slowdown 1.028025 vs 37/36 (+0.0240541%).
- Throughput in units of serial cost, ordered credit / static 4 / streak / AIMD / flat. Real interleaving {rates("interleaved")}. Forced drought {rates("drought")}.
- Measured medians, 200 trials per width. Fitted (E,A,q)=(77,736,1000), floor 3271/3000. Replay estimates 99.0005 tokens/s vs serial 101.6974 overall. No end-to-end speedup established.
- **K4 FAIL**. W=8 vs 1, 64 GSM8K prompts x 256 steps each. Both recover 64/64 but exceed 3% replay. No missed flips.
- BF16 raw 17/64, replay 5125/16384 (31.280517578125%). Calibrated epsilon 1.4375, max 2.3125, six exceedances.
- FP16 raw 54/64, replay 1017/16384 (6.207275390625%). Calibrated epsilon 0.21484375, max 0.203125, zero exceedances.
- **K5 PASS**. 32,768/32,768 within tanh(epsilon/2) and the one-sided spread bound, tolerance 1e-12. Max TV BF16 0.138744438, FP16 0.018024177.
- All three jobs under heavy guard, 10 GiB RAM minimum, idle GPU, 900 s wait and timeout each. Exit allocated 0 bytes and post-run 2 MiB each. NVML peak 2923.1875 MiB.
- NVML 21,000 samples, nvml_avg_power_w=77.3546524632, energy_j_per_tok=1.99506833388 over 40,960 reference tokens including all audit passes, energy_wh_run=22.6994441543.
- Three modes, 6,236 checks. Original stdout SHA-256 `1513933d330e048517708b3990e5d0bd4d0d131f353af17748194b7e8e9f2205`.
- Published verifier checks attaining cycles directly. Two renamed fields, unchanged values. stdout SHA-256 `{v["exact"]["stdout_sha256"]}`. Six faults rejected.
- Local `experiments/schur-spec-credit/` and `STAGE1_VERDICT_STRIKE10.json`. PR uses `tools/schur-spec-credit/STAGE1_VERDICT.json` because CI rejects experiments/ and the filename carries an internal ID.
- SHA256SUMS 10/10, four numerical tests, path checks, sign-off, live prose checks and secret scan passed. WEIGHTS=0.
"""
Path('SUMMARY_STRIKE10_GPU.md').write_text(summary)
