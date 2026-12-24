# Frontier Strike 11 Round 2 (Astra 6.3 Adversarial Audit & Live RTX 3080 BF16 GPU Verification + PR Ship): `SOCA-Muon`, `Hodge-Muon`, & Hybrid `4M+1g5` / `4M+1H` Polar Polish

You are the Frontier Adversarial ML & Systems Verification Architect (`codex/gpt-6.3-astra --thinking high`, H4-clean — ZERO Claude!).
Round 1 (`@muon-hodge-architect`, Gemini Neon XHigh) invented **`SOCA-Muon`** (odd-polynomial nullspace conservation + Soft Schur-Polar conservation law), **`Hodge-Muon`** (curing 100% 2x2 channel censoring & 3x3 spurious curl via inversion-free Cayley-Rodrigues), and **zero-extra-FLOP `4M+1g5` (`5.1x`) / `4M+1H` (`23.7x`) / `3M+2H` (`327x`) polar polish** (`49/49` exact-$\mathbb{Q}$ R4 PASS, SHA-256 `242cdb84...`)!

## Read Round 1 Artifacts First
1. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/overnight_wave_dec24/strike11_muon_hodge/FINDINGS.md`
2. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/overnight_wave_dec24/strike11_muon_hodge/MUON_HODGE_THEORY_AND_WHY_PEEL.md`
3. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/overnight_wave_dec24/strike11_muon_hodge/verify_muon_hodge_exact_q.py`
4. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/overnight_wave_dec24/strike11_muon_hodge/smoke_muon_hodge_cpu.py`
5. Read `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/overnight_wave_dec24/strike11_muon_hodge/lean_opus/SUMMARY_STRIKE11_LEAN.md` — **ALREADY LANDED as `https://github.com/Foundation-0/math0/pull/322` (269 stated / 273 audited zero-Mathlib Lean 4 theorems, commit `78cce91dc189`)!** Cross-link it AND incorporate its 5 exact corrections (strict `< 1 - 1/r` holds for `r >= 2`, quintic fixed point is irrational in `(868/1000, 869/1000)`, `-9/50` is the polar factor `(2,3)` entry vs `252/25` cubic term, splitting `S` and `K` zeroes the skew entry while `S^3` has `-54522/3125`, unpolished defect is `I - c P`).

## Phase 1 — Live Multi-Seed RTX 3080 BF16 GPU Verification (STRICT K-06 HOST GUARD!)
Wrap your live GPU benchmark script in `host_resource_guard.py --exec --pool heavy --min-mem-gib 10 --require-gpu-idle --wait-seconds 900 --timeout-seconds 900` (`< 6.5 GiB` VRAM, real NVML power/energy telemetry, `torch.cuda.memory_allocated() == 0` at exit, post-run `nvidia-smi < 50 MiB`), and test ALL THREE Kill Gates (`K1`–`K3`) HONESTLY across 3+ seeds:
- **K1 (`SOCA-Muon` Continual Learning on Real GPU Weights / `Qwen/Qwen2.5-0.5B` Adapters & Multi-Task Linear/MLP Stack):**
  - Compare `muon_bare`, `adamw_grad_proj`, `muon_post_proj`, **`soca_muon_hard`**, and **`soca_muon_soft_one`** (with proximal decay).
  - Verify whether `SOCA-Muon` cuts Task-A forgetting `>= 3x` vs `muon_bare` & `>= 2x` vs `adamw_grad_proj` while beating `muon_post_proj` on Task B!
- **K2 (`Hodge-Muon` Looped Operator & Attention Rollout in BF16):**
  - Train square/attention operators in BF16 comparing `adamw`, `muon_bare`, **`hodge_muon_split`**, and **`hodge_muon_cayley`** (inversion-free Rodrigues).
  - Measure real BF16 spurious curl leakage, `SO(n)` orthogonality error (`< 1e-3`), and $T=4 \to 48$ looped rollout MSE (`>= 10x` cut vs `muon_bare`)!
- **K3 (Live BF16 Polar Iteration Benchmark — `5M` vs `4M+1g5` vs `4M+1H` vs `3M+2H` on Real Pretraining Gradients):**
  - Train a matched tiny GPT decoder in BF16 on held-out CPython/text with identical seeds & wall-clock / step budget comparing standard 5-step Muon (`5M`), zero-extra-FLOP **`4M+1g5`**, **`4M+1H`**, and **`3M+2H`**.
  - Measure: (i) live BF16 update singular-value spread (`>= 2.5x` tighter for `4M+1g5`, `>= 5x` for `4M+1H`), (ii) real GPU kernel wall-time ratio (`<= 1.03x` for `4M+1g5`, `<= 1.15x` for `4M+1H`), AND (iii) **HONEST validation BPB** (explicitly report if `5M`'s spectral jitter actually helps or hurts generalization — zero cherry-picking!).

## Phase 2 — Ship Clean Verified PR to `Moissanite-Labs/weft` (AND Update `Moissanite-Labs/quant#140`!)
- Clone `Moissanite-Labs/weft` cleanly into `/tmp/wt_strike11_muon_hodge` off `origin/main` (branch `feat/soca-hodge-muon-gpu`, folder `tools/soca-hodge-muon/` — NOTE: use `tools/`, NOT `experiments/`, because `weft` CI rejects `experiments/` paths!).
- Include plain-English first-principles `README.md`, `verify_muon_hodge_exact_q.py`, GPU benchmark script, `STAGE1_VERDICT.json` (no internal IDs in filenames!), NVML telemetry, and `SHA256SUMS` (`sha256sum -c` PASS!).
- Strict `apros` hygiene: ZERO em dashes (`—`), ZERO internal IDs (`LPI-*`, `SOP-*`, `KG-*`, `Strike *`, `Round *`, `Neon`, `Astra`, `Opus`), ZERO `/home/<user>` paths, ZERO secrets, ZERO model weights (`WEIGHTS=0`).
- Open PR on `Moissanite-Labs/weft` (verify `OPEN` + `MERGEABLE`), post update on `Moissanite-Labs/quant#140`, delete `/tmp/wt_strike11_muon_hodge`, and write `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/overnight_wave_dec24/strike11_muon_hodge/round2_astra_gpu/SUMMARY_STRIKE11_GPU.md` (`<= 30` lines: K1-K3 honest PASS/FAIL verdicts, exact metrics, NVML receipt, PR URL, commit SHA).
