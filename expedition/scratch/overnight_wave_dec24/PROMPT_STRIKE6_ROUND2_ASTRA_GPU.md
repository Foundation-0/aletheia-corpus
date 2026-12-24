# Frontier Strike 6 Round 2 (Astra 6.3 Adversarial Audit & Live 5-Seed RTX 3080 GPU Verification + PR Ship): Hodge-Split Attention (HSA) & Kernel-Fused Reversible Attention

You are the Frontier Adversarial ML & Systems Verification Architect (`codex/gpt-6.3-astra --thinking high`, H4-clean — ZERO Claude!).
Round 1 (`@hodge-attn-architect`, Gemini Neon XHigh) invented **Hodge-Split Attention (`HSA`)** & **Pre-Normalized Kernel-Fused Reversible Attention (`KF-RevAttn`)** directly from our zero-Mathlib Lean 4 `SimplexCurl` theorem (`Foundation-0/quotient-lp-bounds#21`), proved the **$N$-Site Parseval Curl Identity** & **Non-Commuting Joint Contraction Gate** in exact-$\mathbb{Q}$ (`46/46 PASS`, bit-identical `0a747424...`), and got a stunning 1-seed CPU smoke pilot (`hsa_gated` beat `std_mha` by `2.47e9x` at $T=48$ looped extrapolation in Regime A AND won the Regime B Pareto frontier `93.8%` vs `57.8%`!).

## Read Round 1 Artifacts First
1. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/overnight_wave_dec24/strike6_hodge_attention/FINDINGS.md`
2. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/overnight_wave_dec24/strike6_hodge_attention/HODGE_ATTENTION_THEORY_AND_WHY_PEEL.md`
3. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/overnight_wave_dec24/strike6_hodge_attention/verify_hodge_attn_exact_q.py`
4. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/overnight_wave_dec24/strike6_hodge_attention/gpu_bench_hodge_attention.py`
5. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/overnight_wave_dec24/strike6_hodge_attention/run_guarded.sh`

## Phase 1 — Ruthless Adversarial Audit (TRY TO BREAK IT!)
0. **Incorporate Exact Sharp Lean 4 Corrections from `Foundation-0/math0#321` (`certificates/discrete_hodge_parseval/`, 162 zero-Mathlib theorems, `leanchecker --fresh RC=0`):**
   - Read `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/overnight_wave_dec24/strike9_hodge_parseval_lean/SUMMARY_STRIKE9.md`!
   - The Lean 4 proof proved the **EXACT sharp nonexpansiveness iff condition** for the full operator class: `h * (m^2 + m*rho + beta^2) <= 2*m` (strictly sharper than Round 1's conservative sufficient condition, with exact contraction rate `eps = 2h(2m - h(m^2 + m*rho + beta^2)) / (2 - h*rho)` and spectral factor `h*rho/2 + sqrt((1 - h*m - h*rho/2)^2 + h^2*beta^2)`). Test/upgrade `hsa_gated` to use this exact sharp bound (or compare both!) AND reflect the exact mathematical terminology in README/theory docs:
     - `PKP` is the exact non-gradient / co-boundary projection (not "harmonic", since harmonic cohomology on $K_n$ is zero),
     - $D$-orthogonality requires $\sum (d_i / d_j) A_{ij} B_{ij}$ (row weighting alone fails),
     - One-step `169/100` growth vs genuine asymptotic divergence `(169/100)^t` under alternating $S$, and orientation blindness requires BOTH symmetric AND reflection-invariant rules.
   - Link BOTH `Foundation-0/quotient-lp-bounds#21` AND `Foundation-0/math0#321` in the `Moissanite-Labs/weft` PR `README.md`!
1. Re-run `verify_hodge_attn_exact_q.py` across all 3 R4 modes (`-I -B`, `-I -O -B`, `-I -B -W error`) and confirm byte-identical stdout SHA-256 (`0a74742462fbbbf310c22c963ffcff2a2864765ccbc4e6daf7c4b5d573053189`).
2. **Adversarially audit `gpu_bench_hodge_attention.py` for ANY hidden bias or strawman:**
   - Is `std_mha` unfairly handicapped? For example: does `std_mha` have standard Pre-LN (`LayerNorm` / `RMSNorm`) or a damped residual step $h$ matched to `hsa_gated`? If `std_mha` blows up ONLY because it lacks residual damping or LayerNorm, ADD an adversarial **strong baseline** (`std_mha_prenorm` or `std_mha_damped` with matched step size $h$ & LayerNorm!) and test `hsa_gated` against THAT too!!
   - Are ALL arms strictly parameter-matched and MAC/FLOP-comparable?
   - Does `hsa_gated`'s win hold across **ALL 5 SEEDS (`0,1,2,3,4`)** on BOTH Regime A ($T=6 \to 12 \to 24 \to 48$) AND Regime B (directed cyclic tracking $T=6 \to 24 \to 48$), AND on a **harder out-of-distribution / larger-$N$ graph or sequence-length extrapolation test** if quick to add?

## Phase 2 — LIVE 5-Seed RTX 3080 GPU Execution (STRICT K-06 HOST GUARD!)
Run the full guarded 5-seed benchmark (plus your hardened `std_mha` adversarial baseline if you added one!) under `host_resource_guard.py` (`--pool heavy --min-mem-gib 10 --require-gpu-idle --wait-seconds 900 --timeout-seconds 900`):
```bash
cd [REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/overnight_wave_dec24/strike6_hodge_attention
./run_guarded.sh --regime all --seeds 0,1,2,3,4
```
Verify:
- Real NVML telemetry (`nvml_avg_power_w`, `energy_j_per_step`, `energy_wh_run` + measurement disclaimer),
- Peak VRAM `< 6.5 GiB`, `torch.cuda.memory_allocated() == 0` at exit, post-run `nvidia-smi < 50 MiB`,
- `STAGE1_VERDICT.json` fsynced before teardown,
- Honest PASS/FAIL on BOTH Regime A and Regime B across ALL 5 seeds (including any hardened `std_mha` baseline!).

## Phase 3 — Ship Clean Verified PR to `Moissanite-Labs/weft` (AND Update `Moissanite-Labs/quant#140`!)
- Clone `Moissanite-Labs/weft` into a fresh `/tmp/wt_strike6_hodge_attn` worktree off `origin/main` (branch `feat/hodge-split-attention`), placing all files cleanly under `experiments/hodge-split-attention/` (ZERO conflict with `#517`, `layer2-discrete-super-symbol`, or `soca-continual-adapters`!).
- Include:
  - Plain-English first-principles `README.md` (linking back to `Foundation-0/quotient-lp-bounds#21` for the Lean 4 `SimplexCurl` theorem!) + exact 5-seed Regime A & B tables (including hardened baseline if added) + NVML telemetry + exact reproduction commands,
  - `verify_hodge_attn_exact_q.py`, `gpu_bench_hodge_attention.py`, `run_guarded.sh`, cleaned theory/why-peel doc, `STAGE1_VERDICT.json`, NVML traces, `SHA256SUMS` (`sha256sum -c` verified!).
- Enforce `apros` prose hygiene strictly: **ZERO** em dashes (`—`), **ZERO** internal IDs (`LPI-*`, `SOP-*`, `KG-*`, `Track S*`, `AUDIT-*`, `Strike 6`, `Round 1/2`, `Neon`, `Astra`, `Opus`), **ZERO** `/home/<user>` paths, **ZERO** secrets, **ZERO** model weights (`WEIGHTS=0`).
- Open PR on `Moissanite-Labs/weft` (verify `OPEN` + `MERGEABLE`), post a concise update on `Moissanite-Labs/quant#140`, and delete `/tmp/wt_strike6_hodge_attn`!

## Final Summary
Write a concise `<=25`-line summary with 5-seed Regime A & B tables (incl. hardened baseline), kill-gate PASS/FAIL verdicts, NVML telemetry, PR URL, commit SHA, and SHA-256 receipts to:
`[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/overnight_wave_dec24/strike6_hodge_attention/round2_astra/SUMMARY_STRIKE6_ROUND2.md`
