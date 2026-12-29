# SOP-25 x SOP-27 Quantitative Transfer & 3-Architecture Causal Law Why-Peel

ZERO GPU USAGE (`CUDA_VISIBLE_DEVICES=""`). Pure exact math, Python CPU verification, and comparative analysis of existing frozen results on disk.

Primary sources on disk:
1. `ProjectDXAI/math` portal report & local clone:
   - `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/portal_projectdxai_math/PROJECTDXAI_MATH_REPORT.md`
   - `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/portal_projectdxai_math/repo_math/` (inspect specifically the papers & Lean/Python verifiers containing: covering radius `rho(P_W Z^r)^2`, difference cover `4w <= (q+b)^2`, `det(Lambda)^2 >= c+1`, Volterra-Jensen `K_avg >= sqrt(3*pi/8)` + `256`-entry LUT + Bellman `tau* = 41/50` + 3-pass SIMT compaction, Walsh-Fejer `<= b/3 + 1/6`, and projective Walsh two-shell `binom(2k+1,k)` / `mod-2^l` ANF cap).
2. Our 3-Architecture SphereMap LUT4 Deconv v2 Campaign + Decode-Fiber Why-Peel:
   - `LFM3-1.7B` (`PROMOTE_V2`): `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/gpu_strike20_gauss_seidel_deconv/SHIP_LFM3_V2_RECEIPT.md` and `deliverable/results/{selection,evaluation}.json`
   - `Dory` (`KEEP_V1`): `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/gpu_strike22_dory_m2_deconv/deliverable/results/decision.json`
   - `Gemma-4-E4B-IT` (`KEEP_V1`): `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/gpu_strike23_gemma4_v2_deconv/ASTRA_GPU_STRIKE23_REPORT.md` and `deliverable/results/` (including any finished `curves` diagnostics!)
   - Decode-fiber defect & Why-Peel: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/portal_enuminous/SOP27_WHY_PEEL_DECODE_FIBER_LINEAGE.md`

## Objective A: Exact-Operator Transfer Test from `ProjectDXAI/math` to `SphereMap LUT4` / `SiliQuant` / `kernels` (Law 5 — ZERO Vocabulary Smuggling!)
For EACH candidate operator in `ProjectDXAI/math`:
1. Strip labels (`Stage A -> B`): read the ACTUAL theorem statement and hypotheses in `repo_math/papers/` and `lean_bundle/` (never trust title/summary!).
2. Test exact typed applicability to our 4-bit Hadamard-rotated LUT quantization (`SphereMap LUT4` / `SiliQuant`) and SIMT GPU kernels (`Moissanite-Labs/kernels`):
   - **Op 1:** Lattice covering radius `rho(P_W Z^r)^2 <= min((r^2-1)/(12r), d/6)` & `rho(L_pi)^2 <= (1/4) sum p_j^{-1}` -> does this bound post-Hadamard blockwise quantization error or optimal group scale / sub-lattice codebook design, OR is its domain (lattice projection / DLP / cryptography) structurally disjoint?
   - **Op 2:** Volterra-Jensen `K_avg >= sqrt(3*pi/8)`, `256`-entry LUT, Bellman `tau* = 41/50`, 3-pass SIMT compaction -> what problem is this actually solving in `repo_math`? Does the 3-pass SIMT compaction or `tau*` / LUT structure transfer cleanly to Triton/CUDA 4-bit dequant+GEMV or sparse-activation compaction, OR is it a domain mismatch?
   - **Op 3:** Walsh-Fejer `<= b/3 + 1/6` and projective Walsh two-shell `binom(2k+1,k)` -> does this bound or characterize the exact Hadamard cancellation hole (`H([8,8,0^62])/8` producing 32 zeros) we just proved in `SOP27_WHY_PEEL_DECODE_FIBER_LINEAGE.md`?
3. For every operator, output an honest verdict: `EXACT_TRANSFER` (with exact typed map + falsifiable kill-gated CPU/GPU test) OR `STRUCTURAL_OBSTRUCTION` (with exact mismatched hypothesis).

## Objective B: SOP-25 x SOP-27 Why-Peel of Our 3-Architecture Causal Law (`LFM3` vs `Dory` vs `Gemma-4-E4B-IT`)
Apply the full T1-T4 False-Bedrock Sieve to `GPU_STRIKE23` (`Gemma-4-E4B-IT` `KEEP_V1`) alongside `LFM3` (`PROMOTE_V2`) and `Dory` (`KEEP_V1`):
1. **Why did `+R` (`J_local_80` + final-norm refit) beat `B3` on Pooled KL (`0.04704 < 0.04715`) and crush PPL on ALL 4 splits (`Wiki 2K 83.95 -> 80.53`, `Wiki 16K 69.25 -> 66.65`, `GSM8K 11.99 -> 11.87`, `ARC-C 23.38 -> 23.31`) YET fail the `ARC-C` KL gate (`93.00% < 99%`)?**
   - Peel the `KL + 0.05 * NLL` selection objective! Compute from the ACTUAL saved `GPU_STRIKE23` JSONs (no GPU needed!): did `J_local_90` or `GS_local_80` (WITHOUT `+R`!) actually beat `B3` on `ARC-C` KL (`0.04027` and `0.04056` vs `0.04063`) AND Pooled KL AND all 4 PPL splits? Did the `+0.05 * NLL` term in selection loss over-fit final-norm logit temperature on prose/code (`Hyper`), hurting multiple-choice `ARC-C` teacher KL?
2. **Why did `J_dc` (teacher-forcing `W_f X_t`) degrade `Wiki 16K` long-context KL (`+0.00082..+0.00315` vs `J_local`)?**
3. **Why did `LUT_global_1.0` equal `LUT_fixed` to 12 decimal places (`0.000000000000`) and why did `LUT_per_proj` fail to beat `J_local_80`?** (Check whether `deliverable/` used CPU/LUT-aware path or hit the fused-PTX LUT-omission bug from `SOP27_WHY_PEEL_DECODE_FIBER_LINEAGE.md`!! CRITICAL T1 BUG CHECK!!)
4. Synthesize the exact **3-Architecture Causal Law** (`LFM3` hybrid conv+attn vs `Dory` vs `Gemma-4` transformer with sliding-window/global attn & logit softcap/final-norm) with explicit `T1/T2/T3/T4` verdicts and the single highest-EV next experiment!

## Deliverable
Write a crisp, quantitative report (`<= 120` lines) to:
`[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/portal_projectdxai_math/ASTRA_PROJECTDXAI_QUANT_AND_3ARCH_WHY_PEEL.md`
including:
- Objective A exact-operator transfer table (`EXACT_TRANSFER` vs `STRUCTURAL_OBSTRUCTION`, citing exact `repo_math` file:line)
- Objective B 3-Architecture Causal Law + `T1-T4` table + **critical T1 check on whether `GPU_STRIKE23`'s `LUT_per_proj`/`LUT_global` arms were affected by the fused-PTX LUT-omission bug!**
- Exact next-strike recommendation (e.g., `Moissanite-Labs/kernels` hardening PR + pure-KL `+R` ablation or publish 3-architecture study).
