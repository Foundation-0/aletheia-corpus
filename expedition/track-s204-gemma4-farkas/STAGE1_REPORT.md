# Track S204 Stage-1 Report (`EXP-Q96`: `quotient-lp-bounds PR#5` Farkas Peeling on `Gemma-4-E4B-it`)

- **Model:** `google/gemma-4-E4B-it` (`4ecc2ba63bcac23ba4a767fc87025b1450f84c9c`)
- **PREREG SHA-256:** `ba7dd8e6a0cdc0448a14b0cf7a906ae160259f23f6e6bf20b54bc98f521ba22a`
- **Novelty & Oracle Tags:** `N0, N1, N2` | oracles `exact, sampled, anchor`
- **Decision:** **`FALSIFIED`** (`KG-1=PASS`, `KG-2=FAIL`, `KG-3=PASS`)

## Diagnosis of `Track S193` `0.8824` Raw-262K HF BF16 Cosine Gap
- **S193 `.slgb v3` Canonical Prompt:** `cos_sc=0.873569`, `cos_cent=0.961262`, `top1=568/568`
- **Root Attribution:** Track S193 quantized tied embed_tokens/lm_head using output-only h_lm_cal ActGram-EF (-1.66 dB input lookup loss, 18.78 dB -> 20.44 dB RTN) and left coupled KV-sharing roots (L22/L23), L0, L41, and ple_mod at uniform 4.5 bpw with unfloored Gram damping, producing a -2.11 global DC logit shift on near-zero-mean prompts; 1/D-floored balanced embed_tokens (alpha=1/16) + 2-layer 1-cochain Farkas 8.5 bpw peeling resolves both within <= +5% bytes.
- **1-Cochain Farkas Tower (`Q1 -> Q2`, pure `Fraction`):** `cohomological_identity=True`, `zero_overallocation=True`, `sum_H=2973/128`, `upgraded_linears=118` (`+4.75%` bytes); `PROOF.md s4.4` must-fail controls `unsafe_stale_rejected=True`, `neg_cycle_rejected=True`.

## Matched Arm Comparison (Raw-262K Logit Cosine, NLL, & `S200` `L_ans` Fidelity)
- **Canonical 5-Tok Prompt (`[2, 107, 236743, 818, 2248]`):** `S193=0.873569` -> `Shuffled=0.967280` -> `Pareto#15550=0.959574` -> **`S204 Farkas=0.956243`** (`cos_cent=0.978083`, `top1=568/568`)
- **Held-Out `Eval` Prompts (`N=24`):** `S193 mean=0.990083` (`cent=0.985848`, `top1=79.2%`) | `Shuffled mean=0.992434` (`cent=0.988233`, `top1=91.7%`) | `Pareto mean=0.993922` (`cent=0.990380`, `top1=91.7%`) | **`S204 Farkas mean=0.993990`** (`cent=0.989970`, `top1=91.7%`)
- **Paired Permutation Tests (`cos_sc` / `cos_cent`):** `Farkas vs S193` `d_cos=+0.003908` (`p=0.00050`), `d_cent=+0.004121` (`p=0.00025`); `Farkas vs Shuffled` `d_cos=+0.001556` (`p=0.00050`), `d_cent=+0.001737` (`p=0.00025`)
- **Held-Out `WT2` (`12,240` tok) & `GSM8K` (`11,701` tok) (`exact_slgb_quantized`):** `Ref BF16=(4.8585, 2.3644)`, `S193=(4.8917, 2.3779)`, `Shuffled=(4.8906, 2.3773)`, `Pareto=(4.8716, 2.3668)`, **`S204 Farkas=(4.8612, 2.3690)`** (full-seq `top1=91.93%`)
- **Track `S200` Calibrated `L_ans` Fidelity (`64` held-out MCQ items):** `Ref perm_var_z(L_ans/L_MCF)=(0.7135, 0.6409)`; `S193 rho(L_ans/L_MCF)=(0.9396, 0.9735)`; **`S204 Farkas rho(L_ans/L_MCF)=(0.9449, 0.9687)`** (`perm_var_z=0.7378` vs `L_MCF=0.6411`)

## Packed `.slgb v4` Integrity, Resource Discipline & Live NVML
- **`.slgb v4` Size & `SECDED(72,64)`:** `3,042,551,676` B (`+4.75%` vs `S193` `2,904,684,336` B <= `+5.0%`), `SECDED72=305,561,600` words (`0` mismatches, `100%` coverage), `sec_heal=True`, `ded_detect=True`, `tamper_rejected=True`, `slgb_v4_roundtrip_cos=0.999747`
- **Memory & Teardown:** `peak_vram=2.851 GiB` (`< 7.0 GiB`), `peak_rss=15.202 GiB`, `cuda_alloc_after=0 B`, `wall_s=622.90 s`
- **Live NVML (`UNCONTROLLED_LAPTOP_NOT_CLAIMED`):** `61.04 W`, `0.00206 J/tok`, `485.59 tok/J`, `10.452832 Wh`, `peak=73 C` (`61646` @ `100.0 Hz`) — Energy readings are not guaranteed to be consistent due to uncontrollable variables (thermal state, ambient temperature, fan curve, and dynamic power limits).
