# Track S204 Stage-1 Report (`EXP-Q96`: `quotient-lp-bounds PR#5` Farkas Peeling on `google/gemma-4-E4B-it`)

- **Model:** `google/gemma-4-E4B-it` (`4ecc2ba63bcac23ba4a767fc87025b1450f84c9c`)
- **PREREG SHA-256:** `ba7dd8e6a0cdc0448a14b0cf7a906ae160259f23f6e6bf20b54bc98f521ba22a`
- **Novelty & Oracle Tags:** `N0, N1, N2` | oracles `exact, sampled, anchor`
- **Decision:** **`FALSIFIED`** (`KG-1=PASS`, `KG-2=FAIL`, `KG-3=PASS`, `partial_eligible=False`, `top1_ok=False`, `slgb_ok=True`)

## Diagnosis of `Track S193` Raw-262K HF BF16 Cosine Gap (PREREG Reported `0.8824` vs Re-Evaluated `0.873569`)
- **S193 `.slgb v3` Canonical Prompt (`[2, 107, 236743, 818, 2248]`):** `cos_sc=0.873569`, `cos_cent=0.961262`, `top1=568/568`
- **Root Attribution:** Re-evaluated Track S193 .slgb v3 on canonical prompt gave cos_sc=0.873569 (cos_cent=0.961262, vs PREREG S193 reported 0.882394); 1/D-floored balanced tied embed_tokens/lm_head (alpha=1/16) + 2-layer pure-Q 1-cochain Farkas 4.5->8.5 bpw peeling (118 upgraded linears, sum_H=2973/128) raises canonical cos_sc to 0.956243 (cos_cent=0.978083) and cuts matched-split WT2 quantization loss by 91.81% exact (91.9% at 4dp rounding) within +4.75% <= +5.0% bytes.
- **1-Cochain Farkas Tower (`Q1 -> Q2`, pure `Fraction`):** `cohomological_identity=True`, `zero_overallocation=True`, `sum_H=2973/128` (`sum_d=3439/16`), `upgraded_linears=118` (`+4.75%` bytes, matched `137,871,360` B across Farkas/Pareto/Shuffled <= exact-Q ceiling `137,972,505` B); `PROOF.md s4.4` must-fail controls `unsafe_stale_rejected=True`, `neg_cycle_rejected=True`.

## Cross-Track WT2 Split-Drift Reconciliation, Exact Loss Cut, & Confound Disclosures
- **WT2 Split Separator Drift (`S204-H1`):** Recorded Stage-1 GPU run joined WT2 texts with `\n\n` (eval seq SHA-256 `17d39911fcbce776...`) vs `Track S193`'s `\n` (eval seq SHA-256 `fd16cf01f0a169ea...`), causing **`123/12,240`** eval target-token mismatches (`112/12,240` cal) and a **`+0.044069`** `ref_bf16` WT2 offset (`4.858519` vs `PREREG` S193 `4.814449`; `GSM8K` had no cross-row join and matched to `+0.000404`). `build_disjoint_wt2_splits` now defaults to `\n` for exact `S193` parity on future live runs.
- **Matched-Split WT2 Quantization-Loss Cut & `PARTIAL` Gate:** Internal 5-arm parity is intact (`exact_slgb_quantized`); WT2 quantization delta dropped `+0.033133` -> `+0.002714` nats, an exact **`91.81%`** (`91.808304%`) loss cut (vs **`91.9%`** from 4-dp rounded table values; `GSM8K` exact cut `66.39%`). Although `S204` WT2 exceeds `KG-2` `4.86` by only `+0.001233`, `PARTIAL` explicitly requires `eval_top1_agree >= 98%` (`91.67%` fails) and intact `.slgb v4` checks, so `decision = FALSIFIED` stands independently of the WT2 margin.
- **Null-Arm & Corpus Disclosures (`S204-M3`, `S204-L5`):** Recorded Stage-1 GPU run zeroed off-diagonal Gram entries on ARM_SHUF's 24 upgraded 8-bit linears; apply_1d_presolve_gram_floor and live quantization now reuse identical full 1/D-floored ActGram-EF across ARM_SHUF, ARM_PARETO, and ARM_FARKAS for future live runs (ARM_PARETO already had zero confound). Held-out KG-1 cosine prompts (N=24) use first 12 wt2_eval + first 12 gsm8k_eval prefixes (3 each per length in [5,8,16,32], BOS=2), coupling KG-1 and KG-2 eval corpora while remaining strictly disjoint from all calibration splits.

## Matched Arm Comparison (Raw-262K Logit Cosine, NLL, & `S200` `L_ans` Fidelity)
- **Canonical Prompt (`[2, 107, 236743, 818, 2248]`):** `S193=0.873569` -> `Shuffled=0.967280` -> `Pareto#15550=0.959574` -> **`S204 Farkas=0.956243`** (`cos_cent=0.978083`, `top1=568/568`)
- **Held-Out `Eval` Prompts (`N=24`):** `S193 mean=0.990083` (`cent=0.985848`, `top1=79.2%`) | `Shuffled mean=0.992434` (`cent=0.988233`, `top1=91.7%`) | `Pareto mean=0.993922` (`cent=0.990380`, `top1=91.7%`) | **`S204 Farkas mean=0.993990`** (`cent=0.989970`, `top1=91.7%`)
- **Paired Permutation Tests (`cos_sc` / `cos_cent`):** `Farkas vs S193` `d_cos=+0.003908` (`p=0.00050`), `d_cent=+0.004121` (`p=0.00025`); `Farkas vs Shuffled` `d_cos=+0.001556` (`p=0.00050`), `d_cent=+0.001737` (`p=0.00025`)
- **Held-Out `WT2` (`12,240` tok) & `GSM8K` (`11,701` tok) (`exact_slgb_quantized`):** `Ref BF16=(4.8585, 2.3644)`, `S193=(4.8917, 2.3779)`, `Shuffled=(4.8906, 2.3773)`, `Pareto=(4.8716, 2.3668)`, **`S204 Farkas=(4.8612, 2.3690)`** (full-seq `top1=91.93%`)
- **Track `S200` Calibrated `L_ans` Fidelity (`64` held-out MCQ items):** `Ref perm_var_z(L_ans/L_MCF)=(0.7135, 0.6409)`; `S193 rho(L_ans/L_MCF)=(0.9396, 0.9735)`; **`S204 Farkas rho(L_ans/L_MCF)=(0.9449, 0.9687)`** (`perm_var_z=0.7378` vs `L_MCF=0.6411`)

## Packed `.slgb v4` Integrity, Resource Discipline, R5 Closure & Live NVML
- **`.slgb v4` Size & `SECDED(72,64)`:** `3,042,551,676` B (`+4.75%` vs `S193` `2,904,684,336` B <= `+5.0%`), `SECDED72=305,561,600` words (`0` mismatches, `100%` coverage), `sec_heal=True`, `ded_detect=True`, `tamper_rejected=True`, `slgb_v4_roundtrip_cos=0.999747`
- **Memory, Teardown & R5 Probes:** `peak_vram=2.851 GiB` (`< 7.0 GiB`), `peak_rss=15.202 GiB`, `cuda_alloc_after=0 B`, `wall_s=622.90 s`, `r5_closure_probes=72/72 PASS`
- **Live NVML (`UNCONTROLLED_LAPTOP_NOT_CLAIMED`):** `61.04 W`, `0.00206 J/tok`, `485.59 tok/J`, `10.452832 Wh`, `peak=73 C` (`61646` @ `100.0 Hz`) — Energy readings are not guaranteed to be consistent due to uncontrollable variables (thermal state, ambient temperature, fan curve, and dynamic power limits).
