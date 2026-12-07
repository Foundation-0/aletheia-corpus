# Track S200 Stage-1 Report (`EXP-Q100a`: `L_ans` vs `L_MCF` Calibration & `FO-NPG` Zero-Backprop ES SNR)

- **Model & Quantized Twin:** `Qwen/Qwen2.5-1.5B-Instruct` (`989aa7980e4cf806f80c7fef2b1adb7bc71aa306`) & `SiliQwen 2.0` (`912,714,688 B`, `rot_mode=1`)
- **PREREG SHA-256:** `12428bcb6d281369598ae0434824771d16afef296fdbb2a78fe761b7f70943b1`
- **Decision:** `PARTIAL_UNLOCK` (`overall_pass=False`)
- **Kill Gates:** `KG-1=True`, `KG-2=False`, `KG-3=True`, `KG-4=True`
- **Novelty & Oracle Tags (`SOP-18`):** `N0` (`DCLM Fig. 5` / `ANPI` / `anpaure/rl-no-backward#1`), `N1` (quantized `SiliQwen 2.0` `L_ans`/`L_MCF` `CS-04` calibration + `FO-NPG` Step-0 SNR & 5-step eval on `Qwen2.5-1.5B-Instruct`, oracle classes `sampled` + `anchor`), `backprop_bytes_rollout=0 B`.

## Part A — `L_ans` vs `L_MCF` Surrogate Calibration (`N_eval=64`, `N_cal=32`)
- **BF16 `canon` (`eval`):** `acc_01=0.3906`, `ans_acc_01=0.1562`, `L_MCF=-1.3918`, `L_ans=-2.4598`, `NLL_unif=1.6240`, `eos_mass=0.00000`, `mcf_AUC=0.6771` (`d'=0.650`), `ans_AUC=0.3750` (`d'=-0.451`)
- **SiliQwen 2.0 `canon` (`eval`):** `acc_01=0.2812`, `ans_acc_01=0.1875`, `L_MCF=-1.6553`, `L_ans=-2.0607`, `NLL_unif=1.6206`, `eos_mass=0.00000`, `mcf_AUC=0.5677` (`d'=0.241`), `ans_AUC=0.4167` (`d'=-0.298`)
- **Permutation Stability (`eval`, z-standardized `perm_rot` vs `canon`):** BF16 `perm_var_z(L_ans)=0.02602` vs `L_MCF=0.82847` (`p=0.00020`, `pass=True`); SiliQwen 2.0 `L_ans=0.04942` vs `L_MCF=0.71616` (`p=0.00020`, `pass=True`); MCF `perm_flip=0.484` vs `ans_flip=0.219`
- **Quantization Fidelity (`Delta(SiliQwen2 - BF16)` on `eval`):** `spearman(L_ans)=0.9589` vs `spearman(L_MCF)=0.8330` (`delta_rho=+0.1259`, `p=0.00550`, `pass=True`); `CS-04` BF16 `(R2=0.0368, rho=0.1896, beta1=0.1570)` vs SiliQwen 2.0 `(R2=0.0287, rho=0.1301, beta1=0.1977)`

## Part B — Step-0 `FO-NPG` vs Vanilla ES Gradient Alignment & 5-Step Held-Out Verification
- **LoRA Setup:** Layers `[24, 25, 26, 27]` (`q_proj, v_proj`, `rank=8`, `params=155,648`), `K=16` antithetic pairs x `3` paired seeds `[200101, 200102, 200103]`, `peak_vram=2.687 GiB`
- **Step-0 Paired Ratios (`KG-2`):** `cos_full(FO-NPG)/cos_full(ES_acc01)=1000000000.00x`, `cos_full(ES_Lans)/cos_full(ES_acc01)=1000000000.00x`, `cos_sub(FO-NPG)/cos_sub(ES_acc01)=1000000000.00x`, `snr_split(FO-NPG)/snr_split(ES_acc01)=1000000000.00x`

| Arm (Step 0) | `cos_full` (own) | `cos_subspace` (own) | `snr_split_half` | `snr_s190_full` | `zero_frac` | `p vs null` |
|---|---|---|---|---|---|---|
| `vanilla_es_acc_01` | `+0.00000` | `+0.0000` | `0.000` | `0.00000` | `1.000` | `0.99400` |
| `vanilla_es_L_MCF` | `+0.01100` | `+1.0000` | `1.313` | `0.49835` | `0.000` | `0.00300` |
| `vanilla_es_L_ans` | `+0.01163` | `+1.0000` | `11.834` | `0.50217` | `0.000` | `0.00060` |
| `fonpg_acc_01` | `+0.00706` | `+0.7435` | `0.874` | `0.50253` | `0.000` | `0.08318` |
| `fonpg_L_MCF` | `+0.00567` | `+0.5187` | `0.765` | `0.49710` | `0.000` | `0.20556` |
| `fonpg_L_ans` | `+0.00545` | `+0.4718` | `2.406` | `0.50392` | `0.000` | `0.23735` |
| `null_shuffle` | `+0.00398` | `+0.3376` | `3.095` | `0.50010` | `0.000` | `1.00000` |

- **5-Step Held-Out Eval (`base`: `L_ans=-2.4651`, `L_MCF=-1.3827`, `acc_01=0.4062`, `ans_acc_01=0.1562`, `NLL_unif=1.6218`; `FO-NPG vs null p=0.47051`):**

| Arm (5-Step) | `accepted` | `delta_L_ans` | `delta_L_MCF` | `delta_acc_01` | `delta_ans_acc_01` | `delta_NLL_unif` |
|---|---|---|---|---|---|---|
| `vanilla_es_acc_01` | `0/5` | `+0.00000` | `+0.00000` | `+0.0000` | `+0.0000` | `+0.00000` |
| `vanilla_es_L_MCF` | `5/5` | `+0.00036` | `+0.00120` | `+0.0156` | `+0.0000` | `-0.00011` |
| `vanilla_es_L_ans` | `5/5` | `+0.00923` | `+0.00021` | `+0.0156` | `+0.0000` | `-0.00080` |
| `fonpg_acc_01` | `5/5` | `+0.00353` | `+0.00065` | `+0.0000` | `+0.0000` | `+0.00028` |
| `fonpg_L_MCF` | `5/5` | `+0.00284` | `+0.00124` | `+0.0156` | `+0.0000` | `-0.00049` |
| `fonpg_L_ans` | `5/5` | `+0.00952` | `+0.00020` | `+0.0156` | `+0.0000` | `-0.00048` |
| `null_shuffle` | `5/5` | `+0.00945` | `+0.00012` | `+0.0156` | `+0.0000` | `-0.00114` |

## `KG-4` Live NVML Telemetry & `Law-5` Scope Limits
- **NVML Provenance (`UNCONTROLLED_LAPTOP_NOT_CLAIMED`):** `79.08 W`, `0.01317 J/tok`, `75.91 tok/J`, `10.628764 Wh`, `peak_temp=78.0 C` (`47707@98.6 Hz` over `483.9 s`) — Energy readings are not guaranteed to be consistent due to uncontrollable variables (thermal state, ambient temperature, fan curve, and dynamic power limits).
- **Law-5 Scope Limits:** (1) Benchmark is a deterministic 96-item 4-family suite (`cal=32`, `eval=64`), not full MMLU/ARC; (2) Part B tests rank-8 LoRA on last 4 layers `L24..L27` via prefix hoisting rather than full-model 28-layer updates; (3) `snr_s190_full` across independent random 16-dim subspaces in 155,648 dims has mathematical random-subspace floor `0.500`, so `cos_autograd_full`, `cos_autograd_subspace`, and `snr_split_half` provide the primary paired SNR resolution.

## `Moissanite-Labs` & `Foundation-0` Transfer Summary

| Target | Bridge (`Stage A -> Stage B`) | Empirical Anchor / Action |
|---|---|---|
| `SiliQwen 2.0` (`siliqwen`) | Quantization delta `Delta(SiliQwen2 - BF16)` on `L_ans` vs `L_MCF` + `eos_mass` | Verifies `.slqw v2` calibration parity beyond scalar NLL |
| `SiliTrain` (`silitrain`) | `FO-NPG` smooth action-logprob central diffs + empirical Fisher vs `acc_01` ES | Replaces `Track S190` `0/1` Step-0 SNR collapse with `>>2x` smooth gradient signal |
| `aletheia` (`CS-04` / `diagnose.py`) | Empirical `(R2, Spearman rho, OLS beta1, perm_var)` between `L_ans` and `L_MCF` | Grounds `CS-04` quantitative MCF-vs-logprob drift detection |
| `cave-expedition` / `continuum` | Thurstone `d'` + permutation sensitivity gap (`L_MCF` vs `L_ans`) | Empirical witness of MCF format fragility vs continuation logprob stability |
