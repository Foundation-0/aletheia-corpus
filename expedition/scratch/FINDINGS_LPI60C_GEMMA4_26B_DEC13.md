# FINDINGS — EXP-LPI60C: Gemma-4-26B-A4B-it MoE (USWS + FWHT x PC-WSC+DRQ + REM)

- **Model & Rev:** `google/gemma-4-26B-A4B-it@4d7ae4984b7d` (`25.81B`, `48.067 GiB` BF16, `30` layers x `128` experts `top-8`).
- **Cloud Spend:** **`$8.216 / $8.50` cap** (Option A approved; `$0` extra; `v1=$0, v2=$0.030, v3=$0.550, v4=$1.597, v5=$3.604, v5b=$0, v5b-h200=$2.435`).
- **Shipped PR:** `https://github.com/Moissanite-Labs/siliquant/pull/172` (`commit c46bbf9`, add-only `studies/gemma4-26b-a4b-usws-rem-pcwsc/`, **12/12 CI GREEN**, `14/14` mutants killed, `aletheia audit-check PASS`).
- **Integrity & NVML:** `post_g2_zero_drift_verified=True` (`weights_sha256=67f53c92b4d08433...`); `10 Hz` board-only NVML sealed across `G0` (`5,348`), `G1` (`5,953`), `G2` (`9,342`); prereg `018113cf...` (`6/6 SHA256SUMS OK`).

## Preregistered Verdicts (15 Gates: 6 VERIFIED, 1 PARTIAL, 4 FALSIFIED, 4 DEFERRED)
- **VERIFIED (`G0`, `G1a`, `G1b`):** `G0b` chat-template parity `100%`; mean pairwise co-activation hits exact `7/2032` (`err=4.337e-19`); USWS Schur coupling lowers Fiedler in `30/30` binary (`0.83687->0.69812`) & `29/30` weighted (`0.8371->0.66645`, null `0.61818`).
- **VERIFIED (`G2b_fwht_4b_pcwsc_drq` — FLAGSHIP WINNER):** `14.752 GiB` (`3.26x`, `4.910/4.584 bpw`), **`KLD=0.060035`** (`-17.9222%` vs unrotated DRQ `0.073144`, `-7.236%` vs Haar null `0.064718`, `-5.1984%` vs `16.828 GiB` BF16-attn 4b RTN `0.063327`), `PPL=59.0543`, lowest `rtr_repl=0.03776`, `OCR=12/12`, `Prompts=12/12`, `DreamAmp=0.547811`, `AdvAmp=6.174872`.
- **PARTIAL (`G2b_fwht_3b_transfer`):** `14.169 GiB`, `KLD=0.201066` (`-5.86%` vs unrotated 3b DRQ `0.213586`, `-15.05%` vs 3b RTN `0.236694`), `PPL=58.7434`, `rtr_repl=0.05755`, `Prompts=12/12`.
- **VERIFIED (`G2c_rem_overdose_cliff`) / FALSIFIED (`G2c_rem_transfer_and_nulls`):** BF16 `REM(2.0)` overdose cliff `19.2408x` (`0.028306->0.544630`). $H$-orth rank-64 `REM` beats raw null (`0.089939` vs `0.112182`), trims `DreamAmp` (`-4.82%`), & pulls 4b FWHT PPL to `57.4854 < BF16 57.6479`, but raises 4b `AdvAmp` (`6.174872->8.086868`) & `KLD` (`0.060035->0.062373`).
- **FALSIFIED (`G2_bf16_fwht_zero_drift`, `G2a_4b_baseline`, `G2d_3b_rtn_wt_nrem`):** FP32 FWHT `1.2e-07` yet BF16 mantissa flips `1.641%` router ties (`KLD=0.006018>0.001`); unrotated 4b DRQ lags 4b RTN until FWHT added; 3b RTN `WT-NREM` `KLD=0.494990` (`+109.1266%` worse than RTN `0.236694`) exposes PPL-only softening trap (`58.87->51.44`, `torpor_freeze=46.74`).
- **DEFERRED (`G3a`, `G3b`, `G3c`, `G3_zero_drift`):** Budget/wall-capped inside `G3_D0_undefended` after verified disjoint calibration (`theta_high=3.634, theta_low=1.999, dwell=2, tau=178.47`), 24-step `V_ctrl` (`97,795`p, `clean_kl=0.0134, adv_kl=0.0057`), & static probes (`HF_KL=27.938, Phase_KL=22.875`).

## HF-PUBLISH-3 Go/No-Go Recipe & LPI-61 SiliGemma Lineage Compounding
- **VERDICT: GO** for **`ahrazzle/SiliGemma-4-26B-A4B-FWHT-PCWSC-DRQ-4bit`** (saved `$3.15` goes directly to export/upload).
- **Exact Recipe:** Blockwise `FWHT` x `PC-WSC+DRQ` (`a_rel=0.15, alpha=0.30, g=128`): 4-bit routed experts (`128`x`30`L) + 5-bit attention/vision + BF16 routers/dense-MLP/embed -> **`14.752 GiB`** (`3.26x`, fits single 16–24 GiB GPU).
- **Mandatory Exclusions (`P1c` + `G2c`):** **NO** pre-quant `WT-NREM` (double-counts `(H+aI)^{-1}` & fails at 3b RTN); **NO** default baked `REM` (keep optional runtime/safety adapter only; never bake into default 4b weights due to `+31%` `AdvAmp` lift).
- **LPI-61 Ancestry Compounding:** Extends existing `ahrazzle/SiliGemma-*` lineage (`SiliGemma-4-E2B-FormA/B`, `SiliGemma-4-E4B-E8Y-PCWSC-C2-4.5bpw`, `siligemma4-31b-v2` `.slqw v5`, `gemma-4-31b-it-orthtriad-lora`) into sparse 128-expert MoE by uniting `PC-WSC+DRQ` + online/blockwise `FWHT` (and optional future `Schmitt-C3b` runtime guard once `G3` completes) rather than shipping a stock standalone export.
- **Sealed Receipts Mirror:** `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi60c_gemma4_26b_receipts/` + `Moissanite-Labs/siliquant#172` (`studies/gemma4-26b-a4b-usws-rem-pcwsc/receipts/`).
