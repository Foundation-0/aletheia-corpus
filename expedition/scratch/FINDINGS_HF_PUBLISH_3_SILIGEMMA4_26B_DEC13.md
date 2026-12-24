# FINDINGS: `HF-PUBLISH-3` (`LPI-61` Option A) — `ahrazzle/SiliGemma-4-26B-A4B-FWHT-PCWSC-DRQ-4bit`

- **Live Public HF Repo:** `https://huggingface.co/ahrazzle/SiliGemma-4-26B-A4B-FWHT-PCWSC-DRQ-4bit` (`commit 24474243fd1eb2ddd12a63d9ebb200091600a528`, `private=false`, `config_model_type=gemma4`, `18/18` files + `100%` Hub LFS SHA-256 verified, Apache-2.0 + `NOTICE_UPSTREAM_LICENSE.txt`).
- **Collection:** Added & verified in `ahrazzle/best-in-class-standard-stack-6b060e6988afd65942cd7768`.
- **Receipt PR:** `https://github.com/Moissanite-Labs/siliquant/pull/174` (11 add-only files, 3-mode `check.sh` + 12/12 mutants + `aletheia audit-check --safety-scan PASS`).
- **Recipe (`Online-FWHT × PC-WSC+DRQ`):** `30` `FwhtAsymInt4Experts` (`3,840` experts, 4b asym `g=128`), `305` `FwhtAsymInt5Linear` attn/vis (5b asym `g=128`), `30` BF16 routers, `90` BF16 dense MLPs, tied `lm_head` (`max_diff=0.0`); `wt_nrem_applied=false`, `rem_applied=false`.
- **SOP-25 Root-Cause Fix (Zero Outlier Swamping):** Keeping online-FWHT activations & dequant scales in FP32 eliminated 7-bit BF16 mantissa swamping on Gemma-4 outlier channels (`WT2 KLD` dropped from `0.068393` in v3 to `0.064847` in v5).
- **Cold Subprocess Verification (`cold_verify_worker_gemma4.py`):**
  - **Footprint:** `14.5902 GiB` resident VRAM (`15.0461 GiB` 64-tok decode peak, `3.29x` smaller than `48.0674 GiB` BF16, `5.10s` cold load, `0` meta tensors).
  - **Disjoint WT2 (`16` passages, `3,498` tokens, `0` cal/eval overlap):** `KLD = 0.064847` (`<= 0.065` gate, `-11.34%` vs unrotated `PC-WSC+DRQ` `0.073144`), `PPL = 58.8972` (BF16 `57.9034`; beats folded FWHT `59.0543`), `top1 = 90.82%`, `router_repl = 0.03828` (`-15.0%` vs Haar null `0.04505`).
  - **Honest Scope Caveat (`Law 4`):** Genuine bit-packed `uint8` + `fp16` scale storage adds `+0.0048` KLD over the unshipped FP32-scale fake-quant folded study (`0.060035`) while beating it on WT2 PPL (`58.8972` vs `59.0543`) and fitting on a single 16 GB GPU.
  - **Tasks & Smoke:** Exact Prompts **`12/12`**, High-Res OCR **`12/12`**, `load_and_infer.py` text (`"888"`) & image (`"QX7492"`) smoke **`RC=0/0`**.
  - **Triton Kernels:** Single-layer parity `MoE_L0=0.0`, `Attn_Q0=0.0`, `Attn_O_K8192=0.003906`, `Vis_K4304=0.0` (all `cos=1.000000`); `8.23 tok/s` decode vs `3.34 tok/s` PyTorch fallback (`2.464x` speedup, `94.0%` of BF16 `8.76 tok/s`).
  - **10 Hz NVML (H200, `unknown_bits=0x0`):** Decode window `151.800 W`, `12.347302 J/tok`, `0.0810 tok/J`, `1.03580 Wh`; full cold-verify `183.596 W`, `3.983897 J/tok`, `0.2510 tok/J`, `8.65391 Wh` (+ verbatim board-only disclaimer).
- **H200 Cloud Spend:** `$3.30` total (`2,375s` across v1a..v5 at `$5.00/h`, strictly under `$4.00` cap; v5 clean end-to-end build+verify+upload = `683s` = `$0.95`).
- **Hygiene:** `WEIGHTS=0` in `[REDACTED_SECRET:unix_home_path]/Projects/expedition/`; `0` local GPU used; staging dir `[REDACTED_SECRET:unix_home_path]/hf-releases/siligemma-4-26b-a4b-fwht-pcwsc-drq-4bit/`.
