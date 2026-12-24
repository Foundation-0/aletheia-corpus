Execute **Track 3 Wave 5 — Dense-Tier 2-Bit PTQ Test: `Shifted E8P16 + FWHT + PC-WSC + Blockwise Cholesky/LDLQ Error Feedback`** on continuous `SmolLM2-360M` via a **live remote Hugging Face GPU Job (`l4x1`, `$0.80/h`, hard timeout `<= 15m` = `$0.20` ceiling, `0` local checkpoints, `0` local LLM RAM!)**, AND sync BOTH Wave 4b (`track3_e8p_hf_live_w4b_receipt.txt`) and Wave 5 results into `Moissanite-Labs/hone#24`!

CONTEXT FROM WAVE 4b (`$0.0304`, `track3_e8p_hf_live_w4b_receipt.txt`):
- On continuous `SmolLM2-360M` WikiText-2 (`8,192` tokens, FP16 PPL = `36.965`), pure RTN `Shifted E8P16 + FWHT + PC-WSC` achieved PPL **`5,406.3`** (`KL 5.002`), beating `Uniform INT2 + FWHT` (`98,695.1`, `18.3×` win), `Rect-E8 + FWHT` (`505,451.3`, `93.5×` win), and `Ternary + FWHT` (`2,902,815.2`, `537×` win) — while native 300-step `E8P16` QAT was cleanly `FALSIFIED` against BitNet Ternary QAT (`715.6` vs `659.6`, `2.5×` slower).
- **Wave 5 Hypothesis (`SOP-25` / `SOP-22b` Braid):** Adding **blockwise Cholesky/LDLQ Hessian error feedback** on top of our damped Hessian $H_a = H + aI$ (`PC-WSC`, where $H = \frac{1}{N} X^\top X$ is measured in the FWHT-rotated input basis on `128` calibration sequences of WikiText-2 train!) should collapse 2-bit `SmolLM2-360M` PTQ from RTN `5,406` down to dense-tier PPL (`< 100` — target `< 55`!) AND beat BOTH `Uniform INT2 + FWHT + PC-WSC + LDLQ` and `Rect-E8 + FWHT + PC-WSC + LDLQ` under an identical calibration set, identical `2.0 bpw` budget, and identical `H_a = H + aI` damping!

STRICT SCIENTIFIC & BUDGET PROTOCOL:
1. Inspect the proven Wave 4b HF Jobs launcher in `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/track3_e8p_hone/` (especially `preview_launch.py` / `corrected_dry_run.txt` / the successful `ahrazzle/6b2121ac382910e4f024c05d` script that ran in `113s` for `$0.025`!) so you reuse the EXACT working `hf jobs run --flavor l4x1 --timeout 15m ... -- <image>` syntax (ZERO `ERROR 126` or NVRTC errors!).
2. **Pre-Flight Local Unit Test FIRST (CPU, synthetic tiny 64x64 linear layers, `< 5s`, `0` LLM download!):**
   - Implement clean, exact **Block-8 LDLQ / GPTQ** (`8`-column blocks matching 8D `E8P16` lattice vectors!!):
     - Given input Hessian $H = \frac{1}{N} X^\top X$ in the FWHT-rotated basis, form $H_a = H + a \cdot \mathrm{diag\_mean}(H) \cdot I$ (`PC-WSC`, test `a = 0.01` vs `a = 0.15` vs `a = 0.0` un-damped!), compute Cholesky/LDL $H_a = L D L^\top$ (or inverse Cholesky $H_a^{-1}$ block-8 GPTQ update: quantize 8-column block $W_{:, b}$ onto `Shifted E8P16` / `INT2` / `Rect-E8` / `Ternary`, propagate residual error $(W_{:, b} - Q_{:, b}) H_{bb}^{-1} H_{b, >b}$ to remaining columns!).
     - Verify on synthetic Gaussian + outlier 64x64 matrices that block-8 LDLQ strictly reduces output reconstruction error $\| (W - Q) X \|_F^2$ by `> 30%` over RTN AND has `0` NaNs / `0` bare `assert`s!
3. **Launch ONE Live HF GPU Job (`l4x1`, `--timeout 15m`, `$0.20` hard ceiling):**
   - Model: `HuggingFaceTB/SmolLM2-360M` (FP16 baseline PPL = `36.965` on WikiText-2 test `8,192` tokens).
   - Calibration: `128` WikiText-2 train sequences (`seq_len = 512` or `1024`) — strictly disjoint from WikiText-2 test!
   - **Matched Arms (all at ~2.0 bpw, identical calibration + FWHT rotation, real NVML energy metering):**
     1. `FP16` reference
     2. `Uniform INT2 + FWHT + PC-WSC (a=0.01) + Block-8 LDLQ`
     3. `Ternary + FWHT + PC-WSC (a=0.01) + Block-8 LDLQ`
     4. `Rect-E8 + FWHT + PC-WSC (a=0.01) + Block-8 LDLQ`
     5. **`Shifted E8P16 + FWHT + PC-WSC (a=0.01) + Block-8 LDLQ`** (our `2 KiB` LUT!)
     6. **`Shifted E8P16 + FWHT + PC-WSC (a=0.15) + Block-8 LDLQ`** (ablation of `PC-WSC` damping!)
     7. `Shifted E8P16 + FWHT + LDLQ (a=0 / tiny 1e-6)` (ablation proving whether `PC-WSC` prevents Hessian cliff blowup!)
   - Report exact WikiText-2 test PPL, `KL(FP16 || arm)` nats, top-1 token agreement out of `8,192`, quantization wall-clock time, real NVML metered Wh/power, and honest PASS/PARTIAL/FALSIFIED kill-gate verdict!
   - **KILL GATE:**
     - `STRONG PASS`: `Shifted E8P16 + FWHT + PC-WSC + Block-8 LDLQ` achieves PPL `< 60` AND beats BOTH `INT2 + LDLQ` and `Rect-E8 + LDLQ` on PPL and KL!
     - `PARTIAL`: beats `INT2 + LDLQ` and `Rect-E8 + LDLQ` cleanly (or `< 100` PPL) but fails dense-tier `< 60`.
     - `FALSIFIED`: loses to `INT2 + LDLQ` or `Rect-E8 + LDLQ` under matched block-8 LDLQ.
4. **Sync Results to `Moissanite-Labs/hone#24`:**
   - Update the Wave 4b + Wave 5 benchmark tables and honest PTQ-vs-QAT split findings in `Moissanite-Labs/hone` branch `feat/shifted-e8p-and-woodbury-readout` (PR `#24`), run `aletheia audit-check`, commit & push cleanly (ZERO model checkpoints, `WEIGHTS=0`, `0` host paths, `0` internal IDs, `apros` prose)!
5. Write a compact (`<= 18` lines) receipt to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/track3_w5_ldlq_hf_receipt.txt` with HF Job ID, elapsed GPU seconds, estimated USD cost, full arm table (PPL / KL / top-1), NVML energy, verdict, and `hone#24` commit SHA!
