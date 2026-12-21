You are running **Wave 1B-2 (Paper 2 x Paper 3 Braided Surgical Quantization + Non-Pad Long-Horizon DSSC)** on the real open-weight masked diffusion LLM `dllm-hub/Qwen3-0.6B-diffusion-mdlm-v0.1` (rev `c8d24a3f4adaeef46881b450e1bf7d1005203bd7`, already cached locally and partially analyzed in `[REDACTED_SECRET:unix_home_path]/hf-releases/diffusion/qwen3-0.6b-dssc-exp/`).

### Scientific Context (SOP-25 Surprise Inversion + SOP-22b Braiding)
Wave 1B (`[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi206_ml_campaign/REPORT_W21_HF_WAVE1B_QWEN3_DLLM.md`) discovered three striking phenomena on `Qwen3-0.6B-diffusion`:
1. **DSSC (A2) ran `2.03x` faster than Stock MDLM at cap=16 (`7.50` vs `16.00` NFE, `3.147s` vs `6.386s`) and `3.40x` faster at cap=32 (`9.50` vs `32.00` NFE) with LOWER Teacher NLL (`0.1341` vs `0.1537`; `0.1118` vs `0.3353`)**, BUT 241/384 generated slots were `<pad>` on 32-token blocks and 8/9 keyed tasks saturated Random-16 (`KG-DLLM-2` failed).
2. **Damped DSSC (A3) reduced proposal flips (`205 -> 178`) YET worsened Teacher NLL (`0.1341 -> 0.2209`)** and dropped tokens (`"pens pens"`). Hypothesis: in absorbing-mask MDLM, committing tokens discontinuously sharpens the conditioning context $x_t$; blending stale logits from step $t-1$ across a context jump smears sharp logits!
3. **Naive diagonal group-32 INT4 failed `KG-DLLM-3` (KL `.035/.131/.110`, Tokyo KL `2.986`, Mars -> Jupiter, `"lighthouseighthouse"`), WHILE revealing the EXACT Paper 2 signature inside this diffusion transformer**: final SwiGLU top-1% channels held **`88.68%`** of energy (`302x` max/median RMS) and median final RMSNorm radial/tangent gain was **`2.27e-9`**!

### Strict Preregistered Experiment Plan (Zero P-Hacking, Honest Kill Gates)
Work strictly in `[REDACTED_SECRET:unix_home_path]/hf-releases/diffusion/qwen3-0.6b-braid-exp/` (keep `WEIGHTS=0` in `[REDACTED_SECRET:unix_home_path]/Projects/expedition/`!). Use `$HOME/.venvs/aletheia-gpu/bin/python3 -I -B` with `CUDA_VISIBLE_DEVICES=""` and `OMP_NUM_THREADS=4` (`MKL_NUM_THREADS=4`).

#### Part 1: Layer-by-Layer Paper 2 Tomography + Braided Surgical Quantization (`Q4-VB` & `Q4-PCWSC` vs Matched Random Null)
1. **Profile all 28 layers** of `Qwen3-0.6B-diffusion` on the 2 disjoint calibration chats (from Wave 1B, or 4 calibration chats disjoint from the held-out eval suite):
   - For every layer $\ell \in \{0..27\}$, record SwiGLU `down_proj` input `top-1%` energy share, `max/median` channel RMS, and single-layer Q4 KL perturbation $\Delta \mathrm{KL}_\ell$ (quantizing ONLY layer $\ell$ to group-32 INT4 while keeping all other layers FP32).
   - Check if this diffusion transformer exhibits the exact same concentrated late-layer / Value-Brake sensitivity spike found in autoregressive transformers (Paper 2)!
2. **Build and evaluate 4 matched quantization arms** on the EXACT Wave 1B 12-chat paired-KL suite (including Tokyo at mask rates `0.2, 0.5, 0.8` — NO post-hoc exclusions!) PLUS the Part 2 long-horizon suite:
   - **`Q4-Base`**: Naive group-32 INT4 all transformer linears + group-128 INT8 tied embed/head (reproduce Wave 1B baseline).
   - **`Q4-VB` (Paper 2 Surgical Protection)**: Keep the top-$k$ sensitivity/outlier layers identified ONLY on calibration chats (choose $k$ such that stored checkpoint remains `<= 535 MB`, i.e., `>= 2.8x` smaller than `1,503 MB` BF16 — e.g., $k=4$ or $k=6$ layers at INT8, or targeted `down_proj` + `v_proj`/`o_proj` at INT8/FP16!) plus optional lightweight exact Walsh-Hadamard rotation on high-kurtosis `down_proj` input channels if beneficial. Selection MUST use calibration chats ONLY (zero test leakage!).
   - **`Q4-PCWSC` (PC-WSC Ridge-Conditioned Hessian GPTQ + Paper 2 Surgical Protection)**: Apply exact damped Hessian error-feedback (`H_a = (H + a * mean(diag(H)) * I) / (1 + a)` with `a = 0.15`, Cholesky GPTQ column-group quantization, calibrated strictly on the calibration chats) on the Q4 layers combined with `Q4-VB` protection on the outlier/value-brake layers!
   - **`Q4-RandProt` (Byte-Matched Random Null)**: Protect the EXACT SAME byte budget (same $k$ layers / exact same stored bytes) selected by a seeded random permutation of non-outlier middle layers!
3. **Real Runtime Efficiency Check:** Do NOT merely expand Q4 back to FP32 if avoidable; measure BOTH (a) actual on-disk `.safetensors` size, (b) peak RSS, and (c) whether a real packed runtime (e.g., `torch.ao.quantization` / int8 dynamic / packed int4 custom CPU matmul or `q4` linear kernel) achieves real memory and wall-clock savings vs BF16/FP32. Report honestly what runs fastest on CPU.
4. **Kill Gate `KG-BRAID-1`:**
   - Stored payload `>= 2.8x` smaller than `1,503 MB` BF16 (`<= 535 MB`),
   - Mean `KL(FP || Q)` `< 0.030` at ALL three mask rates (`0.2, 0.5, 0.8`) INCLUDING Tokyo,
   - Strictly beat byte-matched `Q4-RandProt` null by `>= 2.0x` lower mean KL at mask rates `0.5` and `0.8`,
   - Zero Mars->Jupiter / `"lighthouseighthouse"` regressions on the 12-chat suite, and Teacher NLL degradation `<= +0.05` nats vs FP32!

#### Part 2: Non-Padded Long-Horizon DSSC + Context-Gated Damping (Eliminating the Pad Confound)
1. Construct a **10-prompt held-out long-horizon suite** (64 generated tokens per prompt, designed so valid answers fill `>= 48` of 64 slots -> `< 25%` `<pad>` tokens!):
   - 4 executable Python coding tasks (verify by actually executing generated functions in a fresh isolated subprocess on hidden unit tests — real pass/fail!),
   - 3 multi-step arithmetic / algorithmic reasoning prompts with exact numerical final targets,
   - 3 multi-sentence factual/technical explanations (scored via FP Teacher NLL + exact required key facts + non-repetition/distinct-2 metric).
2. Compare 4 arms at `cap = 32` and `cap = 16` (plus `A0` at `64` as gold reference if time allows):
   - **`A0` (Stock MDLM)**: top-probability unmasking, fixed budget `cap`.
   - **`A1` (Random Null)**: seeded random unmasking, fixed budget `cap`.
   - **`A2` (DSSC)**: parallel margin-hysteresis latch, stop when all 64 slots resolved.
   - **`A2-CG` (Context-Gated DSSC)**: SOP-25 fix for A3 — apply logit EMA ONLY on consecutive cycles where zero new tokens committed (no conditioning jump), and **reset EMA buffer whenever >=1 token commits**!
   - Also run the **best passing quantized arm** (`Q4-VB` or `Q4-PCWSC`) combined with `A2` (and `A2-CG` if better)!
3. Measure exact pad fraction (`pad_slots / total_slots`), realized NFE, wall-clock seconds/prompt, FP Teacher NLL, executable Python pass rate (`/4`), exact arithmetic score (`/3`), factual/distinct-2 score, and token flip counts.
4. **Kill Gate `KG-BRAID-2`:**
   - Mean pad fraction `< 0.25` (confirming pad confound is eliminated!),
   - `A2` (or `A2-CG`) achieves `>= 1.50x` wall-clock speedup over Stock `A0` at `cap = 32` with Teacher NLL `<= A0 + 0.05`,
   - Strictly beats Random `A1` on executable Python + exact arithmetic combined score!

#### Part 3: Release Staging Decision (DO NOT Push to HF Yet!)
- If `KG-BRAID-1` AND `KG-BRAID-2` PASS: stage a clean, self-contained candidate bundle in `[REDACTED_SECRET:unix_home_path]/hf-releases/diffusion/Qwen3-0.6B-diffusion-dssc-q4-mlabs/` (weights `.safetensors`, `config.json`, standalone `dssc_infer.py` inference CLI, `NOTICE_UPSTREAM_LICENSE.txt` with Apache-2.0 text & upstream link, `SHA256SUMS`, raw receipts), WITHOUT running `hf upload` yet!
- If any gate FAILS: report honestly, do NOT stage a release, and include a concise SOP-27 root-cause diagnosis of why.
- Verify scripts with R4 parity (`-I -B`, `-I -O -B`, `-I -B -W error`, `0` bare `assert`s) and write `SHA256SUMS`.

Write a crisp, numbers-first report (`<= 65` lines, zero em dashes!) to:
`[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi206_ml_campaign/REPORT_W21_HF_WAVE1B2_BRAID_QWEN3.md`
with exact tables, layer-sensitivity profile findings, `KG-BRAID-1` & `KG-BRAID-2` verdicts, staging status, and R4/SHA-256 receipts.
