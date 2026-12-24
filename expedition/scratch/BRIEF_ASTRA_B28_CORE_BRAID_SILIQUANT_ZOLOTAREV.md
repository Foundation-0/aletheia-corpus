VALUE_GATE_CATEGORY: PRODUCTION_SYSTEM
TANGIBLE_DELIVERABLE: End-to-end unified sub-4-bit weight + 2-bit KV-cache CPU inference and calibration engine (siliquant/braid/) fusing PC-WSC-W (Q4_K/Q4_0), Zolotarev Z10 symmetric H_a^{-1/2} whitening, k_bias-centered Hadamard-64, and Good-Thomas H_3^House x Thorp-64 (GT-Thorp-192) cross-head zero-workspace butterfly in strict C11 + exact-Q/Python, benchmarked live on 30-layer HuggingFaceTB/SmolLM2-135M with full joint Weight x KV destructive-interference factorial and CI green
WHY_FRONTIER_ULTRA: Combines four independent breakthroughs (PC-WSC-W beating llama.cpp+imatrix by -20.9% KL, Zolotarev Z10 3.15x/1.51x faster symmetric H_a^{-1/2} whitening, k_bias-centered 2-bit KV cutting KL -78.1%, and OpenAI's Good-Thomas x Thorp-64 zero-workspace butterfly across non-dyadic 3x64=192 GQA KV channels) while resolving three nontrivial real-system interference walls: (1) symmetric H_a^{-1/2} vs triangular reverse-Cholesky R^{-1} operator separation, (2) FP32 vs quantized-weight k_bias drift under simultaneous 4-bit weight + 2-bit KV compression, and (3) inter-head RMS imbalance under 3-head orthogonal mixing on a live LLM within <1.3 GiB CPU RAM
ANTI_ROTE_CONFIRMATION: Zero rote Lean codification, zero standalone textbook certificate repos, and zero re-verification of upstream mathematical proofs (treat OpenAI's Sep 25/26 theorems and Zolotarev 1877 elliptic construction as verified bedrock); 100% live SmolLM2-135M systems engineering, strict C11 kernels, matched-byte/bpe joint weight+KV benchmarking, and honest WIN/OBSTRUCTION falsification

# Astra Ultra Build — Core Braid: Unified `PC-WSC-W` + `Zolotarev Z10` + `Centered Hadamard / GT-Thorp-192` Joint Sub-4-Bit Weight & 2-Bit KV Engine on Live `SmolLM2-135M` (`Moissanite-Labs/siliquant`)

## Hard Constraints & Isolation
- **Clean Isolated Worktree (Zero Collision with Active Builds):** Create a fresh git worktree `[REDACTED_SECRET:unix_home_path]/Projects/siliquant-b28-braid` on new branch `feat/core-braid-zolotarev-joint-kv` cleanly branched off `origin/feat/gguf-pcwsc-bridge` (`1670cef91071e547660f021a45b0669437ee4e1f`, open PR `#153`):
  ```sh
  git -C [REDACTED_SECRET:unix_home_path]/Projects/siliquant fetch origin
  git -C [REDACTED_SECRET:unix_home_path]/Projects/siliquant worktree add -b feat/core-braid-zolotarev-joint-kv [REDACTED_SECRET:unix_home_path]/Projects/siliquant-b28-braid origin/feat/gguf-pcwsc-bridge
  ```
  - **NEVER** modify `[REDACTED_SECRET:unix_home_path]/Projects/siliquant` (`feat/sq4-e8y-fused-linear`), `[REDACTED_SECRET:unix_home_path]/Projects/siliquant-gguf` (`feat/gguf-pcwsc-bridge`), `[REDACTED_SECRET:unix_home_path]/Projects/pc-wsc-rope-dpcm` (active `pc-wsc#12`), or `[REDACTED_SECRET:unix_home_path]/Projects/hist0ria-wave2` (`hist0ria#6`).
  - Keep all new files strictly self-contained under `siliquant/braid/`, `harness/bench_braid_joint.py`, `tests/test_braid_joint.py`, `docs/core_braid.md`, and `.github/workflows/core-braid.yml`.
- **Read-Only Reference Sources (DO NOT EDIT):**
  - `siliquant` `PC-WSC-W` baseline: `[REDACTED_SECRET:unix_home_path]/Projects/siliquant-gguf/siliquant/gguf/{q4k.c,q4k.py,calibrate.c,calibrate.py}` & `docs/gguf.md` (beats `llama.cpp+imatrix` on all 210 projections at `91,726,208 B`: `PPL 13.209830 / KL 0.093099` vs `13.557780 / 0.117733`, `-20.9%` KL; `0-pass`: `13.189927 / 0.097478`).
  - `hist0ria` Zolotarev `Z10` reference: `[REDACTED_SECRET:unix_home_path]/Projects/hist0ria-wave2/benchmarks_wave3/{zolotarev.h,matrix.c,matrix.md}` (`1.116 ms` at $n=128,\kappa=10^4,\varepsilon=10^{-3}$ vs `3.518 ms` NS, `1.599 ms` Polar Express, `1.687 ms` `eigh`).
  - `pc-wsc` Centered Hadamard / KIVI KV reference: `[REDACTED_SECRET:unix_home_path]/Projects/pc-wsc-rope-dpcm/studies/rope_dpcm/{codec.py,smollm.py,smollm_cache.py,evaluate_smollm.py}` (`k_bias` removes `79.89%` static pre-RoPE key energy; 2-bit joint KV at `2.3671875 bpe`: `Centered Hadamard` `PPL 18.74412 / KL 0.1310735` vs raw `Hadamard` `31.17955 / 0.5987752` [`-78.1%` KL], `Centered KIVI` `19.13299 / 0.1265594`, stock `KIVI` `19.54130 / 0.1574523`, FP32 `16.48533 / 0.0`).
  - OpenAI portal preprints (READ-ONLY — zero proof re-verification):
    - `[REDACTED_SECRET:unix_home_path]/Projects/portal-openai-math/preprints/Finite-tensor-savings-and-exact-Fourier-circuits-September-25-2026/build/sections/03-fourier-transfer.tex` (`fft:dirty-layers`, `fft:toeplitz-layers`)
    - `[REDACTED_SECRET:unix_home_path]/Projects/portal-openai-math/preprints/Signed-tensor-densities-and-diagram-budgets-for-coordinate-sweeps-September-26-2026/build/sections/{00-introduction,03-spin}.tex` (`ten:spin:main`, `cor:spin-full-deck`, `cor:decision-forest`)
- **Hardware, Memory & Hygiene:**
  - CPU-only (`CUDA_VISIBLE_DEVICES=""` ALWAYS; local RTX 3080 has hardware fault — NEVER touch CUDA).
  - `PYTHONDONTWRITEBYTECODE=1`, `OPENBLAS_NUM_THREADS=1`, `OMP_NUM_THREADS=2`, `MKL_NUM_THREADS=2`.
  - Peak RSS strictly **`< 1.3 GiB`** (use `[REDACTED_SECRET:unix_home_path]/.venvs/aletheia-gpu/bin/python3 -I -B`).
  - **Zero Weights in Git (`WEIGHTS=0`):** Stage pinned `HuggingFaceTB/SmolLM2-135M` (`rev=93efa2f097d58c2a74874c7e644dbc9b0cee75a2`) and Gutenberg texts (`pg84.txt`, `pg11.txt`, matching `docs/gguf.md` SHA-256s) strictly inside `/tmp/siliquant_b28_work/` and **delete `/tmp/siliquant_b28_work/` completely** before finishing. Never commit `.safetensors`, `.gguf`, `.bin`, or `.so`.
  - `0` secrets, `0` `/home/<user>` paths, `0` bare `assert`s in production/oracle code (`-O` safe), `0` internal tracking IDs (`LPI-*`, `B28`, `B18`, `SOP-*`, `CS-*`, `Track S*`, `AUDIT-*`) in committed repo files or PR text. Use crisp, direct technical prose.

## Core Scientific & Engineering Deliverables (`siliquant/braid/`)

### Module 1 — C11 Zolotarev `Z10` Symmetric Whitening ($H_a^{-1/2}$ & $H_a^{1/2}$) & Operator-Role Separation on Real `SmolLM2-135M` Hessians
1. **Portable Strict-C11 Zolotarev `Z10` Kernel (`siliquant/braid/zolotarev_white.c`, `.h`):**
   - Implement the exact Jacobi-elliptic AGM pole/residue generator (`c_i = \ell^2 \mathrm{sn}^2(u_i)/\mathrm{cn}^2(u_i)`, $r=5$ for `Z10`, plus `Z4/Z6/Z8/Z10`) and 2-step coupled symmetric iteration $Y_0 = H_a/\lambda_{\max}$, $Z_0 = I$, $D_k = h_k(Z_k Y_k)$, $Z_{k+1} = D_k Z_k$, $Y_{k+1} = Y_k D_k$ converging to $Z \approx H_a^{-1/2}$ (and $Y \approx H_a^{1/2}$!), with **BOTH**:
     - Pure self-contained C11 shifted Cholesky solver (`dpotrf`+`dpotri` equivalent, zero external LAPACK requirement for standalone builds), AND
     - Optional BLAS/LAPACK backend (`-DUSE_LAPACK` when OpenBLAS/LAPACKE is linked) so timing comparisons against LAPACK `eigh` (`dsyevd`), Newton–Schulz (`NS`), and Polar Express (`PE`) are apples-to-apples!
   - **Exact-$\mathbb{Q}$ Oracle (`siliquant/braid/exact_oracles.py`):** Zero-shared-code `fractions.Fraction` verification of the degree-2 Zolotarev rational identity $\frac{10}{9}\frac{x}{x^2+1/4}$ taking exact extrema $\{8/9, 10/9, 8/9\}$ at $\{1/4, 1/2, 1\}$ and exact symmetry/positivity checks of $Z H_a Z \approx I$.
2. **Critical Destructive-Interference Separation Audit (`Z10` Symmetric $H_a^{-1/2}$ vs Triangular Reverse-Cholesky `sq_factor_n`):**
   - Extract real layerwise activation Gram blocks $H_a = H + a\frac{\mathrm{tr}(H)}{K}I$ directly from `SmolLM2-135M` (`512` *Frankenstein* tokens, `ridge` $a \in \{0.05, 0.15\}$, covering actual model block sizes $n \in \{32, 64, 192, 256\}$ and measured $\kappa \in [550, 73089]$!).
   - Benchmark **TWO distinct questions honestly** (zero conflation!):
     - **(A) Symmetric Whitening $H_a^{-1/2}$ Latency & Accuracy:** Compare `Z10` (and `Z6/Z8`) vs `LAPACK eigh`, `Newton-Schulz`, and `Polar Express` at tolerances $\varepsilon \in \{10^{-2}, 10^{-3}, 10^{-6}\}$ across all real `SmolLM2-135M` blocks ($n \in \{64, 192, 256\}$). Verify `Z10` relative Frobenius error vs `eigh` $\le 10^{-3}$ and report exact speedup ratios.
     - **(B) Calibration Integration — Symmetric Whitening vs Triangular Cholesky (`sq_factor_n`):** Explicitly test (i) wall-time of triangular `sq_factor_n` (`1` reverse Cholesky + triangular inverse, $O(n^3/3)$) vs `Z10` (`5` shifted Cholesky inverses/step) — **never falsely claim `Z10` beats 1-shot triangular Cholesky for sequential GPTQ feedback if it does not!** — AND (ii) test whether **symmetric `Z10`-whitened rotation / pre-conditioning** ($W \mapsto W H_a^{1/2} Q$, where symmetric $H_a^{1/2}, H_a^{-1/2}$ IS mathematically required so $H_a$-metric error becomes isotropic Frobenius error $\|(\widehat{W}-W)H_a^{1/2}\|_F^2 = \mathrm{tr}(E H_a E^\top)$!) or **symmetric `Z10` cross-head KV covariance whitening** ($192 \times 192$ centered key/value Gram!) improves quality or calibration speed over `eigh`!

### Module 2 — Exact-Width Zero-Workspace `GT-Thorp-192` ($H_3^{\mathrm{House}} \otimes T_{64}$) & `Centered Hadamard` 2-Bit KV Engine
1. **Exact Rational Involutive 3-Head Mixer $H_3^{\mathrm{House}}$ & Reversible `Thorp-64` Butterfly (`siliquant/braid/gt_thorp192.c`, `.h`):**
   - On `SmolLM2-135M`, every layer has `KV_HEADS = 3`, `DIM = 64` $\implies$ non-power-of-two **`192 = 3 × 64`** KV width per token. Single-head `FWHT_64` leaves inter-head outlier imbalance untouched.
   - Implement **zero-workspace in-place C11** orthogonal transform $U_{192} = (H_3^{\mathrm{House}} \otimes T_{64})$ (and $H_3^{\mathrm{House}} \otimes \mathrm{FWHT}_{64}$ ablation):
     - **Cross-head Good–Thomas factor:** $H_3^{\mathrm{House}} = I_3 - \frac{2}{3}\mathbf{1}\mathbf{1}^\top = \frac{1}{3}\begin{pmatrix}1&-2&-2\\-2&1&-2\\-2&-2&1\end{pmatrix}$ — exact rational (`1/3`, `-2/3`), zero square roots, symmetric, involutive ($H_3^2 = I_3$), strictly minimal worst-case coherence $\max_{i,j}|(H_3)_{ij}| = 2/3 \approx 0.6667$ (strictly tighter than 3-point DCT-II `0.8165` and DHT-3 `0.7887`!), applied across the 3 KV heads in-place (`s = (2/3)*(h0+h1+h2); h_i = h_i - s` — only 3 adds + 1 mul + 3 subs per coordinate!).
     - **Intra-head `Thorp-64` sweep (`cor:spin-full-deck`, `fft:dirty-layers`):** $L \in \{1, 2\}$ deterministic seeded signed-butterfly sweeps of $6 = \log_2 64$ reversible pair-layers $(x_a, x_b) \mapsto \frac{1}{\sqrt{2}}(s_a x_a + s_b x_b, s_a x_a - s_b x_b)$ with Thorp card-shuffle pair matching per layer, requiring **0 bytes extra workspace** and exact in-place inverse (plus comparison against `FWHT_64` with fixed sign vector `seed=71`).
   - **Exact-$\mathbb{Q}$ Oracle Check:** Verify in `fractions.Fraction` that $(H_3^{\mathrm{House}})^2 = I_3$ exactly (`0/1` residual), verify `U_192^T U_192 = I_192` to `< 1e-14` (FP64) / `< 1e-6` (FP32) in C11, and benchmark C11 throughput (ns/token, GB/s) vs `FWHT_64`.
2. **Inter-Head Imbalance Guard (`SOP-22b` Destructive-Interference Check):**
   - Measure per-head pre-RoPE centered key RMS across all `30` layers (`90` heads) of `SmolLM2-135M`.
   - Test **BOTH** (i) raw `Centered GT-Thorp-192` and (ii) **RMS-Balanced `Centered GT-Thorp-192`** (normalizing each of the 3 KV heads by its static calibration RMS scalar $\sigma_{l,h}$ before $H_3^{\mathrm{House}} \otimes T_{64}$ and rescaling on decode — charging the `3 × 16 = 48` bits per layer/prompt honestly in the sealed bpe budget!) so a high-variance head cannot smear noise into quieter sibling heads!
   - Also account for **exact sealed bpe** (`<= 2.3671875 bpe` at 2-bit, matching `pc-wsc#12`'s `64×64` record accounting including every scale, zero-point, Q8 anchor, per-head `k_bias` mean, and any per-head RMS scale — ZERO hidden bits!).

### Module 3 — End-to-End Live `SmolLM2-135M` Joint Weight + KV Destructive-Interference Benchmark (`harness/bench_braid_joint.py`)
1. **Exact Unified CPU Evaluation Harness (Zero Weights Committed, `< 1.3 GiB` RSS):**
   - Load `SmolLM2-135M` (`rev=93efa2f097d58c2a74874c7e644dbc9b0cee75a2`) one layer at a time in FP32 from `/tmp/siliquant_b28_work/` (streaming pattern from `siliquant/gguf/calibrate.py` and `pc-wsc/studies/rope_dpcm/smollm.py`).
   - Quantize ALL `210` projections (`30 Q4_K` down + `180 Q4_0` attn/gate/up, exact matched `91,726,208 B` tensor mix from `siliquant#153`) using:
     - **(W0)** `FP32` unquantized reference weights,
     - **(W1)** `Mixed RTN` (`Q4_K`/`Q4_0` uncalibrated),
     - **(W2)** `Mixed PC-WSC-W` (`Q4_K`/`Q4_0`, `ridge=0.15`, `passes=0` and `passes=1` calibrated on `512` *Frankenstein* tokens — verifying byte-exact decode parity with `siliquant/gguf/q4k.py`!).
   - Simultaneously apply **2-bit KV cache quantization** (`<= 2.3671875` sealed bpe, `block=64`, keeping active 64-token window unquantized identically across all arms, over held-out *Alice's Adventures in Wonderland* `2 × 1,024 = 2,048` scored predictions) across:
     - **(KV0)** `FP32` unquantized KV,
     - **(KV1)** `Stock KIVI` (2-bit),
     - **(KV2)** `Centered KIVI` (2-bit, `k_bias` subtracted via exact RoPE linearity),
     - **(KV3)** `Centered Hadamard-64` (2-bit),
     - **(KV4)** `Centered GT-Thorp-192` raw (2-bit, $H_3^{\mathrm{House}} \otimes T_{64}$ and $H_3^{\mathrm{House}} \otimes \mathrm{FWHT}_{64}$),
     - **(KV5)** `Centered GT-Thorp-192` RMS-balanced (2-bit, plus optional `Z10` $192\times 192$ whitened KV ablation if calibration overhead fits sealed bpe!).
2. **Mandatory `k_bias` Re-Calibration Ablation & Interference Ratio $\eta_{\mathrm{int}}$:**
   - On `W2 (PC-WSC-W)` weights, measure the exact drift $\|\bar{k}_h^{(W2)} - \bar{k}_h^{(\mathrm{FP32})}\|_2 / \|\bar{k}_h^{(\mathrm{FP32})}\|_2$ across all `90` heads, and test **BOTH** FP32-calibrated `k_bias` AND quantized-model-calibrated `k_bias` (`W2`-pass `k_bias`) to detect metric-shift interference!
   - For every `(Weight, KV)` pair, report **Held-Out PPL**, **Forward KL vs `(FP32 W, FP32 KV)` in nats (FP64)**, **Top-1 Agreement (%)**, **Mean Layerwise Attention Relative L2 Error**, **Effective Weight bpw & Sealed KV bpe**, and the **Destructive-Interference Ratio**:
     $$\eta_{\mathrm{int}}(W_Q, KV_Q) = \frac{\mathrm{KL}(W_Q, KV_Q)}{\mathrm{KL}(W_Q, KV_{\mathrm{FP32}}) + \mathrm{KL}(W_{\mathrm{FP32}}, KV_Q)}$$
     ($\eta_{\mathrm{int}} \le 1.05$: clean constructive/additive compounding; $\eta_{\mathrm{int}} > 1.25$: genuine destructive interference flagged honestly!).

## Falsifiable Kill Gates & Honest Reporting Rules
1. **`KG-1` (`Z10` Whitening Honesty Gate):** On real `SmolLM2-135M` layer Hessians ($n \in \{64, 192, 256\}$), C11 `Z10` achieves rel-Frob error $\le 10^{-3}$ vs `eigh`. Declare `WIN` on symmetric $H_a^{-1/2}$ ONLY if `Z10` beats BOTH `eigh` (`>=1.15×`) and `NS` (`>=2.0×`) at $n \in \{128, 192, 256\}$; explicitly report triangular `sq_factor_n` vs symmetric `Z10` wall-time honestly (OBSTRUCTION if `Z10` is slower than 1-shot triangular Cholesky for sequential GPTQ feedback!).
2. **`KG-2` (Joint Engine Win Gate):** Joint **`PC-WSC-W` (210-proj 4-bit) + Best Centered 2-bit KV** must strictly beat **Joint `Mixed RTN` + `Stock KIVI`** on BOTH held-out PPL and FP64 Forward KL at matched weight bytes (`91,726,208 B`) and matched sealed KV `<= 2.3671875 bpe`, with explicit reporting of $\eta_{\mathrm{int}}$ and the FP32-vs-W2 `k_bias` re-calibration delta.
3. **`KG-3` (`GT-Thorp-192` Cross-Head Gate):** Declare `GT-Thorp-192` (raw or RMS-balanced) a `WIN` over `Centered Hadamard-64` and `Centered KIVI` ONLY if it strictly lowers BOTH PPL and KL at `<= 2.3671875` sealed bpe; otherwise report honest `OBSTRUCTION` and document the exact inter-head variance/coherence mechanism!
4. **Verification, CI & Shipping:**
   - Pass all existing `siliquant#153` tests PLUS new offline deterministic unit tests (`tests/test_braid_joint.py`, `< 30s`, zero network download in CI) under all 3 isolated Python modes (`-I -B`, `-I -O -B`, `-I -B -W error`).
   - Pass strict C11 (`-std=c11 -O3 -Wall -Wextra -Werror`) AND `-fsanitize=address,undefined` on `zolotarev_white.c` and `gt_thorp192.c` (plus existing `q4k.c`/`calibrate.c`).
   - Run `aletheia audit-check --safety-scan .` (or per-file safety check on all PR files), verifying `0` secrets, `0` `/home/<user>` paths, `0` bare `assert`s, `0` `__pycache__`, `0` internal IDs, `WEIGHTS=0`, peak RSS `< 1.3 GiB`, and delete `/tmp/siliquant_b28_work/`.
   - Push `feat/core-braid-zolotarev-joint-kv` to `Moissanite-Labs/siliquant`, open **ONE clean PR** (targeting `feat/gguf-pcwsc-bridge` or clearly noting its stack base on `#153` — NEVER silently force-push over `#153`), and wait until GitHub Actions CI passes (`gh pr checks`).
   - Write a compact receipt (`<= 30 lines`) to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/FINDINGS_ASTRA_B28_CORE_BRAID_SILIQUANT_ZOLOTAREV_DEC12.md` with PR URL, commit SHA, CI run URL, `Z10` vs `eigh`/`NS`/`PE`/`sq_factor_n` real-Hessian table, full joint `Weight × KV` factorial table (PPL, KL, Top-1, L2, sealed bpe, $\eta_{\mathrm{int}}$, `k_bias` drift), peak CPU RSS, and honest `WIN`/`OBSTRUCTION` verdicts.
