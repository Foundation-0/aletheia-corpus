# LPI-120 Strike M2ML-02 — Low-Bit Quantization Wilkinson PSD Cliffs, Logit-Margin Flip Tubes & Looped-LM Caustic Fold Bifurcations (Exact-Q + CPU Stage-1 Benchmark, SOP-27 Peel & Org PR)

You are an autonomous frontier mathematical-ML engineer executing the #2 ranked exact-operator **Math -> ML** unlock strike (`M2ML-02`) from our `LPI-120` 4M-context bridge radar (`scratch/math_to_ml_bridge_4m/`).

## Primary Inputs (Read Before Starting)
1. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/math_to_ml_bridge_4m/` — read `STAGE_AB_OPERATOR_LEDGER.md`, `MATH_TO_ML_UNLOCK_RANKING.md`, `MATH_TO_ML_UNLOCKS.json`, `verify_math_to_ml_bridge.py`, and `MATH_TO_ML_BRIDGE_CERT.json` (especially Bridge `B2`: exact IEEE-754 cliff $d^* = 2^{e-54}$ if $a = 2^e$ else $2^{e-53}$, $\kappa^* \in (2^{53}, 2^{54}]$!).
2. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/vector4_wilkinson_peel_receipt.txt` (`Foundation-0/f0#95`: Wilkinson sign-flip cliffs) AND `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/fs03_caustics_receipt.txt` (`Foundation-0/math0#148`: all-$\alpha$ caustic/cusp folds & `919` negative-Jacobian global positive chart).
3. Inspect our ML portals & repos for context (read-only): `FERN-Looped-LM` notes in `cartography/frontier_portals.md` / `scratch/`, `SiliQuant` (`siliconcordat/siliquant`) & `transverse-interp` (`Moissanite-Labs/transverse-interp`) via `gh repo list`.
4. Load `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md` for ALL public GitHub prose.

## Hard Safety, Host, Isolation & Hygiene Constraints
- **STRICT `H4` COMPLIANCE:** Pure non-Claude execution (`codex` `gpt-6.3-astra`). NEVER invoke Claude anywhere.
- **NO SHARED LEDGER EDITS (ZERO RACES!):** Do NOT edit `cartography/*.md`, `PI_INBOX.jsonl`, or `verification/AUDIT_LOG.md` (sibling worker `M2ML-01+05` owns those ledger updates this turn!). Write ONLY inside `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/m2ml02_wilkinson_caustic_quant/`, your isolated HTTPS clone `$HOME/.cache/aletheia-work/m2ml02-ship`, and your receipt `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/m2ml02_wilkinson_caustic_receipt.txt`.
- **CPU-ONLY + LOW RAM (`K-06`):** `GPU_RUNS=0`, `LAKE_BUILDS=0`, `SPEND_USD=0`, `CUDA_VISIBLE_DEVICES="" HF_HUB_OFFLINE=1`, peak child RAM `< 500 MiB`.
- **`THIRD_PARTY_PRS=0`:** Push ONLY to our own public org repo (`Foundation-0/f0`, `siliconcordat/siliquant`, or `Moissanite-Labs/transverse-interp` — pick the cleanest fit that will NOT conflict with `M2ML-01+05`'s branch; e.g. `Foundation-0/f0` or a dedicated new study directory `studies/lowbit-wilkinson-caustic-cliffs/` in `siliconcordat/siliquant` on its own feature branch `feat/lowbit-wilkinson-caustic-cliffs`!).
- **Exact Verification (`Laws 3, 4, 5`):** ZERO bare `assert`s; `3× -I` byte-identical (`-I -B`, `-I -O -B`, `-I -B -W error`); `$HOME/.local/bin/aletheia audit-check --safety-scan PASS` (`0` findings); **ZERO vocabulary smuggling**!
- **Public Hygiene:** Author+committer `Ahraz Arifuddin <shahid@askaconsult.com>`, `0` `Co-Authored-By` trailers, `0` internal IDs (`LPI-*`, `M2ML-*`, `SOP-*`, `K-*`, `EXP-*`, `FS-0*`, `Vector 4`), `0` AI vendor/model names, `0` `/home/<user>` paths, `rm -rf` clone post-push (`CLEANUP_OK`).

## Scientific & Engineering Objectives (Work in `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/m2ml02_wilkinson_caustic_quant/`)

### 1. Three Exact `N1` Theorems (Proved Over Exact Dyadic Rationals $\mathbb{Z}[1/2]$ / $\mathbb{Q}$)
1. **Arbitrary-Precision Floating-Point & Sub-Byte FP4/FP8/INT4 Wilkinson PSD Cliff Law:**
   - Generalize `f0#95`'s exact FP64 cliff $d^* = 2^{e-54}$ (if $a = 2^e$) else $2^{e-53}$ to **EVERY binary floating-point format $\mathrm{FP}(E, M)$ (exact significand precision $p = M + 1$ bits: FP64 $p=53$, FP32 $p=24$, BF16 $p=8$, FP16 $p=11$, FP8 E4M3 $p=4$, FP8 E5M2 $p=3$, FP4 E2M1 $p=2$!)** AND uniform symmetric INT-$b$ quantization ($\Delta_b$ grid):
     - Prove the exact closed-form minimal spectral perturbation / tie threshold $d^*(a, p)$ and exact critical condition-number window $\kappa^*(p) \in (2^p, 2^{p+1}]$ where a strictly positive-definite $2\times 2$ (and $d\times d$ rank-2 block) Hessian/Gram matrix loses PSD-ness or flips its Cholesky pivot sign after round-to-nearest-even quantization!
     - Prove the **exact PC-WSC ejection radius theorem**: the minimum diagonal shift $a_{\min}(H, p)$ that guarantees the quantized matrix $Q_p(H + aI)$ stays strictly outside the Wilkinson sign-flip tube $T_{\varepsilon_p}(\Sigma)$ across FP4, FP8, BF16, FP16, and INT4!
2. **Exact Argmax Logit-Margin Sign-Flip Tube & Peak-to-RMS (FWHT) Tightening Theorem:**
   - For quantized linear head $z = Q_p(W) x$ with top-2 margin $\Delta_{\text{margin}} = z_{(1)} - z_{(2)} > 0$:
     - Prove the exact deterministic worst-case AND exact Hadamard/FWHT-rotated ($H_d x$) upper bound on quantization-induced margin flip $|\Delta_{\text{quant}}|$, showing explicitly how mean-centered FWHT reduces peak-to-RMS ratio $\|x\|_\infty / \|x\|_2 \to O(1/\sqrt{d})$ and shrinks the argmax sign-flip tube width by a certified factor!
     - Derive exact sharp witnesses (explicit integer/dyadic vectors and weights) where unrotated INT4/FP4 flips argmax while exact FWHT rotation preserves argmax under the IDENTICAL bit format — AND exact counterexamples where FWHT does NOT help (already flat/incoherent vectors, proving exact boundary!).
3. **Looped-LM (`FERN`-Style Iterative Depth) Caustic Fold & Fixed-Point Bifurcation Wall:**
   - For an iterative residual/tied-weight layer $h_{t+1} = h_t + \alpha f_\theta(h_t)$ (the exact bare operator of looped transformers like `FERN-Looped-LM`) quantized at precision $p$:
     - Map the exact Jacobian singularity $\det(I - J_{F}(h^*)) = 0$ (fold/caustic locus, `math0#148`'s bare bifurcation operator!) to quantized fixed-point collapse / limit-cycle creation!
     - Prove an exact discrete threshold relating spectral gap $1 - \rho(J_F)$ to quantization step $\varepsilon_p$ below which exact real contraction maps suffer spurious quantized fixed-point splitting or 2-cycles (verified with exact dyadic rational arithmetic on explicit low-dimensional gated/residual maps — ZERO hand-waving, explicitly stating what transfers from `math0#148` and what is obstructed!).

### 2. Zero-Shared-Code Verifier & Controlled CPU Stage-1 Benchmark (`verify_m2ml02_wilkinson_caustic.py`)
- **Part A (Exact Dyadic/$\mathbb{Q}$ Suite):** Certify ALL format thresholds $d^*(a, p)$ across `FP4 E2M1`, `FP8 E5M2`, `FP8 E4M3`, `BF16`, `FP16`, `FP32`, `FP64`, and `INT4/INT3/INT2` (`>= 1,000` exact checks, exact IEEE/FP4 rounding simulated in integer arithmetic, `0` native float rounding trust!), exact PC-WSC ejection radius, exact FWHT margin-flip witnesses & flat-vector null witnesses, and exact quantized fixed-point bifurcation witnesses!
- **Part B (Controlled CPU Benchmark — `20` Held-Out Seeds, Realistic Outlier Activations):**
  - Measure exact Cholesky/PSD failure rate, argmax flip rate, and looped fixed-point collapse rate across `FP4 E2M1`, `FP8 E4M3`, `INT4`, comparing unmitigated vs. exact Wilkinson-radius PC-WSC vs. FWHT + PC-WSC vs. matched random-diagonal & unrotated nulls!
- **Adversarial Controls:** `>= 10` mutation kills (wrong $2^{p-1}$ vs $2^p$ cliff, subnormal ignored, wrong rounding tie-to-even rule, dropped FWHT scaling, non-contractive loop map, wrong margin bound sign, etc.) that MUST fail!
- Enforce `3× -I`, emit `M2ML02_WILKINSON_CAUSTIC_CERT.json` + `SHA256SUMS`, and pass `$HOME/.local/bin/aletheia audit-check --safety-scan`.

### 3. Mandatory `SOP-27` Why-Peel (`L0->L5`) + `LPI-95` Neighbor Sweep (`U-1..U-5`) + Org PR
- Write `SOP27_WHY_PEEL_M2ML02_WILKINSON_CAUSTIC.md` (`BEDROCK_MARKER: YES`) + `FUTURE_BACK_UNLOCKS.md`, and clear `K-15` via `breakthrough_autopeel_check.py --mark-peeled m2ml02_wilkinson_caustic_quant --treatise ...` (and `__emergence` if flagged).
- Ship clean `apros` PR to `siliconcordat/siliquant` (or `Foundation-0/f0` if `siliquant` doesn't have clean study layout — verify via `gh repo view`; branch `feat/lowbit-wilkinson-caustic-cliffs`, `studies/lowbit-wilkinson-caustic-cliffs/` + path-scoped 3-mode CI workflow!).
- Verify `3× -I`, `SHA256SUMS`, and `audit-check --safety-scan` inside the clone before pushing; open PR via `--body-file - <<'EOF'`; comment on that repo's open Breakthrough Tracker issue; `rm -rf` clone (`CLEANUP_OK`).

### 4. Final Receipt (`<=22L`)
Write `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/m2ml02_wilkinson_caustic_receipt.txt` with: `VERDICT`, exact `N1` equations across FP4/FP8/BF16/FP16/FP32/FP64/INT4, exact CPU benchmark numbers vs matched nulls, honest obstructions/boundaries, `PR_URL`, `COMMIT_SHA`, `TRACKER_URL`, `VERIFY_3X_I`, `CERT_SHA256`, `AUDIT_CHECK`, `SAFETY_SCAN`, `BEDROCK_MARKER`, `K15_STATUS`, `H4_ZERO_CLAUDE=OK`, `THIRD_PARTY_PRS=0`, `LAKE_BUILDS=0`, `GPU_RUNS=0`, `SPEND_USD=0`, `CLEANUP_OK`.
