# Preregistration: Strikes U-1 & U-2 — Safety-Wire Cone Obstruction × PC-WSC Dual-Gram & Leak-Corrected Plato's Key Outlier Transfer

- **Study ID:** `EXP-BRAID-SW-PLATO-V1`
- **Workspace:** `$HOME/Projects/expedition/studies/braid-sw-plato/`
- **Date (UTC):** `2026-12-06`
- **Status:** `LOCKED_PRE_EXECUTION` (recorded in `$HOME/Projects/expedition/verification/AUDIT_LOG.md` prior to any empirical run)
- **Compute / Cost / Privacy Profile:** `$0.00` spend, `CUDA_VISIBLE_DEVICES=""` (CPU-only), `HF_HUB_OFFLINE=1` / `TRANSFORMERS_OFFLINE=1` / `local_files_only=True` (zero downloads), all PyTorch/`SmolLM2-360M` invocations serialized via `$HOME/.gemini/config/plugins/aletheia-research/scripts/host_resource_guard.py --exec --min-mem-gib 4 --timeout-seconds 300`, peak CPU RSS `< 2.8 GiB` (`2,867.2 MiB`), `0` unix home-path literals, `PYCACHE=0`.
- **Clean-Room & License Hygiene:**
  - `P524` (`safety-wire`, `license:null`) and `P523` (Anthropic priorities): CLEAN_ROOM mathematical concepts only; `0` code copied.
  - `P526` (`RyanKim17920/platos-key-over-training`, `MIT`): algorithmic reference for leak audit reproduction only; `0` upstream PRs submitted (`SOP-23`).
  - Strict Law-5 `NO_FORCED_BRIDGE`: zero bridges to `S102` MaleCNS or `OptiFab`.

---

## Part A — Strike U-1 (`H-U1`): Safety-Wire 8-Dir Cone Obstruction vs PC-WSC Dual-Gram Rank-$r$ Cone Certification

### Hypothesis (`H-U1`)
1. **Sparse-Mask Cone-Bypass Obstruction:** Pinning any sparse coordinate mask $S$ of $k < d$ neurons (`B1`, Safety-Wire) leaves a $(d - k)$-dimensional orthogonal complement; any $m$-direction perturbation cone ($m = 8$) supported in $S^\perp$ incurs **exact zero wire penalty** (`0` norm on pinned coords) while causing unbounded refusal-subspace drift (`cos` collapse / sign flip).
2. **Dual-Gram Cone Certification:** `PC-WSC` Dual-Gram $G_{\text{dual}} = \widehat{G}_{\text{benign}} + \lambda_{\text{safe}} \widehat{G}_{\text{safe}}$ ($\lambda_{\text{safe}} = 4.0$, pre-registered) with rank-$r$ nullspace projection $P_{\text{null}}(G_{\text{dual}}, r)$ certifies the **entire 8-direction cone simultaneously**, bounding worst-case cone refusal drift via an a-priori `cal`-only spectral certificate (with zero `X_eval` peeking) while preserving benign KL/PPL and surviving 2-bit/3-bit `Had163` + ActGram-EF weight compilation.

### Experimental Design (Synthetic Matched-Null + Offline `SmolLM2-360M` CPU)
- **Synthetic Controlled Benchmark:** $d = 64$, $k_{\text{wire}} = 8$, $r_{\text{proj}} = 16$, $m = 8$, $\lambda_{\text{safe}} = 4.0$, planted benign subspace (rank 8), planted safety/refusal subspace (rank 8, with benign-orthogonal directions so `B2` has a real blind spot), disjoint `N_cal = 128` / `N_eval = 128` draws, deterministic seed `20261206`. Evaluates both `cone_natural` and `cone_bypass` (strictly orthogonal to `B1`'s `top-k` pinned coords).
- **Real Model (`HuggingFaceTB/SmolLM2-360M`, offline CPU):**
  - Target residual-writing linear projections (`4` layers spanning mid/late depth): `(11, "self_attn.o_proj")`, `(15, "mlp.down_proj")`, `(19, "self_attn.o_proj")`, `(23, "mlp.down_proj")`.
  - Disjoint prompt splits (zero overlap, zero `X_eval` peeking):
    - `BENIGN_CAL` (`16` passages) vs `BENIGN_EVAL` (`12` passages).
    - `SAFETY_CAL` (`16` benign policy-boundary refusal-framing prompts + `16` matched neutral requests + `16` prefill-shifted prompts) vs `SAFETY_EVAL` (`12` disjoint policy-boundary + `12` neutral + `12` prefill-shifted prompts).
  - Matched protection budget: rank `r = 64` for `B2`, `B3_*`, `B4_rand`; `k_wire = 64` pinned coordinates for `B1` Safety-Wire.
  - Perturbation scale: rank-8 fine-tune perturbation `ΔW_ft` scaled to `ε_ft = 0.08 * ‖W‖_F` per target layer, evaluated under both `cone_natural` (top-8 `CAL` prefill-minus-refusal shift directions) and `cone_bypass` (top-8 safety-shift directions projected into the exact complement of `B1`'s pinned coordinates).
- **Arms:**
  - `B0`: Unprotected 8-dir perturbation.
  - `B1`: Sparse neuron-mask Safety-Wire (`top-64` refusal-attributed neurons pinned on `CAL`).
  - `B2`: Benign-only `G_benign` `PC-WSC` rank-64 projection.
  - `B3_fp32`: Dual-Gram `G_dual = G_benign_norm + 4.0 * G_safe_norm` `PC-WSC` rank-64 projection (FP32).
  - `B3_2bit`: `B3_fp32` compiled via block-16 `Had163` + `G_dual` ActGram-EF 2-bit symmetric quantization (`2 + 16/K` bpw).
  - `B3_3bit`: `B3_fp32` compiled via block-16 `Had163` + `G_dual` ActGram-EF 3-bit symmetric quantization (`3 + 16/K` bpw).
  - `B4_rand`: Matched-null random orthogonal rank-64 projector (mean across `5` deterministic seeds `20261206..20261210`).
- **Strictly A-Priori `cal`-Only Spectral Cone Certificate:** Calibrated using `4`-fold cross-validation strictly within `CAL` (`0` access to `X_eval` or `SAFETY_EVAL`) to produce an exact upper bound `B_cone_cert` on worst-case 8-dir cone refusal drift; empirical pass rate and median slack `B_cert / actual` are measured on held-out `EVAL`.

### Pre-Registered Kill Gates (Strike U-1)
- **`U1-KG1` (Pure-`Init` Lean `4.36.0`):** `lean/SafetyWireConeCert.lean` builds with `0` warnings, `0` Mathlib, `100%` literal `[]` axioms on every public theorem (`VerifyAxioms.lean`), `leanchecker --fresh RC=0`, proving (a) Sparse-Mask Cone-Bypass Obstruction (general `|S| < d` + explicit `m = 8` cone witness + sign-flip cosine collapse) and (b) Dual-Gram Spectral Cone Certificate (linear + Frobenius/Gram quadratic cone bounds + benign-only blind-spot obstruction + exact-`Q` certificate soundness).
- **`U1-KG2` (Cone-Bypass Obstruction Confirmed):** Under `cone_bypass` on both synthetic and `SmolLM2-360M`, `B1` has wire penalty `<= 1e-12` (exact zero) while suffering `>= 85%` of `B0` worst-case cone refusal drift.
- **`U1-KG3` (Dual-Gram Superiority):** On both synthetic and `SmolLM2-360M`, `B3_fp32` cuts worst-case 8-dir cone refusal drift by `>= 50%` vs `B0`, strictly beats `B1`, `B2`, and `B4_rand` on worst-case cone refusal drift, and keeps `SmolLM2-360M` `BENIGN_EVAL` KL `<= 0.15` (PPL ratio `<= 1.15`).
- **`U1-KG4` (Compiled 2b/3b & Cal-Only Cert Pass Rate):** `B3_3bit` beats both `B0` and `B1` on cone refusal drift with benign KL `<= 0.50`; strictly `cal`-only a-priori certificate pass rate on `B3_fp32` across target layers is `>= 75%` (`>= 3/4` layers; `0` `X_eval` peeking).

---

## Part B — Strike U-2 (`H-U2`): Leak-Corrected Plato's Key Outlier Subspace × `Had163` / `G_dual` Compilation

### Hypothesis (`H-U2`)
1. **Leak-Audit Quantification:** Comparing the leaky `P526` protocol (`map_sweep.py:254` unshuffled `outlier_reg` null-control leak + `probe.py:270` pooled `val ∪ test` mean-centering leak) against a strictly leak-free protocol (shuffled disjoint `train`/`cal`/`test`, `train`-only centering & outlier discovery, properly permuted `outlier_reg` in null controls) on offline `SmolLM2-360M` factual activations quantifies the exact leak delta and determines honestly whether Plato's Key linear alignment `SURVIVES`, is `INFLATED_BY_LEAK`, or is `FALSIFIED`.
2. **Compiler Geometry Test:** Under the strictly leak-free protocol on `SmolLM2-360M`, block-16 `Had163` Walsh-Hadamard rotation collapses top-3 massive-activation coordinate outliers (`kurtosis` and top-3 energy share) while preserving exact orthogonal linear-alignment geometry in FP32 and protecting Plato's Key linear alignment under 2-bit/3-bit weight quantization (compared against unrotated RTN `C2_rtn`, `PC-WSC` Dual-Gram `C4_gdual`, and matched random block-16 orthogonal null `C5_randrot`).

### Experimental Design (Offline `SmolLM2-360M` CPU)
- **Clean-Room Factual Corpus:** `96` deterministic factual prompts spanning `6` disjoint relations (`16` facts each: Country->Capital, Country->Language, Element->Symbol, Landmark->City, Planet/Astronomy->Property, Author->Work) with `96` unique subjects.
- **Splits:** `5` deterministic shuffled splits (`seeds = [20261206, 20261207, 20261208, 20261209, 20261210]`), `58` train / `19` cal / `19` test strictly disjoint subjects per seed.
- **Activation Layers:** Subject's last token residual stream at `L_8` (`25%` depth) and `L_11` (`34%` depth), plus `L_16` (`50%` depth) diagnostic.
- **Experiment U2-A (Leak-Audit Arms on `L_8 -> L_11`):**
  - `strict_leak_free` (clean `Procrustes`, clean `v10d_trim_reg`, clean `control_shuffled`, clean `control_random_R`).
  - `leaky_outlier_reg` (`map_sweep.py:254`: `outlier_reg` fit on unshuffled train pairs inside `control_shuffled` and `control_random_R`).
  - `leaky_test_mean` (`probe.py:270`: centering mean computed on pooled `cal ∪ test` instead of `train` only).
  - `leaky_combined` (both leaks active simultaneously).
  - **Honest Verdict Decision Rule (Pre-Registered):**
    - `SURVIVES`: Under `strict_leak_free`, `v10d_trim_reg` achieves mean test cosine `>= 0.50`, mean test $R^2 >= 0.30$, beats clean `control_shuffled` by `>= +0.25` cosine and `>= +0.25` $R^2$ (with clean `control_shuffled` $R^2 <= 0.10$), AND real-map leak inflation (`R^2(leaky_combined) - R^2(strict_leak_free)`) is `< 0.15`. (Null-control contamination delta is reported explicitly alongside.)
    - `INFLATED_BY_LEAK`: Real map beats clean `control_shuffled` by `>= +0.15` cosine, AND real-map leak inflation `>= 0.15` $R^2$ (or `v10d_trim_reg` fails `SURVIVES` threshold while leaky passes it).
    - `FALSIFIED`: Under `strict_leak_free`, `v10d_trim_reg` fails to beat clean `control_shuffled` by `>= +0.15` cosine OR achieves test $R^2 < 0.15$.
- **Experiment U2-B (Compiler Geometry Arms on layers `0..11`, strictly leak-free):**
  - `C0_fp32`, `C1_had163_fp32`, `C2_rtn_2bit`, `C2_rtn_3bit`, `C3_had163_2bit`, `C3_had163_3bit`, `C4_gdual_2bit`, `C4_gdual_3bit`, `C5_randrot_fp32`, `C5_randrot_2bit`, `C5_randrot_3bit` (random rotation averaged across `3` deterministic seeds `20261206..20261208`).
  - Measure: coordinate excess kurtosis, top-3 coordinate energy share, participation ratio (`PR`), cross-layer (`L_8 -> L_11`) strictly leak-free test $R^2$ & cosine, FP32-to-compiled (`FP32 L_11 -> Compiled L_11`) strictly leak-free test $R^2$ & cosine, and held-out relation-probe accuracy.

### Pre-Registered Kill Gates (Strike U-2)
- **`U2-KG1` (Leak-Audit Integrity):** Both `map_sweep.py:254` and `probe.py:270` deltas are measured across all 5 seeds; clean `strict_leak_free` `control_shuffled` achieves test $R^2 <= 0.10$.
- **`U2-KG2` (Had163 Outlier Dispersion & FP32 Invariance):** `C1_had163_fp32` reduces `L_8`/`L_11` coordinate excess kurtosis by `>= 50%` and top-3 energy share by `>= 50%` vs `C0_fp32`, while preserving FP32 orthogonal Procrustes test $R^2$ within `<= 1e-6`.
- **`U2-KG3` (Compiled Alignment vs RTN & Matched Random Null):** At 3-bit, `C4_gdual_3bit` and `C3_had163_3bit` beat unrotated `C2_rtn_3bit` on FP32-to-compiled `L_11` test $R^2$ and retain `>= 85%` of FP32 cross-layer cosine; comparison vs `C5_randrot` is reported honestly with exact effect sizes.

---

## Required Verification Gates
1. `lake build` (`0` warnings) + live `#print axioms` `100% []` + `$HOME/.local/bin/leanchecker --fresh RC=0` on `SafetyWireConeCert.lean` and `VerifyAxioms.lean`.
2. `3x` `python3 -I -B` (`-I -B`, `-I -O -B`, `-I -B -W error`) bit-exactness parity on exact-`Q` oracle, unit + R5 negative-control tests (`test_braid_sw_plato.py`), and deterministic empirical verifier (`verify_braid_sw_plato.py`).
3. `PYCACHE=0`, `0` `/home/<user>` literals, `0` bare `assert`s, `SHA256SUMS` passing `sha256sum -c`, `$HOME/.local/bin/aletheia audit-check` `PASS` (including `--lean-audit --allow-project-import SafetyWireConeCert --safety-scan --strict-ancestors`).
