# Mission: `mlabs-transformer-gauge` — `EXP-TRANSFORMER-GAUGE-GROUP` (Exact Maximal Zero-Op Gauge Group of Modern Transformer Blocks for `Moissanite-Labs/SiliQuant` & `SiliStack`)

Load profile: `$HOME/.gemini/config/plugins/aletheia-research/profiles/engineer.md` (ONLY from this path).

## Hard Guardrails
- **CPU / Lean / exact-Q ONLY (`K-06`):** Do NOT load multi-GB PyTorch/HF models or touch local GPU (`MemAvailable` is tight; pure Python/NumPy CPU + Lean 4.36.0 only!).
- **Strict Public-Repo Gate (`SOP-11` / `SOP-14`):** Build & verify cleanly inside `$HOME/Projects/expedition/studies/transformer_gauge_group/` (do NOT push directly to public `Moissanite-Labs/*` repos before blinded R1 external audit PASS).
- **Honest Novelty & Prior-Art Check (Law 4, `N0` Default):** Explicitly compare against prior literature (`SmoothQuant`, `AWQ`, `QuaRot`/`SpinQuant` `R_1, R_2, R_3, R_4`, `FlatQuant`, `OSTQuant`, `DuQuant`) — verify what is known (`R_2 ∈ O(d_h)` orthogonal on `V->O`, `FlatQuant` affine Kronecker, `SmoothQuant` diagonal `LN->Linear`) vs what is genuinely new (`N1/N2`: exact Lean 4.36.0 Pure-`Init` classification of the FULL maximal zero-runtime-op gauge group $\mathcal{G}_{\mathrm{free}}$ including GQA-broadcast `GL(d_h) = U_{d_h} D^*` on `V->O`, RoPE centralizer `(C^*)^{d_h/2}` on `Q<->K`, QK-Norm obstruction & exact residual subgroup, SwiGLU `up->down` `Diag` vs `1/3` SiLU `gate` obstruction, AND exact closed-form `D^* = Sigma^{1/4}|W|^{-1/2}` inside `GL(d_h)`!).
- **Aletheia Verification Standards:** Pure-`Init` Lean 4.36.0 (`packages = []`, `0` `Classical.choice`/`propext`-forbidden? Note: `<= {propext, Quot.sound}`, `0` `Classical.choice`/`sorry`/`ofReduceBool`, `leanchecker --fresh RC=0`), `VerifyAxioms.lean`, zero-shared-code exact-$\mathbb{Q}$ oracle (`int`/`Fraction`/`math.isqrt`, zero `float`), real domain-valid R5 falsification controls (run in `--test`, zero self-throws), `3x` bit-identical `-I -B`, `aletheia mutate` 100% kill rate, `audit-check --safety-scan --lean-audit --include-host-hygiene` exit 0, zero host path leaks.

## Primary Scientific Objectives
1. **Preregistration (`SOP-12`):**
   - Append concise `EXP-TRANSFORMER-GAUGE-GROUP` entry + kill gates (`KG-1..KG-5`) to `$HOME/Projects/expedition/cartography/EXPERIMENTATION_QUEUE.md` and preregistration amendment + SHA-256 to `$HOME/Projects/expedition/verification/AUDIT_LOG.md`.
2. **Arm A — Pure-`Init` Lean 4.36.0 Classification of $\mathcal{G}_{\mathrm{free}}$ (Exact Commutation + Exact Obstruction Theorems):**
   - **Theorem Family 1 (`GQA V -> O` Full `GL(d_h)` Zero-Op Gauge):** Prove that for ANY invertible `M_h ∈ GL(d_h)` (in particular `M_h = U_h · D_h` combining Hadamard/orthogonal rotation AND non-orthogonal diagonal rescaling simultaneously!), transforming `W_{V, h_kv} -> M_{h_kv} W_{V, h_kv}` and every grouped query head slice `W_{O, r} -> W_{O, r} M_{h_kv}^{-1}` (`r ∈ group(h_kv)`) preserves exact multi-head & GQA attention output `O(x)` identically for ALL attention weight vectors `alpha`, at **ZERO extra runtime ops**!
   - **Theorem Family 2 (`Q <-> K` RoPE Centralizer `(C^*)^{d_h/2}` & QK-Norm Obstruction):**
     - Prove that for every 2D RoPE plane `(2i, 2i+1)`, the exact matrix centralizer of `SO(2)` in `M_2(R)` is the 2D conformal/complex-multiplication algebra `a I + b J` (`C^*`), so `W_{Q,p} -> M_p W_{Q,p}`, `W_{K,p} -> (M_p^T)^{-1} W_{K,p}` preserves `(R_{m\theta} q)^T (R_{n\theta} k)` IDENTICALLY for all positions `m, n` at **ZERO extra runtime ops**!
     - Prove the **EXACT QK-Norm Obstruction**: when per-head `RMSNorm` with non-uniform gain `gamma_{2i} != gamma_{2i+1}` is applied to `Q, K` before RoPE, non-orthogonal `a I + b J` breaks norm invariance AND `SO(2)` rotation fails to commute with `diag(gamma)` (explicit minimal exact-$\mathbb{Q}$ witness!), AND prove the **EXACT residual QK-Norm symmetry** (when `gamma_{2i} = gamma_{2i+1}`, `SO(2)` commutes cleanly; plus per-head scalar rescaling invariance before `RMSNorm`!).
   - **Theorem Family 3 (`SwiGLU / GeGLU` `up -> down` Exact Diagonal Gauge & `gate` Obstruction):**
     - Prove `W_up -> D W_up`, `W_down -> W_down D^{-1}` preserves `W_down (silu(W_gate x) ⊙ (W_up x))` identically at **ZERO runtime ops** (and prove non-diagonal invertible `M` breaks Hadamard product `⊙` with minimal exact-$\mathbb{Q}$ witness!).
     - Prove why `RMSNorm` pre-linear absorbs positive diagonal `D_in` (via `gamma -> gamma * D_in^{-1}`) ONLY when shared across all branches consuming that norm (and exact obstruction when `Q/K/V` or `gate/up` have conflicting optimal input diagonals!).
   - **Theorem Family 4 (Joint Block Composition & Exact `D^*` Within `GL(d_h)`):**
     - Prove the closed-form optimal diagonal scale `D^*` inside `GL(d_h) = U_{d_h} · D` strictly dominates `U_{d_h}` alone (`R_2` QuaRot/SpinQuant) whenever `W_V` and `W_O` have heterogeneous row/column norms or channel activation variances (exact-$\mathbb{Q}$ witness + strict inequality theorem!).
3. **Arm B — Zero-Shared-Code Exact-$\mathbb{Q}$ Oracle + Calibrated CPU Transformer-Block Quantization Benchmark (`0` Extra Runtime Ops!):**
   - Exact-$\mathbb{Q}$ oracle verifying all `4` theorem families + obstructions + minimal counterexamples (`0` float).
   - Calibrated CPU benchmark (`Gemma-4` / `Qwen3` / `Llama-3`-style GQA+RoPE+SwiGLU synthetic proxy blocks — explicitly labeled `synthetic_proxy`, matched to `wc-opti` R05 heavy-tailed outlier spectra, multi-seed, `NVFP4_g16` & `INT4_g64` & `BW_16^int`):
     - Compare ALL arms strictly at **0 extra runtime ops** (except optional online `U_64` reference clearly separated!):
       1. Baseline `Id`
       2. `QuaRot-style R_2` (`O(d_h)` Hadamard on `V->O` only)
       3. `Diag-only` (`D^*` on `V->O` + `up->down` + `Q<->K`)
       4. **`Full Free-Gauge GL(d_h)`** (`U_{d_h} · D^*` on GQA `V->O` + `D^*` on `up->down` + `(C^*)^{d_h/2}` on `Q<->K` when no QK-Norm / residual `SO(2)` when QK-Norm!)
     - Check honest kill gates: does `Full Free-Gauge GL(d_h)` beat BOTH `Id` AND `QuaRot R_2 (O(d_h))` AND `Diag-only` across seeds with **exact 0.00e+00 FP64 functional equivalence (`max_abs_diff <= 1e-12`) BEFORE quantization** and **0 extra runtime ops**?! Report any falsified sub-arm (e.g., QK-Norm regime) honestly!
4. **Deliverables:**
   - Self-contained verified study at `$HOME/Projects/expedition/studies/transformer_gauge_group/` (`README.md`, `STAGE1_REPORT.md`, `STAGE1_VERDICT.json`, `lean/`, `oracle.py`, `bench_gauge.py`, `test_gauge.py`, `SHA256SUMS`).
   - Concise report at `$HOME/Projects/expedition/verification/reports/TRANSFORMER_GAUGE_GROUP_REPORT.md`.
   - Final handoff (`SOP-17`): `post_message` (`<=8L`, `<=1,500 B`, `[done]`, paths + SHA-256 + verdict + theorem count + dB gains) + `swarm_wait(since=<head>)` in the same final turn!
