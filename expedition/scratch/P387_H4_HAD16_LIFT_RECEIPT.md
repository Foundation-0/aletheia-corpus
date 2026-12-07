# Receipt: `EXP-P387-H4-HAD16-LIFT` — `H_4 ⊗ Had.16.3` 64D Tensor Lift on `BW_16^int`

- **Worker:** `@p387-h4-had16-lift` | **Date (UTC):** `2026-12-03` | **Status:** `PASS`
- **Kill Gate Verdict:** **`PROMOTE`** (`0.0` BF16 ortho error; `99.504%` / `96.666%` outlier SQNR gap closure vs `GSR-64`, mean `98.085% >= 90%`; covariance spectral drift `-16.753%` / `-4.132%`, pooled `-9.525% <= 0%`).
- **Execution Regime:** `CPU_ONLY` (`CUDA_VISIBLE_DEVICES=""`, `PYTHONDONTWRITEBYTECODE=1`, `0` PyTorch imports, `0` GPU launches, `0` edits to `studies/p387_bw16_had16/` or sibling repos, peak `VmHWM = 53.637 MiB <= 100.0 MiB` in `results.json` and `<= 56.23 MiB` across all 6 `3x -I` modes with zero external BLAS env pins).
- **Novelty & Scope (`Law 4`):** `N0` (Pure-`Init` Lean `4.36.0` formalization of 64D Kronecker Hadamard lifting, `FWHT64` Cooley–Tukey equivalence, `BW_16^int` blockwise invariance vs 3-tier cross-block algebraic obstruction, Walsh cross-coherence separation, exact-$\mathbb{Q}$ oracle, IEEE-754 BF16 orthogonality probe, and synthetic 5-seed CPU quantizer benchmark; `0` fabricated GPU runs).
- **Study Directory:** `$HOME/Projects/expedition/studies/p387_h4_had16_lift/`

---

## 1. Pure-`Init` Lean `4.36.0` Formalization (`H4Had16Lift.lean` + `VerifyAxioms.lean`)

- **Toolchain & Manifest:** `leanprover/lean4:v4.36.0`, `lake-manifest.json` `"packages": []` (`0` Mathlib, `0` external deps).
- **Theorems Proved:** **`102 / 102`** public theorems in namespace `H4Had16Lift`, audited by `VerifyAxioms.lean`:
  - `3` theorems: `[]` (zero axioms)
  - `12` theorems: `[propext]`
  - `87` theorems: `[propext, Quot.sound]`
  - **`0` `Classical.choice`, `0` `sorryAx`, `0` `Lean.ofReduceBool`, `0` `Lean.trustCompiler`, `0` warnings.**
- **Kernel Checks:**
  - `lake build`: **PASS** (`7/7` jobs, `0` warnings).
  - `leanchecker --fresh H4Had16Lift`: **PASS** (`RC=0`).
  - `leanchecker --fresh VerifyAxioms`: **PASS** (`RC=0`).
- **Core Universal Theorems Proved:**
  1. **Kronecker Orthogonality & Dyadic Norm Scaling:** $(H_4 \otimes H_{16})(H_4 \otimes H_{16})^T = 64 I_{64}$, $(H_4 \otimes \mathrm{Had.16.3})(H_4 \otimes \mathrm{Had.16.3})^T = (H_4 \otimes \mathrm{Had.16.3})^T(H_4 \otimes \mathrm{Had.16.3}) = 64 I_{64}$, universal Parseval scaling $\|(H_4 \otimes H_{16}) x\|^2 = \|(H_4 \otimes \mathrm{Had.16.3}) x\|^2 = 64 \|x\|^2$, exact `±1` entries (`±2^{-3}` after `/8`).
  2. **Exact `H_64` & 6-Stage `FWHT64` Equivalence:** `H4_kron_H16_eq_H64`, `fwht64_eq_H4_kron_H16_matVec`, `fwht64_eq_H64_matVec` via universal Cooley–Tukey / Kronecker decomposition `FWHT64 = (H_4 ⊗ I_16)(I_4 ⊗ FWHT16)`.
  3. **Non-Symmetry / Non-Involutivity Catch:** `Had163_not_symm`, `H4_kron_Had163_ne_H64`, `H4_kron_Had163_not_symm`, `H4_kron_Had163_not_involutive` (`U^2 ≠ I` — inverse MUST use `U^T`).
  4. **Blockwise `BW_16^int` Invariance vs Exact 3-Tier Algebraic Obstruction:**
     - **Preserved:** `(1/4)(I_4 ⊗ H_16)` is an exact involutive orthogonal automorphism of `(BW_16^int)^4` (`I4_kron_H16_automorphism_BW16_4`, `I4_kron_H16_automorphism_BW16_4_involutive`); `(1/4)(H_4 ⊗ H_16)` preserves `(BW_16^int)^4` (`H4_kron_H16_div4_preserves_BW16_4`); `(1/8)(H_4 ⊗ H_16)` preserves the congruent sublattice `(v0, v0+2u1, v0+2u2, v0+2u3)` (`H4_kron_H16_div8_preserves_congruent_sublattice`).
     - **Broken (Honest 3-Tier Obstruction on `(1/8)(H_4 ⊗ H_16)`):**
       - Tier 1 (`H4_kron_H16_div8_breaks_integrality`): `(2e_0+2e_1, 0, 0, 0)` fails divisibility by `8` (`entry 0 = 4`).
       - Tier 2 (`H4_kron_H16_div8_breaks_RM14`): `(rm14(1), 0, 0, 0)` is divisible by `8` yet exits `RM(1,4)` (block 0 `(1, -1, 0, ...)`, weight `2`).
       - Tier 3 (`H4_kron_H16_div8_breaks_D16_parity`): `(1^16, 0, 0, 0)` is divisible by `8` and lands inside `Lambda_A(RM(1,4))^4` (`2 e_0` per block), yet violates `D_16` parity (`sum(z) = 1` odd).
     - `Had.16.3 / 4` (`Had163_div4_breaks_BW16`) and `(1/8)(H_4 ⊗ Had.16.3)` (`H4_kron_Had163_div8_breaks_integrality`) also break `BW_16^int`.
  5. **Walsh Cross-Coherence Separation & R5 Controls:** `Had163_walsh_cross_coherence_half` (`max_{r≥9,c} |(Had.16.3 · H_16^T)_{r,c}| ≤ 8` vs `16`), `H4_kron_H16_walshMode9_peak` (`16`) vs `H4_kron_Had163_walshMode9_capped` (`<= 8`), plus `perturbed_H4_not_orthog` & `perturbed_H4_kron_H16_not_orthog`.

---

## 2. Exact-$\mathbb{Q}$ Oracle, BF16 Probe, & 5-Seed CPU Benchmark (`verify_h4_had16_lift.py`)

- **Canonical Payload SHA-256 (`results.json`):** `5a23fda72be9afe19889f5ee6bcc917f07f450307c0ebe34a0cd057ed1516425` (`wall=2.4017s`, `peak_rss=53.637 MiB`).
- **Exact-$\mathbb{Q}$ & CVP Verification:** `|det(BW_16^int)| = 4096`, `|det(B_16^{-1} Q_16 B_16)| = 1` unimodular, `64/64` CVP fixed points (`err=0.0`), `32/32` Voronoi balls (`err=0.0`), `256/256` membership checks, `64/64` independent pure-`Fraction` exact-$\mathbb{Q}$ CVP optimality matches, R5 dropped-parity + R5 non-symmetric self-inverse (`SQNR = -0.497 dB`) caught.
- **BF16 Orthogonality (`max |U_bf16^T U_bf16 - I|`):** `0.0` for `H_4`, `FWHT16`, `Had.16.3`, `GSR-64`, `(1/2) H_4 ⊗ FWHT16`, and **`(1/2) H_4 ⊗ Had.16.3`** vs `2.136e-4` for R5 `H_8/sqrt(8)` and `1.714e-3` for R5 `RandOrth64`.
- **5-Seed CPU Benchmark (`seeds=[100..104]`, `N=512`, `D=64`, `BW_16^int` 4-bit):**
  - **Heavy-Tail `1%` Spikes (`+2` persistent ch, `10x–30x`):** `BW16_none=13.341 dB` -> `Had.16.3=20.125 dB` (`drift=0.01838`) -> `GSR-64=22.658 dB` (`drift=0.01311`, identical to `(1/2)H_4⊗FWHT16`) -> **`(1/2)H_4⊗Had.16.3 = 22.646 dB`** (**`99.504%` gap closure**, `drift=0.01092`, `-16.753%`, `4/5` wins, `worstSq=2.170` vs `4.619`, `wwCos=0.98707`) vs `INT4=13.399`, `INT4+GSR64=21.854`, `NVFP4=20.462`, `RandOrth64=20.052`.
  - **Heavy-Tail `5%` Spikes (`+2` persistent ch, `10x–30x`):** `Had.16.3=20.703 dB` (`drift=0.02088`) -> `GSR-64=21.572 dB` (`drift=0.01757`) -> **`(1/2)H_4⊗Had.16.3 = 21.543 dB`** (**`96.666%` gap closure**, `drift=0.01685`, `-4.132%`, `2/5` wins, `wwCos=0.99486`) vs `INT4=15.892`, `INT4+GSR64=20.758`, `NVFP4=20.375`, `RandOrth64=20.094`.
  - **Gaussian 4-Bit:** All `BW_16^int` arms cluster `20.143–20.189 dB` (`+0.80 dB` vs `INT4 19.347 dB`); unclipped L2-scaled automorphism probe confirms `none == FWHT16` (`1.11e-15`) vs `GSR-64` (`0.337`) & `H_4⊗Had.16.3` (`0.321`).
  - **Secondary Diagnostic (`walsh_resonant_1pct`, excluded from primary gate):** `H_4⊗Had.16.3 = 21.164 dB` (`drift=0.00757`, `5/5` wins) beats `GSR-64 = 17.485 dB` (`drift=0.02185`) by **`+3.679 dB`** SQNR and **`-65.370%`** covariance drift.
  - **Honest Statistical Note:** An extended 25-seed diagnostic confirms `H_4⊗Had.16.3` matches or slightly beats `GSR-64` on unstructured heavy-tail covariance drift (`-2.48%` at 1%, `-2.98%` at 5%, `13/25` & `15/25` wins) while delivering a massive structural `-66.30%` (`25/25` wins) reduction on Walsh-resonant modes.

---

## 3. Verification Gates & Artifact SHA-256 Digests

- **`3x -I` Parity (zero external BLAS env pins, `$HOME/.venvs/aletheia-gpu/bin/python3`):**
  - Full 5-seed (`-I -B`, `-I -O -B`, `-I -B -W error`): **PASS**, bit-identical stdout + `canonical_sha256 = 5a23fda72be9afe19889f5ee6bcc917f07f450307c0ebe34a0cd057ed1516425` (`rss <= 56.23 MiB`).
  - Selftest (`-I -B`, `-I -O -B`, `-I -B -W error`): **PASS**, bit-identical stdout + `canonical_sha256 = 04e7182ac618290c3a95c853483bff63461702a194795d7e672f3c4444573e3d` (`rss <= 53.50 MiB`).
- **`REPORT.md <-> results.json` Programmatic Parity:** **PASS** (`226 / 226` exact numeric values verified).
- **`aletheia audit-check` (`.lake`/`__pycache__` cleaned, `ELF=0`, `PYCACHE=0`):**
  - `audit-check "$HOME/Projects/expedition/studies/p387_h4_had16_lift" --lean-audit --allow-project-import H4Had16Lift --safety-scan --include-host-hygiene --strict-ancestors --scripts "$HOME/Projects/expedition/studies/p387_h4_had16_lift/verify_h4_had16_lift.py"`: **PASS** (`files_scanned=8`, `lean_files_checked=2`, `lean_findings=0`, `safety_findings=0`, `leak_count=0`, `bare_assert=0`, `r4_scripts_passed=1/1`).
- **GPU Re-check Needed:** None for Lean proofs or synthetic CPU benchmark; optional future GPU evaluation of fused `H_4 ⊗ Had.16.3` / `H_4 ⊗ Had.16.3^T` on real `Qwen3.8-27B` / `Gemma-4-31B` checkpoints is queued as a separate follow-up.

| Artifact (`$HOME/Projects/expedition/studies/p387_h4_had16_lift/`) | SHA-256 |
| :--- | :--- |
| `H4Had16Lift.lean` | `bf9c1ff5cedd79e3cd7e43df529d2688cf7706d85b9aaef1d7637db8f2e1b774` |
| `VerifyAxioms.lean` | `63d34255a8a97c0a097cfb412a2722994a10288cba674b208496a90310550168` |
| `lakefile.toml` | `cd75ab64535db5e2ce572d3b7f9df947f2cd0c4c9e9c0490cf5e4b4b5c7f6531` |
| `lake-manifest.json` | `bba5bf67ce7cd51f8bf4450509066fff4c8f9815518eaf96e2ba2b0956e252d2` |
| `lean-toolchain` | `582a63f8f9c5128067b688778c1051cf1464c3ca9d57b9325025c051c29b774a` |
| `verify_h4_had16_lift.py` | `03e993583aac4e4d07b2fb58751b6b80f107cd4eddb9d4417b075a3adcee01c5` |
| `results.json` | `a0d6ae666f63cdddb11dffe9002dff1d78f00d704e895ed997562b6f22669a39` |
| `REPORT.md` | `6dccb8f0eb8075806c409e9302b5ab08fb75ea2d6aded490946fe3420bcb71d8` |
