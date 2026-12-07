# Receipt: `EXP-P387-BW16-HAD16` — Exact `BW_16` / `RM(1,4)`–`RM(2,4)` $\leftrightarrow$ Unnormalized `H_16` Proof & Quantizer Study

- **Worker:** `@p387-bw16-had16` | **Date (UTC):** `2026-12-03` | **Status:** `PASS`
- **Execution Regime:** `CPU_ONLY` (`CUDA_VISIBLE_DEVICES=""`, `PYTHONDONTWRITEBYTECODE=1`, `0` GPU launches, `0` multi-GB weight downloads, `0` edits to sibling repos/ledgers, peak `VmHWM = 54.88 MiB <= 100 MiB`)
- **Novelty & Scope (`Law 4`):** `N0` (Pure-`Init` Lean `4.36.0` mechanization of classical Barnes–Wall / Reed–Muller / Walsh–Hadamard geometry + exact-$\mathbb{Q}$ oracle + `2` exact `SOP-23` mathematical/systems catches on Portal 387 `Selenite-Qwen3.8-27B-Facet` / `GeoRefine` + empirical CPU quantizer verification; `0` fabricated GPU runs).
- **Study Directory:** `$HOME/Projects/expedition/studies/p387_bw16_had16/`

---

## 1. Pure-`Init` Lean `4.36.0` Formalization (`BW16Hadamard.lean`)

- **Toolchain & Manifest:** `leanprover/lean4:v4.36.0`, `lake-manifest.json` `"packages": []` (`0` Mathlib, `0` external deps).
- **Theorems Proved:** **`57 / 57`** public theorems in namespace `BW16Had16`, audited via `VerifyAxioms.lean`:
  - `9` theorems: `0` axioms (`[]`)
  - `19` theorems: `[propext]`
  - `29` theorems: `[propext, Quot.sound]`
  - **`0` `Classical.choice`, `0` `sorryAx`, `0` `Lean.ofReduceBool`, `0` `Lean.trustCompiler`, `0` compiler warnings.**
- **Standalone Kernel Check:**
  - `lake build`: **PASS** (`7/7` jobs, `0` warnings).
  - `leanchecker --fresh BW16Hadamard`: **PASS** (`RC=0`).
  - `leanchecker --fresh VerifyAxioms`: **PASS** (`RC=0`).
- **Key Proved Theorems (Universal over all `Fin 16 → Int`):**
  1. Unnormalized $H_4$, $H_{16} = H_4 \otimes H_4$, and Sloane Class-III `Had.16.3`: symmetry, orthogonality ($H_{16} H_{16}^T = 16 I_{16}$), dyadic involution ($H_{16}(H_{16} x) = 16 x$), inner-product scaling, Parseval energy ($\|H_{16} x\|^2 = 16 \|x\|^2$), and R5 negative control (`perturbed_H4_not_orthog`).
  2. Exact bijection $\pm \mathrm{rows}(H_{16}) \leftrightarrow \mathrm{RM}(1,4) \leftrightarrow \mathrm{GeoRefine}\;\mathrm{D\_RM14\_MASKS}[32]$ under $b = (1 - h)/2$, GF(2) linearity, self-orthogonality ($\mathrm{RM}(1,4) \subset \mathrm{RM}(1,4)^\perp = \mathrm{RM}(2,4)$), weight enumerator (`A_0=1, A_8=30, A_16=1`), $d_{\min}(\mathrm{RM}(1,4)) = 8$, and `Had163_row9_not_in_RM14` (`0x17E8 ∉ RM(1,4)`).
  3. Additive subgroup closure, exact minimum squared norms, and `SOP-23` separation for all three 16D lattices:
     - `Lambda_A(RM(1,4)) = 2 Z^16 + RM(1,4)`: $d_{\min}^2 = 4$, minimal shell = **exclusively** the `32` signed axes $\pm 2 e_k$ (`LambdaA_RM14_minimal_eq_axes`, $\tau = 32$, zero weight-8 coset contribution!).
     - `BW_16^int = 2 D_16 + RM(1,4)`: strict index-2 sublattice of `Lambda_A(RM(1,4))` (`BW16_strict_index2_sublattice`), $d_{\min}^2 = 8$ (`BW16_min_norm_sq`, witnesses `2 e_0 + 2 e_1` & `rm14(1)` -> $\tau = 480 + 3{,}840 = 4{,}320$).
     - `Lambda_A(RM(2,4)) = 2 Z^16 + RM(2,4)`: $d_{\min}^2 = 4$ (`LambdaA_RM24_min_norm_sq`, witnesses `2 e_0` & wt-4 codeword -> $\tau = 32 + 140 \cdot 16 = 2{,}272$).
  4. **Exact Automorphism Convergence & Separation:** $Q_{16} = \frac{1}{4}H_{16}$ is an exact involutive orthogonal automorphism of true `BW_16^int` (`H16_automorphism_BW16`, `H16_automorphism_BW16_involutive`), whereas $Q_{16}$ **breaks** `Lambda_A(RM(1,4))` (`H16_breaks_LambdaA_RM14`: `(H_16 (2 e_0))_0 = 2 ≢ 0 mod 4`).
  5. Exact rational Hermite coding-gain strict chain (`0` axioms): `1 (Z^16) < 1024 (Lambda_A(RM(1,4))) < 16384 (D_16) < 65536 (E_8^2) < 4194304 (Lambda_A(RM(2,4))) < 16777216 (BW_16)`, plus `128x` center-density ratio, `135x` kissing-number ratio, and `1/16 = 0.0625 bpw` parity rate.

---

## 2. Exact `SOP-23` Catches on Portal 387 (`Selenite` / `GeoRefine`)

1. **Formula Conflation (`PORTAL_386_389_REPORT.md:52` & GeoRefine decoder):** `2 Z^16 + RM(1,4)` is **Construction A** of $\mathrm{RM}(1,4)$, **NOT** Barnes–Wall $\mathrm{BW}_{16} = \Lambda_{16}$ (nor is `2 Z^16 + RM(2,4)`). True $\mathrm{BW}_{16}^{\mathrm{int}} = 2 D_{16} + \mathrm{RM}(1,4)$ adds the single parity bit $\sum_{j=0}^{15} z_j \equiv 0 \pmod 2$. Dropping that bit collapses packing density by **$128\times$** (`1/16 → 1/2048`, `4x` worse than $D_{16}$), kissing number by **$135\times$** (`4320 → 32`), coding gain by **$-2.6340\text{ dB}$**, and breaks $\frac{1}{4}H_{16}$ automorphism invariance. Yet by **packing-vs-quantization duality** ($\Lambda_A(\mathrm{RM}(1,4))^* = \frac{1}{2}\Lambda_A(\mathrm{RM}(2,4))$), `Lambda_A(RM(1,4))` retains near-`BW_16` Voronoi NSM (`G = 0.06958`, `+0.783 dB` vs `Z^16`, beating `E_8^2` `0.07150` and `Lambda_A(RM(2,4))` `0.06988`, and trailing true `BW_16` `0.06818` by only `0.088 dB`).
2. **Selenite Receipt Parity-Free Delta (`5.4726 - 5.4103 = 0.0623 ≈ 1/16 = 0.0625 bpw`):** Proves `Pure_BW16` offline encoding enforces $D_{16}$ parity (`2 D_16 + RM(1,4)`), while the `"parity-free"` `.glcu` stream & `glc_uni_core.c` / `glc_uni_kernels.cu` decoders widen the ambient lattice to `2 Z^16 + RM(1,4)` without runtime parity validation (`+209.4 MB` on text weights).

---

## 3. Exact-$\mathbb{Q}$ Oracle & 5-Seed CPU Quantizer Benchmark (`verify_bw16_had16.py`)

- **Exact-$\mathbb{Q}$ Oracle (`int`/`Fraction`, zero shared code with Lean):** Verified `H_4`/`H_16`/`H_64` orthogonality & exact `FWHT16`/`FWHT64` butterfly parity, `RM(1,4)` & `RM(2,4)` full weight enumerators + exact MacWilliams duality, `Had.16.3` rows `0..8 ∈ RM(1,4)` / `0..15 ∈ RM(2,4)` (non-automorphism of `BW_16`), exact $\mathbb{Q}$ determinants for all 7 lattices, and exact unimodular `Q_16(BW_16^int)` (`|det U| = 1`).
- **5-Seed CPU Quantizer Summary (`64×64`, `f64`, exact CVP, `54.88 MiB` peak VmHWM, `9.545s`):**
  - **Voronoi NSM `G(Lambda)` (`n=4096`):** `BW_16 = 0.06818 (+0.872 dB)` < `Lambda_A(RM(1,4)) = 0.06958 (+0.783 dB)` < `Lambda_A(RM(2,4)) = 0.06988 (+0.765 dB)` < `E_8^2 = 0.07150 (+0.665 dB)` < `Z^16 = 0.08341`.
  - **Gaussian Matched-Covolume (~4 bpw):** `BW_16 = 23.34 dB` (exact 6-decimal identity between `none` and `fwht16` confirming `H16_automorphism_BW16`!; `23.37 dB` under `had16_3`) > `Lambda_A(RM(1,4)) = 23.30` > `Lambda_A(RM(2,4)) = 23.26` > `E_8^2 = 23.14` > `Z^16 = 22.47`; R5 Haar-orthogonal null span `<0.04 dB`.
  - **Heavy-Tail Outlier Clipped 4-Bit (`Student-t df=3` + 2 persistent outlier channels + 1% `12–18σ` spikes):**
    - `BW_16`: `none = 13.08 dB` (`out=0.473`, `ww=0.7189`) -> `fwht16 = 20.83 dB` (`+7.75 dB`) / `had16_3 = 20.77 dB` (`+7.69 dB`) -> **`fwht64_gsr64 = 22.27 dB` (`+9.19 dB`, `out=0.056`, `ww=0.2699`, `cos=0.99704`)**.
    - Under `fwht64_gsr64`: `BW_16 (22.27 dB, 4.125 bpw)` beats `Lambda_A(RM(1,4)) (22.25 dB, 4.1875 bpw)`, `Lambda_A(RM(2,4)) (22.13 dB)`, `E_8^2 (22.02 dB)`, `INT4 (21.40 dB)`, and `NVFP4 (19.99 dB, 4.50 bpw)`.
    - **Honest `N0` finding:** Block-16 `Had.16.3` loses `-1.50 dB` to 64-dim `GSR-64` on persistent cross-block outlier channels, pointing directly to 64-dim Kronecker $H_4 \otimes \mathrm{Had.16.3}$ for future GPU follow-up.

---

## 4. Verification Gates & Artifact SHA-256 Digests

- **`3x -I` Parity (`$HOME/.venvs/aletheia-gpu/bin/python3`):**
  - `-I -B` (full 5-seed + `--write-json`): **PASS** (`canonical_sha256=6fbfa5cc1c4d7cb552759be278fcff7a79c006d4934429f399de6e04ae1f26f1`, `rss=54.88 MiB`, `wall=9.545s`).
  - `-I -O -B --selftest` & `-I -B -W error --selftest`: **PASS**, bit-identical `canonical_sha256=d5226632983468bc76e2503427f10969dca794da557a5113fb01c68c1f0cca0d` (`rss <= 65.39 MiB`).
- **`aletheia audit-check` (`.lake`/`__pycache__` cleaned, `ELF=0`, `PYCACHE=0`):**
  - `audit-check "$HOME/Projects/expedition/studies/p387_bw16_had16" --lean-audit --allow-project-import BW16Hadamard --safety-scan --include-host-hygiene --strict-ancestors`: **PASS** (`files_scanned=8`, `lean_files_checked=2`, `lean_findings=0`, `safety_findings=0`, `leak_count=0`, `bare_assert=0`, `crlf=0`).
- **GPU Re-check Needed:** None for algebraic proofs or synthetic CPU benchmark; optional future live-GPU evaluation of `H_4 (x) Had.16.3 + BW_16` on real `Qwen3.8-27B` checkpoints remains out-of-scope for this CPU-only study.

| Artifact (`$HOME/Projects/expedition/studies/p387_bw16_had16/`) | SHA-256 |
|---|---|
| `BW16Hadamard.lean` | `a5f6628ec43e3502189ce6fce4c4fb7a6cfe9e8e293d97231b80e626a81a2e81` |
| `VerifyAxioms.lean` | `76e18547c4c5d6b9f93d9ea0fd3cee8c0c9098f16687671b27ef032fecddf5df` |
| `lakefile.toml` | `2895b926af62b742af2cf339fa27ddb901b3f015735487faafe2d8c51a80f6ae` |
| `lake-manifest.json` | `ab9757afde19c824695cbace505fe437d3541ab8a337a000cb5c9e39942b801d` |
| `lean-toolchain` | `582a63f8f9c5128067b688778c1051cf1464c3ca9d57b9325025c051c29b774a` |
| `verify_bw16_had16.py` | `5e34068d83b3b59ad4964efcf9858b9dbbad23cef1ed8660a8bc958d991b7736` |
| `results.json` | `c717263901fe80c028392fad0d68e3cc4d79a6918f70c13e1b36504bfb6297e7` |
| `REPORT.md` | `90709cc0f2a383576f5e092812a0a66283b7a8180f91e9dda9e26f578a3cf871` |
