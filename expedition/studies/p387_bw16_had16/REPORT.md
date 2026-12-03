# `EXP-P387-BW16-HAD16` — Exact Barnes–Wall $\mathrm{BW}_{16}$ / $\mathrm{RM}(1,4)$–$\mathrm{RM}(2,4)$ $\leftrightarrow$ Unnormalized $H_{16}$ Proof & Quantizer Study

- **Study ID:** `EXP-P387-BW16-HAD16`
- **Execution Regime:** `CPU_ONLY` (`CUDA_VISIBLE_DEVICES=""`, `PYTHONDONTWRITEBYTECODE=1`, `0` GPU launches, `0` multi-GB weight downloads, in-script default single-thread BLAS pin, peak `VmHWM = 59.66 MiB <= 100 MiB` with zero external env overrides)
- **Novelty & Audit Classification (`Law 4` / `SOP-23`):** **`N0`** (classical Conway–Sloane / Barnes–Wall / Reed–Muller lattice geometry newly mechanized in zero-Mathlib Pure-`Init` Lean `4.36.0` + exact-$\mathbb{Q}$ LLL/Fincke–Pohst oracle & CVP ground-truth suite + **`2` exact `SOP-23` mathematical/systems catches** on Portal 387 `Selenite-Qwen3.8-27B-Facet` / `GeoRefine` + **honest negative/refinement finding** on block-16 `Had.16.3` vs 64-dim `GSR-64` under cross-block outliers)

---

## 1. Executive Summary & Exact `SOP-23` Mathematical Catches

This study formally proves and empirically benchmarks the exact operator convergence linking **Portal 387** (`Tsotchke-Corporation/Selenite-Qwen3.8-27B-Facet @ 895215b92f8aefd9a408dbe64ff3b4a6dbdc6a31` & `Tsotchke-Corporation/GeoRefine` `release/v1.1.1 @ dde862b4e0d69da1a33f02e07cd6b8b6eda5421c`, Apache-2.0), **`transverse-interp`** (unnormalized $H_4$, $H_{16} = H_4 \otimes H_4$, Sloane `Had.16.3`, and $W_{\mathrm{white}}$ ZCA gauge), **`wc-opti`** (`OptiEquiv.lean`), and **`SiliQuant`/`incentre-lattices`**.

### Key `SOP-23` Catch #1 — `2 Z^16 + RM(1,4)` Is **NOT** the Barnes–Wall Lattice $\mathrm{BW}_{16} = \Lambda_{16}$

Inspecting `GeoRefine` (`release/v1.1.1 @ dde862b4e0d69da1a33f02e07cd6b8b6eda5421c`) `glc-uni-runtime/glc_uni_core.c:15-20, 513-520` (`GLC_RM14_MASKS[32]`, `sha256:a7b7f07d61131e52...`) and `cuda_hip/glc_uni_kernels.cu:11-16, 101-125, 292-302` (`D_RM14_MASKS[32]`, `sha256:08ed3175025651aa...`) reveals that `GeoRefine`'s runtime decoder reconstructs every 16-element weight block as:
$$\mathrm{coord}[j] = 2\, z_j + \bigl((\mathrm{D\_RM14\_MASKS}[\mathrm{cid} \mathbin{\&} 31] \gg j) \mathbin{\&} 1\bigr), \qquad z_j \in \mathbb{Z}\;(\texttt{int8\_t},\text{ unconstrained on decode}).$$

1. **Exact Bijection Confirmed:** The 32 literal masks `D_RM14_MASKS[0..31]` (`GLC_RM14_MASKS[0..31]`, `0x0000..0x9669`) are **bit-for-bit identical** (in exact natural index order!) to the 32 codewords of first-order Reed–Muller $\mathrm{RM}(1,4) = [16, 5, 8]_2$, and **biject identically** with the 32 signed rows $\{\pm \mathrm{row}_r(H_{16}) : 0 \le r < 16\}$ of unnormalized $H_{16} = H_4 \otimes H_4$ via $b = (1 - h)/2$ (`H16_signedRows_biject_RM14`, `geoRefineMasks_eq_RM14`).
2. **Formula Conflation Caught (`PORTAL_386_389_REPORT.md:52` & ambient decoder set):** With unconstrained $z \in \mathbb{Z}^{16}$, the lattice represented by `glc_uni_core.c` / `glc_uni_kernels.cu` is **Construction A** of $\mathrm{RM}(1,4)$:
   $$\Lambda_A(\mathrm{RM}(1,4)) = 2\mathbb{Z}^{16} + \mathrm{RM}(1,4),$$
   which is **strictly NOT** the Barnes–Wall lattice $\mathrm{BW}_{16} = \Lambda_{16}$! Nor is Construction A of the dual extended Hamming code $\mathrm{RM}(2,4) = \mathrm{RM}(1,4)^\perp = [16, 11, 4]_2$ ($\Lambda_A(\mathrm{RM}(2,4)) = 2\mathbb{Z}^{16} + \mathrm{RM}(2,4)$, kissing number $2{,}272$, $\gamma^{16} = 2^{22}$) equal to $\mathrm{BW}_{16}$.
3. **What True $\mathrm{BW}_{16}$ Actually Is:** True Barnes–Wall $\mathrm{BW}_{16}$ (unscaled integral model) is **Construction B** on $\mathrm{RM}(1,4)$, adding **one single parity bit** $\sum_{j=0}^{15} z_j \equiv 0 \pmod 2$ ($z \in D_{16}$, equivalently $\sum_{j=0}^{15} v_j \equiv 0 \pmod 4$):
   $$\mathrm{BW}_{16}^{\mathrm{int}} = 2 D_{16} + \mathrm{RM}(1,4) \;\subsetneq\; 2\mathbb{Z}^{16} + \mathrm{RM}(1,4) = \Lambda_A(\mathrm{RM}(1,4)), \qquad \bigl[\Lambda_A(\mathrm{RM}(1,4)) : \mathrm{BW}_{16}^{\mathrm{int}}\bigr] = 2.$$
   Rescaling by $1/\sqrt{2}$ recovers the canonical even Barnes–Wall lattice $\Lambda_{16} = \frac{1}{\sqrt{2}}\mathrm{BW}_{16}^{\mathrm{int}}$ ($d_{\min}^2 = 4$, $\operatorname{vol} = 16$, even, $\det(\mathrm{Gram}) = 256$, $\tau = 4{,}320$, $\gamma = 2\sqrt{2}$). Its dual is the two-level $\mathrm{RM}(2,4)$ tower $4(\mathrm{BW}_{16}^{\mathrm{int}})^* = 4\mathbb{Z}^{16} + 2\,\mathrm{RM}(2,4) + \mathrm{RM}(0,4)$ ($\tau = 2{,}272 + 2{,}048 = 4{,}320$, $\gamma = 2\sqrt{2}$), which is similar ($\times\sqrt{2}$) to $\mathrm{BW}_{16}^{\mathrm{int}}$.
4. **Catastrophic Packing Collapse vs. Quantization Duality Paradox:**
   - **Sphere packing collapses when the single parity bit is dropped:** Minimum squared norm drops $8 \to 4$; kissing number collapses **$135\times$** ($4{,}320 \to 32$, exclusively $\pm 2 e_k$ with **zero** contribution from the 30 weight-8 $\mathrm{RM}(1,4)$ cosets, proved universally in `LambdaA_RM14_minimal_eq_axes`!); center density collapses **$128\times$** ($2^{-4} \to 2^{-11}$, even **$4\times$ less dense than $D_{16}$** and **$8\times$ less dense than $E_8 \oplus E_8$**!); and nominal coding gain drops **$-2.6340\text{ dB}$** ($+4.5154\text{ dB} \to +1.8814\text{ dB}$).
   - **Exact $H_{16}$ automorphism breaks:** Orthogonal $Q_{16} = \frac{1}{4}H_{16}$ is an **exact involutive automorphism** of true $\mathrm{BW}_{16}^{\mathrm{int}}$ ($H_{16}(\mathrm{BW}_{16}^{\mathrm{int}}) = 4\,\mathrm{BW}_{16}^{\mathrm{int}}$, proved universally via `H16_automorphism_BW16` + `H16_automorphism_BW16_involutive` and verified in $\mathbb{Q}$ with $|\det U| = 1$), whereas $Q_{16}(2 e_0) = \frac{1}{2}\mathbf{1} \notin \mathbb{Z}^{16}$ breaks $\Lambda_A(\mathrm{RM}(1,4))$ (`H16_breaks_LambdaA_RM14`).
   - **Steelman discovery — why `Lambda_A(RM(1,4))` STILL quantizes well:** Quantization MSE is governed by Voronoi normalized second moment $G(\Lambda)$ (deep holes / dual packing density $\Lambda^*$). Because $\Lambda_A(\mathrm{RM}(1,4))^* = \frac{1}{2}\Lambda_A(\mathrm{RM}(2,4))$ has dense dual packing ($\tau^* = 2{,}272$, $\gamma^* = 2^{11/8}$), $\Lambda_A(\mathrm{RM}(1,4))$ achieves $G = 0.06915 \pm 0.00007$ (`+0.8103 dB` over exact $\mathbb{Z}^{16}$, `n=16,384`), decisively outperforming both $E_8 \oplus E_8$ (`0.07159 ± 0.00009`, `+0.6596 dB`) and its own dual $\Lambda_A(\mathrm{RM}(2,4))$ (`0.06967 ± 0.00008`, `+0.7778 dB`; `4.76σ` separation), and sitting only `0.055 dB` behind isodual true $\mathrm{BW}_{16}$ (`0.06829 ± 0.00007`, `+0.8649 dB`, Conway–Sloane exact `0.068299`).

### Key `SOP-23` Catch #2 — Forensic Audit of Selenite's `0.0623 ≈ 1/16 bpw` Parity-Free Overhead

Directly parsing the vendored Apache-2.0 upstream metadata receipt [`vendor/selenite_trackb_lossless_5p5bpw_sae64_receipt.json`](vendor/selenite_trackb_lossless_5p5bpw_sae64_receipt.json) (`41,624 B`, exact SHA-256 `6cebd32db93132150aa995fbf2da3da4cc5bb47df5e8238a8166a7d9118e146a` matching upstream `SHA256SUMS` at `Tsotchke-Corporation/Selenite-Qwen3.8-27B-Facet @ 895215b92f8aefd9a408dbe64ff3b4a6dbdc6a31`, also summarized in `PORTAL_386_389_REPORT.md:52`):
- `avg_bpw_packed = 5.4103` (`text_gb_packed = 18.2072 GB`)
- `avg_bpw_parity_free = 5.4726` (`text_gb_parity_free = 18.4166 GB`)
- Exact vendored receipt differences:
  - Rate overhead: $5.4726 - 5.4103 = \mathbf{0.0623\text{ bpw}}$ (`623/10000`), which differs from the exact index-2 parity bit $\frac{\log_2 [\Lambda_A(\mathrm{RM}(1,4)) : \mathrm{BW}_{16}^{\mathrm{int}}]}{16} = \frac{1}{16} = \mathbf{0.0625\text{ bpw}}$ by `0.0002 bpw` (`1/5000`, `0.32%` relative — within 4-decimal receipt rounding, unquantized-tensor weighting, and entropy-coding granularity).
  - Footprint overhead: $18.4166 - 18.2072 = \mathbf{0.2094\text{ GB}} = \mathbf{209.4\text{ MB}}$ on text weights.

This observed `+0.0623 bpw` (`+209.4 MB`) gap is **consistent with** Selenite's offline `Pure_BW16` encoder enforcing the $D_{16}$ parity constraint $\sum z_j \equiv 0 \pmod 2$ (true $\mathrm{BW}_{16}$), while the `"parity-free"` `.glcu` stream & `glc_uni_core.c` / `glc_uni_kernels.cu` decoders widen the ambient representable set to $\Lambda_A(\mathrm{RM}(1,4)) = 2\mathbb{Z}^{16} + \mathrm{RM}(1,4)$ without verifying $\sum z_j \equiv 0 \pmod 2$ on decode (leaving 1-bit parity corruption undetected at runtime, while README prose glosses `BW16` as *"block-width 16"*).

---

## 2. Pure-`Init` Lean `4.36.0` Formalization (`BW16Hadamard.lean`)

- **Project:** Standalone Pure-`Init` Lean `4.36.0` (`lean-toolchain = leanprover/lean4:v4.36.0`, `lake-manifest.json` `"packages": []`, `0` `Mathlib`).
- **Artifacts:** [`BW16Hadamard.lean`](BW16Hadamard.lean) (`1,748` lines, `sha256:cb93aa9fc60ec4d0...`), [`VerifyAxioms.lean`](VerifyAxioms.lean) (`65` lines, `sha256:48f7f8b3ff188835...`).
- **Verification:**
  - `lake build`: **PASS** (`7/7` jobs, `0` errors, `0` warnings).
  - `#print axioms` (`VerifyAxioms.lean`): **`58 / 58` public theorems PASS** — `9` zero-axiom (`[]`), `19` `[propext]`, `30` `[propext, Quot.sound]`; **`0` `Classical.choice`, `0` `sorryAx`, `0` `Lean.ofReduceBool`, `0` `Lean.trustCompiler`**.
  - Standalone kernel check: `leanchecker --fresh BW16Hadamard` **PASS** (`RC=0`) and `leanchecker --fresh VerifyAxioms` **PASS** (`RC=0`).
  - Static audit: `aletheia audit-check --lean-audit --allow-project-import BW16Hadamard --safety-scan --include-host-hygiene --strict-ancestors` **PASS (`0` findings, `0` notices)**.

| Section | Core Public Theorems (`58` Total) | Scope & Axioms |
|---|---|---|
| **1–2. Unnormalized $H_4, H_{16}, \mathrm{Had.16.3}$** | `H16_eq_kron_H4`, `H4_symm`, `H16_symm`, `H4_orthog`, `H16_orthog`, `H16_orthog_left`, `H4_involution_dyadic`, `H16_involution_dyadic`, `H4_inner_scale4`, `H4_parseval_norm_sq`, `H16_inner_scale16`, `H16_parseval_norm_sq`, `perturbed_H4_not_orthog` (R5 neg control), `Had163_orthog`, `Had163_orthog_left`, `Had163_parseval_norm_sq` | Universal over all `Fin 4 → Int` & `Fin 16 → Int`; `<= [propext, Quot.sound]` |
| **3. $\pm H_{16} \leftrightarrow \mathrm{RM}(1,4) \leftrightarrow$ GeoRefine** | `hadToBitInt_*`, `bitToHadInt_*`, `bit_had_roundtrip`, `had_bit_roundtrip`, `H16_signedRows_biject_RM14`, `RM14_biject_signedH16Rows`, `geoRefineMasks_eq_RM14`, `RM14_injective`, `RM14_zero`, `RM14_xor_closed`, `RM14_weight_cases`, `RM14_weight_enumerator` (`1/30/1`), `RM14_min_distance` (`d_min = 8`), `RM14_self_orthogonal`, `Had163_row9_not_in_RM14` | Exact across all `32 × 16` entries; `<= [propext, Quot.sound]` |
| **4. Lattice Subgroup Closure** | `LambdaA_RM14_{zero,neg,add}`, `BW16_{zero,neg,add,int_mul}`, `InBW16_iff_mod2_and_sum_mod4`, `LambdaA_RM24_{zero,neg,add}`, `LambdaA_RM14_subset_RM24` | Universal over all `v : Fin 16 → Int`; `BW16_add` uses `RM14_self_orthogonal` |
| **5. Min-Norm & `SOP-23` Shell Separation** | `LambdaA_RM14_normSq_mod4`, `LambdaA_RM14_nonzero_coset_normSq_ge_8`, `LambdaA_RM14_min_norm_sq` (`4`), `LambdaA_RM14_minimal_eq_axes` (`tau = 32`), `BW16_strict_index2_sublattice`, `BW16_min_norm_sq` (`8`, both `2 D_16` & wt-8 witnesses), `LambdaA_RM24_min_norm_sq` (`4`, both `2 e_0` & wt-4 witnesses) | Universal over all `v : Fin 16 → Int` (infinitely many integer vectors) |
| **6. $Q_{16} = \frac{1}{4}H_{16}$ Automorphism** | `H16_automorphism_BW16` (inclusion), `H16_automorphism_BW16_involutive` (bijectivity/involution), `H16_breaks_LambdaA_RM14` | Universal over all `v ∈ BW_16^int`; constructive `D_16` closed-form expansion |
| **7. Exact Hermite $\gamma^{16}$ & Ratios** | `hermite_gamma16_exact_values`, `hermite_gamma16_strict_chain`, `BW16_vs_LambdaRM14_exact_ratios` | `0` axioms (`[]`); exact `Nat` checks anchored to §5 `d_min^2` & §3 exact-$\mathbb{Q}$ oracle |

---

## 3. Exact-$\mathbb{Q}$ Oracle & Complete 16D Lattice Hierarchy (`verify_bw16_had16.py`)

Zero-shared-code exact `int` / `fractions.Fraction` verification (`canonical_sha256 = 81bd2fe18017589285d37df04294fe3be8f823bf1f883045fac866e4cf3bf43b`) independently verifies:
- `H_4`, `H_16`, `H_64` symmetry & orthogonality, exact `FWHT16` / `FWHT64` butterfly parity, and exact Parseval identities.
- `RM(1,4)` (`32` codewords, WE `{0: 1, 8: 30, 16: 1}`), `RM(2,4)` (`2,048` codewords, WE `{0: 1, 4: 140, 6: 448, 8: 870, 10: 448, 12: 140, 16: 1}`), exhaustive verification that the 11 RREF monomial rows generate all `2,048` codewords of `RM(2,4)`, plus exact **MacWilliams duality** $W_{\mathrm{RM}(2,4)}(x, y) = \frac{1}{32} W_{\mathrm{RM}(1,4)}(x+y, x-y)$ in $\mathbb{Q}$.
- **Sloane `Had.16.3` code structure:** Rows `0..8` lie in `RM(1,4)`, rows `9..15` lie in `RM(2,4) \ RM(1,4)` (verified: all 16 rows `0..15` lie in `RM(2,4)`), and `(1/4) Had.16.3` does **not** preserve `BW_16^int`.
- **Exhaustive Exact-$\mathbb{Q}$ Lattice Invariants (ALL 7 Lattices):** Exact basis determinants via pivoting Gauss–Jordan over $\mathbb{Q}$, verified unimodular LLL reduction ($|\det U| = 1$, $U B = B_{\mathrm{LLL}}$) + exact Gram–Schmidt orthogonality, and **exhaustive exact-$\mathbb{Q}$ Fincke–Pohst shortest-vector & minimal-shell enumeration** (zero floats, zero hardcoded/un-searched `d_min^2` or `tau` constants, cross-checked against combinatorial RM formulas plus an R5 stretched-$\mathbb{Z}^{16}$ negative control yielding `tau = 30 != 32`).
- Exact `Q_16` unimodular automorphism check on `BW_16^int` (`U ∈ GL(16, Z)`, `|det U| = 1`), and exact dual pairing $B_{\mathrm{BW}_{16}} B_{4\mathrm{BW}_{16}^*}^T \in 4\mathbb{Z}^{16\times 16}$.

| 16D Lattice $\Lambda$ | $\operatorname{vol}(\Lambda)$ | $d_{\min}^2$ *(Fincke–Pohst)* | Kissing $\tau$ *(Fincke–Pohst nodes)* | Exact $\gamma(\Lambda)^{16}$ | Packing Gain vs $\mathbb{Z}^{16}$ | Center Density $\delta$ | Voronoi $G(\Lambda)$ (`n=16,384`) | Shaping Gain vs exact $\mathbb{Z}^{16}$ |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| $\mathbb{Z}^{16}$ | $1$ | $1$ | $32$ (`153`) | $1$ | `+0.0000 dB` | $1/65536$ | `0.08325 ± 0.00015` | `+0.0043 dB` *(theory `0.0000 dB`, `1/12`)* |
| **$\Lambda_A(\mathrm{RM}(1,4)) = 2\mathbb{Z}^{16}+\mathrm{RM}(1,4)$** *(GeoRefine decoder)* | $2^{11}=2048$ | $4$ | **$32$** (`564`) | **$2^{10}=1024$** | **`+1.8814 dB`** | **$1/2048$** | **`0.06915 ± 0.00007`** | **`+0.8103 dB`** |
| $D_{16}$ | $2$ | $2$ | $480$ (`1,470`) | $2^{14}=16384$ | `+2.6340 dB` | $1/512$ | — | — |
| $E_8 \oplus E_8$ | $1$ | $2$ | $480$ (`1,697`) | $2^{16}=65536$ | `+3.0103 dB` | $1/256$ | `0.07159 ± 0.00009` | `+0.6596 dB` |
| $\Lambda_A(\mathrm{RM}(2,4)) = 2\mathbb{Z}^{16}+\mathrm{RM}(2,4)$ *(dual of GeoRefine)* | $2^5=32$ | $4$ | $2{,}272$ (`7,721`) | $2^{22}=4194304$ | `+4.1392 dB` | $1/32$ | `0.06967 ± 0.00008` | `+0.7778 dB` |
| **True $\mathrm{BW}_{16}^{\mathrm{int}} = 2 D_{16} + \mathrm{RM}(1,4)$** | **$2^{12}=4096$** | **$8$** | **$4{,}320$** (`15,839`) | **$2^{24}=16777216$** | **`+4.5154 dB`** | **$1/16$** | **`0.06829 ± 0.00007`** | **`+0.8649 dB`** |
| Dual tower $4(\mathrm{BW}_{16}^{\mathrm{int}})^* = 4\mathbb{Z}^{16}+2\mathrm{RM}(2,4)+\mathrm{RM}(0,4)$ | $2^{20}$ | $16$ | $4{,}320$ (`14,115`) | $2^{24}=16777216$ | `+4.5154 dB` | $1/16$ | *(similar $\times\sqrt{2}$ to $\mathrm{BW}_{16}$)* | `+0.8649 dB` |

---

## 4. Runtime CVP Ground-Truth Suite & Multi-Seed CPU Quantizer Benchmark (`5` Seeds, `64×64`, `59.66 MiB` Peak RSS)

- **Fail-Closed Exact CVP Verification (`run_cvp_verification_tests`):** Every one of the `5` CVP decoders (`D16`, `E8xE8`, `LambdaA_RM14`, `BW16_int`, `LambdaA_RM24`) passes:
  1. `64` exact fixed-point checks (`dec(v) == v`, zero residual across all `16` basis rows, `-row`, `16` pairwise sums, and `16` random integer linear combinations);
  2. `16` open Voronoi-ball perturbation checks (`||eps|| = 0.45 d_min < d_min/2` recovers `v` identically) + `16` translation-equivariance checks;
  3. `256` continuous `float64` Gaussian membership checks + `32` exact-$\mathbb{Q}$ basis-integrality proofs (`y B^{-1} ∈ Z^{16}`);
  4. **`180` exact-$\mathbb{Q}$ Fincke–Pohst global CVP optimality proofs** (`32` random dyadic + `4` continuous `float64` Gaussian vectors per decoder, confirming **zero** strictly closer lattice points exist anywhere in $\mathbb{Z}^{16} B$);
  5. **`3` R5 negative controls:** (`A`) adding `2 e_0` to `16` `BW_16^int` points is rejected `16/16` by `_is_in_bw16_int` and accepted `16/16` by `_is_in_lambda_a_rm14`; (`B`) shifting an optimal decoded point by a shortest nonzero lattice vector is proved strictly suboptimal by Fincke–Pohst on `5/5` lattices; (`C`) substituting parity-free `_cvp_lambda_a_rm14` for `_cvp_bw16_int` triggers `35/64` `BW_16` membership violations.
- **Benchmark Regime & Parity:** All runs executed in `float64` across `5` deterministic seeds (`101, 202, 303, 404, 505`), passing full 5-seed `3x -I` parity (`-I -B`, `-I -O -B`, `-I -B -W error`, bit-identical `canonical_sha256`, peak `VmHWM <= 66 MiB <= 100 MiB` with zero external BLAS env pins).

### 4.1 Matched-Covolume High-Rate Regime (Exact Lattice Geometry Isolation, Nominal `4.0 bpw` Lattices / `4.5 bpw` `NVFP4`*)

| Distribution | Rotation | `INT4 (Z^16)` (`4.0 bpw`) | `NVFP4 (E2M1)` (`4.5 bpw`*) | `E_8^2` (`4.0 bpw`) | `Lambda_A(RM(1,4))` (`4.0 bpw`) | **True `BW_16`** (`4.0 bpw`) | `Lambda_A(RM(2,4))` (`4.0 bpw`) |
|---|---|---:|---:|---:|---:|---:|---:|
| **Gaussian** | `none` | `22.47 dB` (`ww=0.2466`) | `20.52 dB` (`ww=0.3010`) | `23.14 dB` (`ww=0.2251`) | `23.30 dB` (`ww=0.2158`) | **`23.34 dB`** (`ww=0.2191`) | `23.26 dB` (`ww=0.2209`) |
| **Gaussian** | `fwht16` | `22.52 dB` | `20.51 dB` | `23.16 dB` | `23.28 dB` | **`23.34 dB`** *(exact auto!)* | `23.29 dB` |
| **Gaussian** | `had16_3` | `22.50 dB` | `20.51 dB` | `23.11 dB` | `23.31 dB` | **`23.37 dB`** (`ww=0.2167`) | `23.28 dB` |
| **Gaussian** | `fwht64_gsr64` | `22.52 dB` | `20.46 dB` | `23.18 dB` | `23.31 dB` | **`23.34 dB`** | `23.25 dB` |
| **R5 Orthog Null** | `none` / `fwht16` / `had16_3` / `fwht64` | `22.46–22.51 dB` | `20.47–20.52 dB` | `23.13–23.16 dB` | `23.29–23.32 dB` | **`23.34–23.37 dB`** *(span `0.032 < 0.04 dB`)* | `23.24–23.30 dB` |

*\*Rate-accounting footnote (`P2-10`): `NVFP4 (E2M1)` uses an idealized unquantized `float64` block-16 scale (`amax / 6`, nominal `4.50 bpw = 4b + 8b/16` rather than `E4M3`), while `4.0` / `4.125` / `4.1875 bpw` denote nominal format budgets (`4b + 8b/64`, plus `+1/16 bpw` parity-free bit for `Lambda_A(RM(1,4))`) rather than measured empirical output entropy.*

> **Direct Empirical Confirmation of `H16_automorphism_BW16`:** In the unclipped matched-covolume regime, true `BW_16` yields **identical** 6-decimal-place SQNR, outlier MSE, cosine similarity, and $W_{\mathrm{white}}$ error under `none` and `fwht16` on both Gaussian (`23.337559 dB`, `out=0.005726`, `cos=0.997691`, `ww=0.219112`) and heavy-tailed outlier matrices (`23.346839 dB`, `out=0.042947`, `ww=0.225399`), because $Q_{16} = \frac{1}{4}H_{16}$ maps $\mathrm{BW}_{16}^{\mathrm{int}}$ bijectively onto itself; by contrast, `Lambda_A(RM(1,4))` shifts (`23.302708 dB` vs `23.284433 dB`) because $Q_{16}$ breaks $\Lambda_A(\mathrm{RM}(1,4))$.

### 4.2 Realistic Clipped 4-Bit Budget (`heavy_tail_outlier`: Student-$t$ $\nu=3$ + 2 Persistent Outlier Channels + 1% `12–18σ` Spikes)

| Rotation | `INT4 (Z^16)` (`4.125 bpw`) | `NVFP4 (E2M1)` (`4.50 bpw`*) | `E_8^2` (`4.125 bpw`) | `Lambda_A(RM(1,4))` (`4.1875 bpw`) | **True `BW_16`** (`4.125 bpw`) | `Lambda_A(RM(2,4))` (`4.125 bpw`) |
|---|---:|---:|---:|---:|---:|---:|
| `none` | `13.35 dB` (`out=0.118`, `ww=0.7153`) | `21.17 dB` (`out=0.137`, `ww=0.2923`) | `13.12 dB` (`out=0.203`, `ww=0.7226`) | `13.13 dB` (`out=0.702`, `ww=0.7251`) | `13.08 dB` (`out=0.473`, `ww=0.7189`) | `13.08 dB` (`out=0.705`, `ww=0.7178`) |
| `fwht16` | `20.01 dB` (`out=0.070`, `ww=0.3385`) | `19.49 dB` (`out=0.219`, `ww=0.3489`) | `20.56 dB` (`out=0.065`, `ww=0.3210`) | `20.75 dB` (`out=0.062`, `ww=0.3085`) | **`20.83 dB`** (`out=0.066`, `ww=0.3049`) | `20.67 dB` (`out=0.063`, `ww=0.3131`) |
| `had16_3` | `20.03 dB` (`out=0.073`, `ww=0.3390`) | `19.45 dB` (`out=0.208`, `ww=0.3510`) | `20.58 dB` (`out=0.071`, `ww=0.3162`) | `20.70 dB` (`out=0.059`, `ww=0.3143`) | **`20.77 dB`** (`out=0.071`, `ww=0.3083`) | `20.67 dB` (`out=0.071`, `ww=0.3120`) |
| **`fwht64_gsr64`** | `21.40 dB` (`out=0.057`, `ww=0.2902`) | `19.99 dB` (`out=0.103`, `ww=0.3201`) | `22.02 dB` (`out=0.050`, `ww=0.2754`) | `22.25 dB` (`out=0.053`, `ww=0.2674`) | **`22.27 dB`** (`out=0.056`, `ww=0.2699`, `cos=0.99704`) | `22.13 dB` (`out=0.048`, `ww=0.2691`) |

*Pre-clip CVP & saturation note (`P2-11`/`P2-15`): In `clipped_4bit_budget`, all lattices share the exact matched cell scale `delta = amax / 7.0`, `step = delta / vol(L)^(1/16)`. Exact CVP is computed pre-clip; rare coordinates exceeding the `±7.5 · vol^(1/16)` Voronoi outer bound are coordinate-clipped (`BW_16`: `clipped_coord_frac = 0.000195`, `clipped_block_frac = 0.003125` [`4/1280` blocks] under `fwht64_gsr64`; `0.000439` / `0.007031` [`9/1280` blocks] under `fwht16`; `0.000000` for `E_8^2`, `Lambda_A(RM(1,4))`, and `Lambda_A(RM(2,4))`). Tightening lattice clipping to `±7.0 · vol^(1/16)` (`results.json:clip_7p0_vol_ablation`) increases `BW_16 + FWHT64` to `22.31 dB` (`22.308593 dB`, `clipped_coord_frac = 0.016895`, `clipped_block_frac = 0.250781`), confirming `+0.87 dB` over `INT4` is conservative.*

### 4.3 Honest `Law 4` Interpretation & Forward Engineering Recommendation

1. **Rotation Dimension Beats Block-16 Basis Choice on Cross-Block Outliers (`N0` Honest Finding):** On group-64 clipped quantization with persistent heavy-tailed outlier channels, 64-dim **`GSR-64` (`FWHT64`)** outperforms both block-16 `FWHT16` (`+1.44 dB`) and block-16 Sloane `Had.16.3` (`+1.50 dB`) because it spreads sparse outliers across `64` coordinates rather than `16`. Thus naively replacing `GSR-64` with block-16 `Had.16.3` at `<= 4.5 bpw` **fails** the `+1.0 dB` swap hypothesis (`-1.50 dB` regression). **Untested follow-up hypothesis:** evaluating a **64-dim Kronecker transform $H_4 \otimes \mathrm{Had.16.3}$** (not benchmarked in `results.json`) is a natural candidate to test whether 64-dim outlier smearing combines constructively with `Had.16.3`'s non-linear class-III mixing and `BW_16` automorphism breaking.
2. **`BW_16 + FWHT64` Dominates Every Baseline:** At `4.125 bpw`, `FWHT64 + true BW_16` (`22.27 dB`, `ww=0.2699`) beats `INT4` (`+0.87 dB`), `NVFP4` (`+2.28 dB` at `-0.375 bpw` lower nominal rate, with `1.85x` lower outlier MSE: `0.102873 / 0.055688 = 1.8473`), `E_8^2` (`+0.25 dB`), `Lambda_A(RM(2,4))` (`+0.14 dB`), and `Lambda_A(RM(1,4))` (`+0.02 dB` raw + `1/16 = 0.0625 bpw` exact rate savings).
3. **Practical Recommendation for `GeoRefine`:** Because `BW_16^int = 2 D_16 + RM(1,4)` is a strict index-2 sublattice of `glc_uni_kernels.cu`'s ambient decoder lattice `2 Z^16 + RM(1,4)`, enforcing $D_{16}$ parity on encode requires **zero kernel decode changes**, while adding a 1-XOR parity check in `glc_uni_core.c` turns silent bitstream corruption into a fail-closed parity check (and recovering the packed stream saves `209.4 MB` per Selenite's vendored receipt).

---

## 5. Artifact Inventory & Reproducible Verification Commands

| File | Role | SHA-256 |
|---|---|---|
| [`BW16Hadamard.lean`](BW16Hadamard.lean) | Pure-`Init` Lean `4.36.0` proofs (`58` public theorems, `0` warnings) | `cb93aa9fc60ec4d008a495aef68b91183a90e67feacd2eb3c45e20cb7bd2e2c3` |
| [`VerifyAxioms.lean`](VerifyAxioms.lean) | Live `#print axioms` audit (`58/58`, `0` `Classical.choice`/`sorryAx`/`ofReduceBool`) | `48f7f8b3ff188835350dadf5ab941ba0fc53db1f3aaeff49c7eba30b958aa33c` |
| [`lakefile.toml`](lakefile.toml) | Standalone Lake manifest (`BW16Hadamard`, `VerifyAxioms`) | `2895b926af62b742af2cf339fa27ddb901b3f015735487faafe2d8c51a80f6ae` |
| [`lake-manifest.json`](lake-manifest.json) | Empty `packages: []` (`0` Mathlib) | `ab9757afde19c824695cbace505fe437d3541ab8a337a000cb5c9e39942b801d` |
| [`lean-toolchain`](lean-toolchain) | `leanprover/lean4:v4.36.0` | `582a63f8f9c5128067b688778c1051cf1464c3ca9d57b9325025c051c29b774a` |
| [`verify_bw16_had16.py`](verify_bw16_had16.py) | Exact-$\mathbb{Q}$ LLL/Fincke–Pohst oracle + 180-proof CVP suite + 5-seed CPU benchmark + programmatic `REPORT.md` parity check | `f97905c988ff1ad40cfccf4fdd22b939bba1e030c619822fcd9c30c6f28e61b2` |
| [`vendor/selenite_trackb_lossless_5p5bpw_sae64_receipt.json`](vendor/selenite_trackb_lossless_5p5bpw_sae64_receipt.json) | Vendored Apache-2.0 Selenite receipt (`895215b9`, matches upstream `SHA256SUMS`) | `6cebd32db93132150aa995fbf2da3da4cc5bb47df5e8238a8166a7d9118e146a` |
| [`results.json`](results.json) | Deterministic JSON metrics (`canonical_sha256: 81bd2fe180175892...`) | `f36c655011c0ed655099a6c9c817ae4cf6956934e0d30485f2c249607276f364` |

### Reproducible Verification Commands (CPU-Only, Zero Env Overrides)

```bash
# 1. Isolated Pure-Init Lean 4.36.0 build, 58-theorem axiom audit, and standalone leanchecker
#    (run inside a fresh scratch copy of lean-toolchain, lakefile.toml, lake-manifest.json,
#     BW16Hadamard.lean, and VerifyAxioms.lean to keep the study directory free of .lake/)
lake build && lake env lean VerifyAxioms.lean && lake env leanchecker --fresh BW16Hadamard && lake env leanchecker --fresh VerifyAxioms

# 2. Full 5-seed 3x -I deterministic parity (zero external BLAS thread pins required)
for flags in "-I -B" "-I -O -B" "-I -B -W error"; do
  env -u OPENBLAS_NUM_THREADS -u OMP_NUM_THREADS -u MKL_NUM_THREADS -u NUMEXPR_NUM_THREADS \
    CUDA_VISIBLE_DEVICES="" HF_HUB_OFFLINE=1 PYTHONDONTWRITEBYTECODE=1 \
    "$HOME/.venvs/aletheia-gpu/bin/python3" $flags verify_bw16_had16.py
done

# 3. Static, Lean, safety, R4 3-mode script parity, and host-hygiene gate
PYTHONPATH="$HOME/Projects/expedition/publish/aletheia-s168-velocity-engine" \
  "$HOME/.venvs/aletheia-gpu/bin/python3" -B -m aletheia audit-check "$HOME/Projects/expedition/studies/p387_bw16_had16" \
  --scripts "$HOME/Projects/expedition/studies/p387_bw16_had16/verify_bw16_had16.py" \
  --lean-audit --allow-project-import BW16Hadamard --safety-scan --include-host-hygiene --strict-ancestors
```
