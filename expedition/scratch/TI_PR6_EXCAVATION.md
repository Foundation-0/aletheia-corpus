# `Moissanite-Labs/transverse-interp` PR `#6` Excavation, Exact-Operator Gram-Schmidt Tomography & Cross-Stack Convergence Maps

- **Target PR:** `Moissanite-Labs/transverse-interp#6` (`43therean-patch-1` -> `main`, commit `ad9bf882206dde22cf8553af22e30057a9315528`, author `43therean`, updated `2026-12-03T09:30:25Z`, title `"do not merge - checkpoint only"`)
- **Execution Discipline:** Strictly **READ-ONLY** on GitHub (`0` comments, `0` pushes, `0` merges, `0` edits; Issue `#2` strictly untouched); CPU-only (`CUDA_VISIBLE_DEVICES=""`, `PYTHONDONTWRITEBYTECODE=1`)
- **Public Visibility Audits (`isPrivate == false`):**
  - `Moissanite-Labs/transverse-interp`: `isPrivate=false` (`MIT`)
  - `Foundation-0/bayt-al-hikma`: `isPrivate=false` (`Apache-2.0`)
  - `Foundation-0/incentre-lattices`: `isPrivate=false`
  - `Moissanite-Labs/siliquant`: `isPrivate=false`
  - `Moissanite-Labs/fractal-neural-synthesis`: `isPrivate=false` (`BSL-1.1`, external citation in `il.md`)

---

## 1. PR `#6` Snapshot & Open PR / Qualia Pulse

### 1.1 `Moissanite-Labs/transverse-interp` PR `#6` State
- **Diff & Files:** `+29 -0` adding a single checkpoint markdown file `il.md` (`body`: `"manual checkpoint for team to work off / not to be merged"`).
- **Comments & Reviews:** `0` issue comments, `0` inline review comments, `0` reviews; `8/8` repository CI checks passing (`CodeQL`, `Transverse Interp Verification`).
- **Accompanying `.lean` Files in PR `#6`:** **`0` `.lean` files committed yet** at `ad9bf882206dde22cf8553af22e30057a9315528` (peer's Gram-Schmidt + Hadamard Lean formalization is actively WIP alongside `il.md`).

### 1.2 Open PR & Issue Pulse (`Moissanite-Labs/transverse-interp` & `Foundation-0/bayt-al-hikma`)

| Repository | Open PRs | Author | Branch | Updated (UTC) | Status / Qualia Pulse |
|---|---|---|---|---|---|
| `Moissanite-Labs/transverse-interp` | **PR `#6`** (`do not merge - checkpoint only`) | `43therean` | `43therean-patch-1` | `2026-12-03T09:30:25Z` | Active peer checkpoint (`il.md` only); `0` other open PRs |
| `Foundation-0/bayt-al-hikma` | **PR `#23`** (`feat(studies): Classical Laurent, Biruni Stereographic, and Kashi Horner Lean 4.36.0 Heritage`) | `ahrazzle` | `feat/classical-laurent-biruni-kashi-lean4` | `2026-11-29T23:51:03Z` | `18` zero-axiom Pure-`Init` Lean `4.36.0` theorems (`0` `Classical.choice`/`propext`/`Quot.sound`/`sorryAx`) + `verify_heritage_lean4.py` |
| `Foundation-0/bayt-al-hikma` | **PR `#19`** (`feat(study): add MaleCNS connectome x neuro-routing bridge & septal firewall`) | `43therean` | `feat/study-malecns-wave22-neuro-bridge` | `2026-11-28T16:50:44Z` | Open connectome bridge study (`MaleCNSNeuroBridge.lean`) |
| `Foundation-0/bayt-al-hikma` | **PR `#10`** (`docs(verification): outside audit of main at c08544f`) | `orda-aska` | `outside/audit-20261122` | `2026-11-24T23:11:29Z` | Outside audit note |

- **Qualia Open Issues Pulse (`0` new Qualia PRs opened yet, active work detected):**
  - `Moissanite-Labs/transverse-interp#3` (*Pure-Init Lean 4.36.0 Formalization of Whitening Gauge-Invariance & Block-Hadamard Contraction Bounds*, `whitening-hadamard-lean/`): Open (`0` PRs linked yet), **however `transverse-interp#5`** (opened by `ahrazzle` at `2026-12-03T09:08:44Z`) confirms active execution on `#3`: the solver ran the full `9/9` suite (`make lean` `906/906` passed, `6/9` `--test` passed, `3/9` failed on gVisor directory-symlink traversal in `O_DIRECTORY | O_NOFOLLOW` ancestor walks) and explicitly states *"We are adopting this hardened [`os.lstat` + `(st_dev, st_ino)`] helper directly in `whitening-hadamard-lean/verify_whitening_hadamard.py` (#3)."*
  - `Moissanite-Labs/transverse-interp#4` (*Deterministic Paper Figure & LaTeX Summary-Table Generator Across All 9 Empirical & Formal Arms*, `scripts/generate_paper_assets.py`): Open, `0` PRs yet.
  - `Foundation-0/bayt-al-hikma#25` (*Pure-Init Lean 4.36.0 Theorem Expansion Pack: 15 Zero-Mathlib Algebraic, Combinatorial & Exact-Rational Proofs*, incl. `exactQ_cauchy_schwarz_2`): Open, `0` PRs yet.

---

## 2. Steelman & Adversarial Tomography of PR `#6` (`il.md` + Peer WIP Gram-Schmidt)

### 2.1 Core Mathematical Claims Verified Independently on CPU

We verified every closed-form and numerical claim in `il.md` using exact `fractions.Fraction` Gram determinants ($d \le 16$), `float64` `slogdet` ($d = 64$), `Decimal(80)`, and CPU `PyTorch` (`CUDA_VISIBLE_DEVICES=""`):

1. **Regular $d$-Simplex Incentre-to-Vertex Facet Ratio & Anti-Collapse Scaling:**
   Connecting the parent incentre $I^{(0)} = \frac{1}{d+1}\sum_{i=0}^d v_i$ of a regular $d$-simplex $\Delta^d$ to all $d+1$ vertices produces $d+1$ child $d$-simplices, each with $1$ outer base $(d-1)$-facet ($A_{\mathrm{base}}$) and $d$ lateral bisector $(d-1)$-facets ($A_{\mathrm{lat}}$):
   $$\frac{A_{\mathrm{lat}}(d)}{A_{\mathrm{base}}(d)} = \sqrt{\frac{2}{d(d+1)}}, \qquad \lambda_{\mathrm{inc}}^{(1)}(d) = \frac{1}{1 + \sqrt{\frac{2d}{d+1}}} \xrightarrow{d \to \infty} \sqrt{2}-1 = R.$$
   - **Exact Rational Gram Check (`Fraction`):** $\det(M_{\mathrm{lat}}^\top M_{\mathrm{lat}}) / \det(M_{\mathrm{base}}^\top M_{\mathrm{base}}) = \frac{2}{d(d+1)}$ holds **bit-exactly** for $d \in \{2, 3, 4, 8, 16\}$, and `slogdet` at $d=64$ matches to max absolute error **`6.904e-16`** (matching `il.md`'s `6.8e-16` bound).
   - **Square-Triangular Rational Pell Dimensions ($\frac{d(d+1)}{2} = m^2$):**
     $$\frac{2d}{d+1} = \frac{4 \cdot \frac{d(d+1)}{2}}{(d+1)^2} = \left(\frac{2m}{d+1}\right)^2 \implies \lambda_{\mathrm{inc}}^{(1)}(d) = \frac{d+1}{d+1+2m} \in \mathbb{Q}.$$
     Verified exact values: $d=8 \implies \mathbf{3/7}$ ($0.428571428571$), $d=49 \implies \mathbf{5/12}$ ($0.416666666667$), $d=288 \implies \mathbf{17/41}$ ($0.414634146341$). At $d=1536$, $\lambda_{\mathrm{inc}}^{(1)}(1536) = \mathbf{0.4142925235}$ vs. centroid $\lambda_{\mathrm{cent}}(1536) = 1/1537 = \mathbf{0.0006506181}$.
   - **Steelman Depth-$L=2$ Stress Test (New CPU Finding):** Because depth-1 child simplices are no longer regular, `il.md`'s $(d+1)^L$ fractal depth claim needed checking at $L \ge 2$. Computing exact facet weights on both depth-2 child types shows interior retention **persists and even increases**: at $d=64$, replacing the outer base vertex yields $w(I^{(1)}) = \mathbf{0.480619}$ (`0.416096` at $L=1$), and replacing a lateral vertex splits interior weight across $(I^{(0)}, I^{(1)})$ as $(0.328413, 0.426464)$ (`0.754877` combined interior weight).
2. **`diag(1, 4)` Whitened Pullback & `siliquant` $G(F_{16})$ Ceiling:**
   - Standard right 2-simplex $\Delta_0 = [(0,0), (1,0), (0,1)]$ under $A = \mathrm{diag}(1, 4)$ yields unwhitened pullback $\ell_2$ drift **`0.234047`** (`0.2340` exact match to `il.md`).
   - Exact `siliquant` (`bounds/bounds.out` §7) formula for $F_{16}$ at $t = 2 - \sqrt{2}$ yields $G = \mathbf{0.110216}$, i.e. **`-1.214 dB`** vs. hypercube $1/12$.

### 2.2 Honest Adversarial Findings & Precision Walls (Law 5)

1. **Notation Precision in `il.md` §2.2 ($W^{-1} I(W\Delta)$):** `W = Q A^{-1}` yields $0.0$ drift across any $Q \in O(d)$ when $\Delta = A\Delta_0$ denotes the *warped* simplex, since $W(A\Delta_0) = Q\Delta_0$ and $W^{-1} I(Q\Delta_0) = A Q^\top Q I(\Delta_0) = A I(\Delta_0)$ is invariant across $Q \in O(d)$ (distinct from pulling back to unwarped $\Delta_0$ without $A^{-1}$).
2. **Static $F_n$ Quantization Closure:** `Moissanite-Labs/siliquant` (`experiments/incentre-vortex-codebooks-2026-11-17`) proved static $F_n$ ($t = 2-\sqrt{2}$) loses to scalar rounding and $E_8$ on every tested matrix because $2n$ axis points leave the $2^n$ cube corners exposed; only Hadamard rotation (`Block-H4`, `H_16`, `Had.16.3`) and hierarchical residual/fractal refinement escape this pyramid-cell distortion floor.
3. **Neural Claims Untested Empirically (`0` LLM Runs Yet):** `il.md` §2's links from simplex incentre subdivision to ReLU medial-axis routing, SAE dead-zones, and recurrent `Inkling-2-Mini` / `sililoop` multi-pass refinement are geometric hypotheses only until tested against controlled dead-zone and live-activation experiments (`EXP-TI-PR6-*` below).
4. **License / Scope Hygiene:** `Moissanite-Labs/fractal-neural-synthesis` is a `BSL-1.1` complex-quadratic Mandelbrot edge-network repo; keep Pure-`Init` Lean / `MIT` / `Apache-2.0` contributions cleanly distinct.

---

## 3. Exact-Operator Gram-Schmidt & $H_4 / H_{16}$ Tomography (Laws 1, 2, 5)

The mathematical hinge uniting PR `#6` (`il.md`), `transverse-interp#3` (`WhiteningGauge.lean`, `GramSchmidtQR.lean`, `BlockHadamardContraction.lean`), `Arm 3D` (`W_white`), `Arm 3E` (`Had.16.3` vs. `Block-H4`), and `wc-spec` `P4` (`POST-NS Double-GS QR`) is **unnormalized, metric-aware, reorthogonalized Gram-Schmidt**:

### 3.1 Unnormalized Orthogonal GS ($V = U R$, $V^\top V = R^\top D R$, Zero $\sqrt{\cdot}$) vs. $H_4, H_{16}$
- Unnormalized GS updates $u_j = v_j - \sum_{i < j} \frac{u_i^\top v_j}{\|u_i\|^2} u_i$, producing $V = U R$ ($R$ unit upper-triangular) and $V^\top V = R^\top D R$ with $D = \mathrm{diag}(\|u_j\|^2)$, requiring **zero $\sqrt{\cdot}$** and closing over $\mathbb{Z}/\mathbb{Q}$ and `OrderedCharZeroField`.
- **Crucial Nullspace Insight:** Both `P4`'s nullspace projector $I - P_{\mathrm{keep}}$ (`project_post_ns_double_gs`) and the Gram determinant $\det(V^\top V) = \prod_j \|u_j\|^2$ (`il.md` §1) depend ONLY on $U D^{-1} U^\top$ and $D$, avoiding both $\sqrt{\cdot}$ and the $\kappa(V)^2$ condition-number squaring of normal matrices $V^\top V$.
- **Exact Fixed Points & Dyadic Exponent Shifts (`H_4`, `H_{16}` vs. `H_8`, `H_{32}`):**
  Over exact `Fraction` and `OrderedCharZeroField`, unnormalized $H_4 \in \{\pm 1\}^{4 \times 4}$ ($D = 4 I_4$) and $H_{16} = H_4 \otimes H_4 \in \{\pm 1\}^{16 \times 16}$ ($D = 16 I_{16}$) are exact fixed points of unnormalized GS ($U = H, R = I$). Because $\sqrt{4} = 2 = 2^1$ and $\sqrt{16} = 4 = 2^2$ are exact powers of 2, normalizing $H_4/2$ and $H_{16}/4$ performs a pure IEEE-754/BF16 exponent decrement with **`0` mantissa rounding**, unlike $H_8/\sqrt{8}$ and $H_{32}/\sqrt{32}$:

| Hadamard Matrix | Exact GS Fixed Point ($R=I$) | $D$ | Scale Factor | BF16 Entrywise Max Error | FP32 Entrywise Max Error |
|---|---|---|---|---:|---:|
| $H_4$ | `True` | $4 I_4$ | $2^{-1} = 0.5$ | **`0.000e+00`** | **`0.000e+00`** |
| $H_8$ | `True` | $8 I_8$ | $1/\sqrt{8}$ | `3.777e-05` | `6.051e-09` |
| $H_{16} = H_4 \otimes H_4$ | `True` | $16 I_{16}$ | $2^{-2} = 0.25$ | **`0.000e+00`** | **`0.000e+00`** |
| $H_{32}$ | `True` | $32 I_{32}$ | $1/\sqrt{32}$ | `1.888e-05` | `3.025e-09` |

*(Direct CPU link to `Arm 3E`: `simplex-polymer/` showed `Had.16.3` outperforms `Block-H4` by `2.04x` lower `c->r` peak drop [`0.0430` vs. `0.0878`, `r=0.9077` vs. `0.8824`]; dyadic $H_{16}$ retains $H_4$'s zero-ULP scaling while expanding spike-spreading from $1/4$ to $1/16$.)*

### 3.2 Condition-Number Tomography (`Arm 3D` $\kappa_{64} = 950,829$ & `wc-spec` `P4` BF16 Floor)
Running CPU PyTorch (`d=128, k=32`, log-spaced singular values) across $\kappa \in [1, 9.5 \times 10^5]$ reproduces both `Arm 3D` and `wc-spec` `P4` (`gauge_whitened_lora.py`) behavior from first principles:

| $\kappa(V)$ | FP32 CGS `||Q^T Q - I||_F` | FP32 MGS | FP32 Double-GS | FP64->FP32 Double-GS | BF16 MGS | BF16 Double-GS | FP64->BF16 Cast Floor |
|---:|---:|---:|---:|---:|---:|---:|---:|
| `1.0` | `5.03e-07` | `3.84e-07` | `4.23e-07` | `1.07e-07` | `6.09e-03` | `5.74e-03` | `6.77e-03` |
| `16.0` | `5.44e-06` | `1.22e-06` | `4.60e-07` | `1.04e-07` | `5.93e-02` | `2.36e-02` | `7.05e-03` |
| `1.0e3` | `1.07e-02` | `2.79e-05` | `4.54e-07` | `1.12e-07` | `1.05e+00` | `2.47e-02` | `6.90e-03` |
| `9.5e5` | **`1.23e+01`** | **`1.17e-02`** | **`5.23e-07`** | **`1.04e-07`** | **`2.15e+00`** | `2.43e-02` | `7.23e-03` |

- **Diagnosis of `wc-spec` `P4` Floor:** On live `Gemma-4-E4B`, `P4` achieved `max_qr_orth_err = 6.60e-08` (matching `FP64->FP32 Double-GS` `~1e-7`) and cut BF16 Newton-Schulz leak `57.6x` (`0.001943 -> 3.37e-05`), yet hit `max_post_step_nullspace_leak = 6.28e-05` and `max_radial_cos = 2.55e-05`. Simulating `d=2048, k=64, r=16` confirms FP64 `project_post_ns_double_gs` yields `5.577e-08` in FP32, while **BF16 adapter storage/cast-back immediately re-injects `2.901e-04` (`~u_bf16 / sqrt(d)`) nullspace leak**. Keeping `lora_a`/`lora_b` master weights in FP32 and projecting post-NS in FP64->FP32 (or applying `H_4`/`H_{16}` gauge rotation before BF16 quantization) breaks this floor.
- **Why Mahalanobis $G$-Metric GS Bridges PR `#6` & `Arm 3D`:** Just like Euclidean incentres (`il.md` §2.2), Euclidean GS is only **$O(d)$-equivariant** (`Q_keep` depends on ambient anisotropy $\kappa_{64} \approx 9.5 \times 10^5$, and in `P4` `W_white` does not commute with $I - Q_{\mathrm{keep}}Q_{\mathrm{keep}}^\top$). Defining GS under $\langle u, v \rangle_G = u^\top G v$ ($G = W_{\mathrm{white}}^\top W_{\mathrm{white}}$) restores full **$GL(d)$ pullback gauge-invariance**.

---

## 4. Candidate Pure-`Init` Lean `4.36.0` Verification Pack (Isolated Build & Axiom Audit)

Since PR `#6` has no `.lean` files yet, we constructed and live-verified a 17-theorem Pure-`Init` Lean `4.36.0` candidate pack (`packages = []`, zero Mathlib) in an isolated temp directory (`$HOME/.cache/aletheia-snaps/ti_pr6_check/pr6_lean_probe/`, **deleted cleanly after verification**):

- **Kernel & Axiom Gates (`Lean 4.36.0`, commit `611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`):**
  - `lake build`: `PASS` (`RC=0`, `8/8` jobs, `0` warnings)
  - `lake env leanchecker --fresh`: `PASS` (`RC=0`)
  - `lake env lean VerifyAxioms.lean`: `PASS` (`RC=0`, `17/17` declarations audited, `0` `Classical.choice`, `0` `sorryAx`, `0` `ofReduceBool`/`trustCompiler`; `4` `[]`, `3` `[propext]`, `4` `[Quot.sound]`, `6` `[propext, Quot.sound]`).

| Verified Declaration | Axioms | Formal Content & Bridge Role |
|---|---|---|
| `gsStep_orth`, `gsStep_pythagoras` | `[]`, `[Quot.sound]` | Zero-`sqrt` residual orthogonality & Pythagorean decomposition over `OrderedCharZeroField` (`Issue #3` `GramSchmidtQR.lean`) |
| `gsStep_idempotent_of_orth`, `gsProjList_fixed_of_orth` | `[Quot.sound]` | Algebraic kernel of **Double-GS**: exact orthogonality makes reorthogonalization the identity |
| `gsProjList_orth`, `gs_gram_factorization` | `[]` | Arbitrary-length orthogonal prefix projection & `V = U R -> V^T V = R^T D R` (`D = diag(sqNorm u_k)`) |
| `h4Raw_gram_diag`, `h16Raw_gram_diag` | `[propext]`, `[propext, Quot.sound]` | Exact `±1` Hadamard identities `H_4^T H_4 = 4 I_4` & `H_16^T H_16 = 16 I_16` (`H_16 = H_4 ⊗ H_4`) |
| `h4Raw_dyadic_orthonormal_cols`, `h16Raw_dyadic_orthonormal_cols` | `[propext]`, `[propext, Quot.sound]` | Zero-`sqrt` dyadic scaling (`2^{-1} H_4`, `2^{-2} H_16`) satisfies `HasOrthonormalCols` |
| `h4Raw_gs_fixed_point`, `h16Raw_gs_fixed_point` | `[propext, Quot.sound]` | `H_4` and `H_16` are exact fixed points of sequential unnormalized Gram-Schmidt (`R = I`) |
| `gDot_gram_eq_whitened`, `gl_whitened_pullback_invariant` | `[Quot.sound]`, `[propext, Quot.sound]` | Mahalanobis $G$-metric equals whitened dot product; $x'=Ax, W'=Q W A^{-1}$ preserves inner products & GS (`Issue #3` `WhiteningGauge.lean` + PR `#6`) |
| `pell_square_triangular_doubled`, `simplex_incentre_pell_witnesses`, `simplex_incentre_beats_centroid_pell` | `[propext]`, `[]`, `[propext, Quot.sound]` | $d(d+1)=2m^2 \implies 2d(d+1)=(2m)^2$, exact rational weights `3/7, 5/12, 17/41`, and strict superiority over centroid (`il.md` §1) |

- **Overlap & Synergy with `transverse-interp#3`:** `Issue #3` covers `WhiteningGauge.lean`, `GramSchmidtQR.lean`, and `BlockHadamardContraction.lean` over `OrderedCharZeroField`. Adding `gsStep_idempotent_of_orth`, `h4Raw_gs_fixed_point`, `h16Raw_gs_fixed_point`, `h4Raw_dyadic_orthonormal_cols`, `h16Raw_dyadic_orthonormal_cols`, and `gl_whitened_pullback_invariant` directly completes the PR `#6` <-> Issue `#3` bridge without touching existing sealed `VerifyAxioms.lean` files (`191`/`315`/`400`).

---

## 5. Turn-0 Interposition (`SOP-19`), Historical Bridges (`SOP-16`), & `9/9`-Arm Map

### 5.1 `portal_ingest_interpose.py` Output (`4/7` Pillars Hit)
Running `python3 -I -B tools/portal_ingest_interpose.py` on domain-stripped primitives surfaced `4/7` orthogonal pillars (`Law 5` `TURN0_CANDIDATES_ONLY_REQUIRE_EXACT_OPERATOR_OR_OBSTRUCTION`):
1. **`optimization_quantization`** (`SiliQuant / Weft`, score `2–5`): `BlockH4` / `Had.16.3` rotation, `W_white` ellipsoid whitening, BF16 quantization distortion vs. cube cell (`bounds/bounds.out` §7).
2. **`pure_math_formal`** (`incentre-lattices / math0 / point-charges`, score `2–3`): $d$-simplex facet pyramids, $C_{44}=0$ rigidity decomposition, Bareiss / Sylvester inertia.
3. **`architecture_silicon`** (`HoloSphere / SiliKernels / HoloEmit`, score `1`): `FWHT` / `H_4` / `H_{16}` butterfly transforms and power-of-2 bitshift scaling.
4. **`historical_heritage`** (`Foundation-0/bayt-al-hikma`, `SOP-16`, score `1`):
   - **East Asian *Fangcheng* Fraction-Free Elimination (`tradition:T4_east_asian_fangcheng_crt_dougong`):** Fraction-free integer orthogonalization $\|u\|^2 v - (u \cdot v) u$ avoids division/$\sqrt{\cdot}$ rounding identically to unnormalized GS.
   - **Ancient Egyptian Moscow Papyrus Exact Frustum (`tradition:T5_ancient_egypt_unit_fractions_frustum`):** Exact rational pyramidal/simplex facet-volume ratios without transcendental approximations.
   - **Bayt al-Ḥikma (`PR #23`, `Issue #25`, `incentre-lattices/research/3-culture-cognition.md`):** Al-Bīrūnī stereographic & Al-Kāshī Horner exact rational identities, `exactQ_cauchy_schwarz_2`, and Islamic geometric centre-to-vertex 4.8.8 rosette vs. Hankin midpoint construction.

### 5.2 Exact Cross-Pollination Map Across `Moissanite-Labs/transverse-interp` (`9/9` Arms)
- **Arm 1 (`theory-lean/`):** Formal `OrderedCharZeroField`/`QRat` machinery and `RMSNorm` radial gauge (`GaugeObstructions.lean`) directly host $G$-metric GS and radial clamping.
- **Arm 2 (`superposition-grokking/`):** Tests whether medial-axis / bisector kinks ($w_a^\top h + b_a = w_b^\top h + b_b$) track ReLU superposition recovery past linear rank vs. `TopK SAE` crowding (`d=32, m=256`).
- **Arm 3 (`real-llm-tomography/`) & Arm 3B (`platos-key-base-instruct/`):** Prefix-KV dominance explains why single-token medial-axis edits vanish without full-prefix transport.
- **Arm 3C (`cross-family-stitching/`):** Reinforces `NO_FORCED_BRIDGE`: gradient-free `tdt_skew_curl` dropped to `0.0–8.3%` once `tr_eap` was removed — do not revive curl steering from `il.md`.
- **Arm 3D (`whitened-platos-key/`):** Directly explains `il.md` §2.2: `Qwen2.5-1.5B` $\kappa_{64} = 950,828.8$ (`Top-1 = 92.02%`, `PR = 3.02`) breaks isotropic `sR` (`0.0907–0.2455`) and raw `mKNN` (`6/6`), whereas `W_white` closes `90.2%` mean (`95.9–99.8%` `Gemma4<->Qwen` / `Inkling<->Qwen`) NMSE gap and lifts causal full-prefix grafting `6/6` (`+17.8%` to `+78.8%`).
- **Arm 3E (`simplex-polymer/`):** `NonergodicBeliefSimplex.lean` (`-275/168`), `AffineBiasCollapse.lean` (`E2a` `4.50x` dead-zone MSE spike onto `b_dec`), and `PeriodicHarmonicQuantizationWarp.lean` (`Block-H4` vs. `Had.16.3` `2.04x` lower peak drop: `0.0430` vs. `0.0878`, `P=8` `F[sqrt(2)]` warp) directly ground `il.md` §§1–2.
- **Arm 4 (`gl-gauge-theory/`) & Polymer Pack (`polymer-lean/`):** `BilinearGLGaugeObstruction.lean` already seals `(W A)(W' A^{-T})^\top = W W'^\top` and balanced diagonal collapse to `O(d)`, which our `gl_whitened_pullback_invariant` theorem extends to Gram-Schmidt and incentre coordinates.

---

## 6. Falsifiable `EXP-TI-PR6-*` Experiments & Ready Formalization Assistance (`Law 5` / `SOP-22`)

1. **`EXP-TI-PR6-GS-COND` (Exact-Q / Mahalanobis Double-GS vs. Euclidean `P4`):**
   - *Hypothesis:* Computing `Q_keep` in Mahalanobis metric $G = W_{\mathrm{white}}^\top W_{\mathrm{white}}$ (`gl_whitened_pullback_invariant`) and retaining FP32 master `lora_a`/`lora_b` with FP64 POST-NS Double-GS eliminates `P4`'s `6.28e-05` live BF16 nullspace floor down to `< 1e-06` and guarantees `< 1e-12` basis variation under `diag(1, 1e3)` rescaling.
   - *Kill Gate:* Fail if BF16-quantized forward pass re-exceeds `1e-04` leak or degrades `Gemma-4` held-out NLL by `> 1%`.
2. **`EXP-TI-PR6-MEDIAL-DEADZONE` (Whitened Incentre-to-Vertex Bisectors on `E2a` SAE Dead-Zone):**
   - *Hypothesis:* On `simplex-polymer` `E2a` synthetic ReLU data (`4.50x` dead-zone MSE spike around $b_{\mathrm{dec}}$) and `ZCA`-whitened real `Qwen2.5-1.5B` activations, $L=2$ incentre-to-vertex recursive simplex partitioning reduces interior dead-zone reconstruction MSE vs. uniform centroid subdivision (`\lambda_{\mathrm{cent}} = 1/(d+1)`) at matched code budget.
   - *Kill Gate:* Fail if whitened incentre recursion fails to beat centroid subdivision by `>= 15%` MSE inside the `b_dec` insphere or fails `sR` / `RandWhite` controls.
3. **`EXP-TI-PR6-H16-BF16` (`H_{16}` Dyadic Exponent-Shift Preconditioning vs. `H_8` & `Block-H4`):**
   - *Hypothesis:* Replacing `Block-H4` (`1/4` peak energy) with dyadic $2^{-2} H_{16}$ (`1/16` peak energy, `0.0` BF16 entrywise error vs. `3.78e-5` on $H_8$) cuts `SiliGemma` / `P4` activation outlier clipping without introducing `P=8` $\sqrt{2}$ mantissa drift.
   - *Kill Gate:* Fail if `H_16` fails to beat `H_8` on BF16 round-trip SQNR or increases `E2b` `r-minus-prose` distortion above `0.0893`.
4. **Formalization Assistance Ready on Green Light:** Clean PR additive module or contribution to `transverse-interp#3` (`WhiteningHadamard/GramSchmidtQR.lean` + `WhiteningGauge.lean`) packaging our 17 live-verified Pure-`Init` Lean `4.36.0` theorems (`gsStep_idempotent_of_orth`, `h4Raw_gs_fixed_point`, `h16Raw_gs_fixed_point`, `h4Raw_dyadic_orthonormal_cols`, `h16Raw_dyadic_orthonormal_cols`, `gl_whitened_pullback_invariant`, `pell_square_triangular_doubled`), plus the gVisor `os.lstat` open-guard fix from `transverse-interp#5`.

---

## 7. Team Build-On Synthesis 1: `wc-opti` Convergence Map (`weft-loom` Rigor)

### 7.1 Concrete Mathematical & Kernel Bridge
- **Unnormalized $H_4 / H_{16}$ Dyadic Scaling (`2^{-1}` / `2^{-2}`):** In Hopper (`sm_90`) BF16/FP32 pipelines (`src/wc_opti/tiled_attnres.py`, `src/wc_opti/attnres_triton.py`, `src/wc_opti/fused_head.py`), $H_4$ and $H_{16} = H_4 \otimes H_4$ require ONLY exact sign additions (`±1`) followed by exponent shifts (`* 0.5` or `* 0.25`, `0.0` mantissa rounding in both BF16 and FP32), unlike $H_8$ (`3.777e-5` BF16 entry error) or $H_{32}$ (`1.888e-5`).
- **`lean/OptiEquiv.lean` 0-Axiom Integer Certificates:** Mirrors `OptiEquiv.lean`'s pure-`List Int` `split_concat_gemm_equiv` pattern (`0` Mathlib, `<= [propext, Quot.sound]`) with integer $H_4$ / $H_{16}$ dot-product scaling certificates (`dot (h4IntVec x) (h4IntVec y) = 4 * dot x y`, `sqNorm (h4IntVec x) = 4 * sqNorm x`) and $H_{16} = H_4 \otimes H_4$ associative tiling preservation (`BLOCK_H = 128 = 8 * 16`).
- **Triton Register-Level Synergy (`P2b` `tiled_attnres` & `P3` `grpo_tree_plan`):** Because `H=2304` (`Inkling-2-Mini`) divides evenly by `16` (`2304 = 144 * 16`) and `BLOCK_H = 128 = 8 * 16`, a 16-lane Walsh-Hadamard transform over `tl.arange(0, 128)` stays purely in FP32 registers (`+`/`-` butterfly + `0.25` exponent multiply) with zero shared-memory bank conflicts.

### 7.2 Explicit `NO_FORCED_BRIDGE` Walls (Inherited & Extended)
| Candidate Idea | Exact Obstruction | Verdict |
|---|---|---|
| Replacing `NVFP4`/`MXFP8` in `opt-*` `FrozenExpertBank` with `H_4`/`H_{16}` weight codecs | Breaks `scripts/benchmarks/reference/judging.py` `step1_loss <= 1%`, `loss_mean <= 0.5%`, `signals <= 1.25%` parity | **`NO_FORCED_BRIDGE` (`PARITY_VIOLATION`)** |
| Layer freezing (`PrefixHoistCache`) inside `opt-*` tracks | Disqualifies `opt-*` `check_update` (`stepped_parameters` mismatch); restrict to `ft-*` (`wc-spec`) | **`NO_FORCED_BRIDGE` (`JUDGE_DISQUALIFIER`)** |
| `sm_86` Ampere PTX / `AVX-512` kernels in HALO `opt-*` | HALO targets `sm_90`/`sm_100/103` Triton/Hopper pipelines only | **`NO_FORCED_BRIDGE` (`ISA_MISMATCH`)** |
| `H_8` / `H_{32}` BF16 Hadamard scaling vs. `H_4` / `H_{16}` | Non-power-of-2 $\sqrt{8}, \sqrt{32}$ breaks zero-ULP BF16 scaling (`3.78e-5` / `1.89e-5` entry error) | **`NO_FORCED_BRIDGE` (`NON_DYADIC_MANTISSA_DRIFT`)** |

### 7.3 Actionable Build Tasks for `wc-opti` Teammates (Preregistered Gates)
1. **`lean/OptiEquiv.lean` Extension (`opti-formal`):** Add 0-axiom integer `h4_int_dot_scale4`, `h16_int_dot_scale16`, and `block_h16_partition_equiv` theorems alongside `batched_inline_filter_pack_equiv`; pass `lake build`, `lake env leanchecker --fresh`, and `tests/test_opti_synth_v2.py` (`3x -I` parity, `< 150 LoC`/Python module).
2. **Register-Local BF16/FP32 Auxiliary Parity Probe (`opti-kernels`):** Benchmark a fused `H_16` register butterfly (`BLOCK_H=128`, `H=2304`) solely for activation/gradient diagnostic conditioning or **non-weight-altering** `P2b` residual norms (`max|Δfwd| == 0.0` vs. unrotated FP32 check; kill if `step1_loss` or `mean_loss` parity exceeds `0.5%`).
3. **Keep `P1`/`P2a`/`P2b`/`P3` Clean:** Do NOT alter `FrozenExpertBank` `NVFP4`/`MXFP8` weights on any `opt-*` branch.

---

## 8. Team Build-On Synthesis 2: `wc-spec` Convergence Map (`weft-loom` Rigor)

### 8.1 Concrete Mathematical & RLVR Bridge
- **Unnormalized / Fraction-Free GS + `P4` Conditioning (`src/wc_spec/gauge_whitened_lora.py`):**
  - `double_gs_qr` + `project_post_ns_double_gs` already cured BF16 Newton-Schulz leak `57.6x` (`0.001943 -> 3.37e-05`) on live `H100`, yet `6.28e-05` nullspace leak and `2.55e-05` radial cos hit the BF16 cast-back / high-$\kappa$ floor.
  - Upgrading `P4` with (a) **metric-consistent ZCA Gram-Schmidt** ($G = W_{\mathrm{white}}^\top W_{\mathrm{white}}$), (b) **unnormalized $U D^{-1} U^\top$ FP64 projection** (eliminating intermediate $\sqrt{\cdot}$ normalization rounding on $Q_{\mathrm{keep}}$), and (c) **FP32 LoRA master weights + post-NS projection before BF16 forward cast** closes the `6.28e-05 -> < 1e-06` gap cleanly inside `halo launch`.
- **Pure-`Init` Lean `4.36.0` `T2–T4` RLVR Proof Patterns (`src/wc_spec/eval/fresh_lean_gen.py` & `data/ground0_rlvr_tasks.py`):**
  - **`T2` (`QRat` & `Int` Quadratic/Incentre Families):**
    1. *Fraction-Free Integer GS Orthogonality:* `u · (||u||^2 v - (u · v) u) = 0` — zero division, closes via `simp only [Vec2.dot, ...]; omega`.
    2. *Simplex Pell `QRat.wavg` Bounds:* `QRat.le (QRat.mk 1 (d+1) _) (QRat.mk (d+1) (d+1+2m) _)` via `Int.mul_le_mul` + `omega` whenever $2m < d(d+1)$.
    3. *Cauchy-Schwarz Projection Residual Nonnegativity:* `0 ≤ ||u||^2 ||v||^2 - (u · v)^2` (`t2_int_quad_nonneg` pattern via `Int.le_total` + `Int.mul_nonneg`).
  - **`T3` (Inductive Prefix / Multi-Vector GS Orthogonality):** `List.induction` on `gsProjList` preserving orthogonality to every prior vector (`gsProjList_orth` pattern).
  - **`T4` (`Mat2` / `Mat4` Invariant Subspace & Hadamard Scaling):** Unnormalized `H_2` / `H_4` exact Gram scaling `Mat2.mul H2^T H2 = 2 I_2` (`simp only [...]` + `omega`, zero axioms) + `powApply` / shear invariants.

### 8.2 Explicit `NO_FORCED_BRIDGE` Walls (Inherited & Extended)
| Candidate Idea | Exact Obstruction | Verdict |
|---|---|---|
| Pre-NS `Double-GS` in BF16 `Muon` | 5-step BF16 quintic NS re-injects $O(5\kappa^2 \epsilon_{\text{bf16}}) \sim 10^{-2}$ nullspace leak | **`NO_FORCED_BRIDGE` (`NON_COMMUTATIVE_BF16_TRAP`)** |
| Standalone analytical weight edits outside `halo launch` | Competition Terms require 3-seed reproducible `halo launch` runs | **`NO_FORCED_BRIDGE` (`TERMS_COMPLIANCE`)** |
| Direct `OrderedCharZeroField` library imports inside standalone RLVR tasks | RLVR tasks must fit self-contained preludes (`<= 2400` chars) with zero external imports (`ground0_rlvr_tasks.py`) | **`NO_FORCED_BRIDGE` (`CONTEXT_PRELUDE_CAP`)** |
| Training on held-out seeds `(42, 1337, 2026)` or `5cf85359...` templates | Must enforce `0` AST & `0` 13-gram overlap via `check_contamination` | **`NO_FORCED_BRIDGE` (`ZERO_LEAK_GATE`)** |

### 8.3 Actionable Build Tasks for `wc-spec` Teammates (Preregistered Gates)
1. **`P4` Exact-Projector & Master-FP32 Upgrade (`spec-p4`):** Add optional `mahalanobis_metric` + unnormalized `U D^{-1} U^T` FP64 projector + FP32 master-weight hook in `src/wc_spec/gauge_whitened_lora.py` (`<= 150 LoC`); verify live BF16 step leak drops `< 1e-06` in CPU simulation and passes `tests/test_spec_synth_v2.py` (`3x -I`).
2. **Zero-Leak `T2–T4` GS/Hadamard/Pell SFT/RLVR Task Generator (`spec-data`):** Add `0`-overlap `T2`/`T4` fraction-free GS (`u · (||u||^2 v - (u · v) u) = 0`), `H_2`/`H_4` scaling, and `QRat` Pell incentre tasks into `src/wc_spec/data/ground0_rlvr_tasks.py`, verified live through `RLexOracle` (`0` forbidden axioms, `14/14` R5 caught, `0` AST/13-gram overlap vs. `5cf85359...`).
3. **`T4` Multi-Turn REPL Context Unblock (`spec-eval`):** Increase `max_length` beyond `768` (to `>= 1536`) on `T4` Turn-1/2 evaluation so `Riccati K=2` and Turn-2 repair receive complete proof suffixes (`200/475` `unknown_identifier_or_lemma` baseline errors).

---

## 9. Receipt Verification Ledger
- **Temp Lean Build Directory:** `$HOME/.cache/aletheia-snaps/ti_pr6_check/` — verified deleted (`exists=False`).
- **GitHub Write Actions:** `0` (`READ-ONLY` strictly enforced; Issue `#2` untouched).
- **Local GPU Usage:** `0` (`CUDA_VISIBLE_DEVICES=""`).
