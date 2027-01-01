# HELIUM Fast Map & Issue/Artifact Trap Audit — Buckmaster Unforced 3D NS (`LPI-491`)

Verified directly against local workspace files (`repos/`, `papers/`, `issues_prs/`). Cross-family ground truth for `buckmaster-deep-peel` (Grok-4.7) and `@buckmaster-neon`.

---

## 1. Exact Git & Commit State (`repos/navier-stokes/`)

| Commit | Date | Scope |
|---|---|---|
| `b86ec35` | Nov 2026 | Initial paper PDF, Lean formalization, README |
| `ad53419` | Nov 2026 | Lean package in `lean/` (**unchanged since `#26`–`#29` audit!**) |
| `880fe03` | Dec 2026 | Verification program `certificate/nsorbit` (153 `.py/.cu/.cuh` files, SHA-256 `975a6c1b...`) |
| `04d6f97` | Dec 31 2026 16:18 EST | Paper updated to **89 pages** (`5,867,020` B; creation `Thu Dec 31 15:12:13 2026 CST`) + README |

**Implication:** Open issues `#26`–`#29` were audited against `ad53419`, and **NO Lean file changed after `ad53419`**. All line citations below are LIVE.

Paper metadata (`paper/finite-time-blow-up-navier-stokes.pdf`):
- Authors: Levent Alpöge & Tristan Buckmaster. 89 pages.
- DSS ansatz (eq. 1.2–1.5): $W(s+S, y) = R W(s, R^{-1} y)$, $R \in O(3)$, $\lambda = e^{-S}$, $u_T^*(t,x) = (T-t)^{-1/2} W(\log(T/(T-t)), x/\sqrt{T-t})$, blow-up rate $(T-t)^{-1/4}$ in $\dot H^1$.
- Disproves Fefferman (A) & (B), proves (C) & (D) on both $\mathbb{R}^3$ and $\mathbb{T}^3$.
- README says: "The patched package was not rebuilt when this repository was assembled" (Nov 20 patch 3 applied).
- Certificate run claims PASS on 8× NVIDIA H200; data list SHA-256 = `3f7a335b84b6c7631742cacc5343dfcd11cf72f5221ff79b2b9268790b4b22c5`. Note: separate `AUDIT` folder is **not included**.

---

## 2. Open Issues (`#1, #3, #5, #6, #7, #8, #9, #26–#29`) — Verified Line-by-Line

Total open issues in `ns_open_issues.json`: **11**. Total PRs in `ns_prs.json`: **17** (`#4` open; `#10–#25` all closed/unmerged).

### `#26` — Comparator gaps: **CONFIRMED EXACTLY**
Independent script cross-check of `lean/scripts/PrintAxioms.lean` vs all 6 `lean/comparator*.json` files:
- **`PrintAxioms.lean`**: **27 unique theorems**.
- **Covered by the 6 shipped comparators**: **19 theorems**:
  - `comparator.json` (`Challenge`): **3** (`breakdown_on_space`, `breakdown_on_torus`, `breakdown_on_space_of_weak`)
  - `comparator-fractional.json` (`FractionalChallenge`): **2**
  - `comparator-fractional-certificate.json` (`FractionalCertificateChallenge`): **1**
  - `comparator-fractional-cell-system.json` (`FractionalCellSystemChallenge`): **1**
  - `comparator-certificate.json` (`ExtendedCoerciveChallenge`): **9**
  - `comparator-cell-layer.json` (`CellLayerTheorems`): **3** (`breakdownOn{Space,Torus,SpaceAndTorus}_of_cell_system_condition`)
- **Unchecked by ANY comparator (8 theorems)**:
  1. `Breakdown.isExtendedCertificate_withUnitWeight`
  2. `Breakdown.isExtendedCertificate_atProfile`
  3. `Breakdown.CoerciveWeak.IsWeakSecondDerivState.secondDeriv_symm`
  4. `Breakdown.CoerciveWeak.vortGradMap_secondDerivField`
  5. `Breakdown.CoerciveWeak.pieceMultiplierDensityWeak`
  6. `Breakdown.certificate_breakdown_on_space` (only in `Solution.lean:295`)
  7. `Breakdown.extended_certificate_breakdown_on_space` (only in `Solution.lean:298`)
  8. `Breakdown.fractional_certificate_breakdown` (only in `Solution.lean:301`)
- **CRITICAL STRUCTURAL GAP**: `comparator-cell-layer.json` sets `"challenge_module": "CellLayerTheorems"`, which simply runs `import Breakdown.CertCell.StatementDefs` (the **library's own** definitions!). The self-contained 7,086-line `CellLayerChallenge.lean` ("for reading") is **never machine-checked** by any comparator against `Solution.lean`. Definitional drift passes all 6 comparators silently.

### `#27` — `small_third` vs paper (7.27): **CONFIRMED EXACTLY (safe direction)**
- `ExtendedCertificateChallenge.lean:188–191` and `CellLayerChallenge.lean:6946–6949`:
  ```lean
  small_third : 4 * (1 / d.weight + 2 * (d.periodMax / d.twist) * d.formBound) * d.sizeBound ^ 2
    + 4 * (d.periodMax / d.twist) * d.sizeBound * (d.defectMax
      + 2 * supBoundFactor d.weight * d.sizeBound * d.supBound
      + 2 * (d.actuatorBound / d.multiplierWeight) * d.sizeBound) ≤ d.supBound ^ 2
  ```
- Expanding `d.sizeBound` yields `4 * (periodMax/twist) * 2 * (actuatorBound/multiplierWeight) * sizeBound^2` (quadratic in `sizeBound`).
- Paper (7.27) has `(4 Smax / m) * 2 b* ε / ω` (linear in `ε`). Lean is **weaker** (safe for Lean soundness), so passing from paper (7.27) to Lean `small_third` silently requires `ε ≤ 1` (`sizeBound ≤ 1`).

### `#28` — `target`/`targetGap` vs $\bar{\ell}$: **CONFIRMED EXACTLY**
- `ExtendedCertificateChallenge.lean:84–85`:
  ```lean
  def targetGap (q : Fin k → ℝ) (i : Fin k) : ℝ :=
    d.target q i - pinValue (d.pin i) (fun σ y => fderiv ℝ (d.profile q σ) y)
  ```
- `CellLayerChallenge.lean:6940–6941`:
  ```lean
  size : ∀ q ∈ d.params, d.coerciveL2 * d.defectBound q + d.defectRowBound q
    + d.coercivePin * vecNorm (d.targetGap q) ≤ (1 - d.transferLoss) * d.sizeBound
  ```
- Paper sets $\bar\ell \equiv 0$ in Appendix B (p.69), prescribing perturbation alone; Lean prescribes `target` for *profile + perturbation*, silently requiring `target := ℓ̄ + ℓ(W^a_α)` plus `target_continuous`.

### `#29` — `modelLabels` filter & unwritten B.14 clauses: **CONFIRMED EXACTLY**
- `CellLayerChallenge.lean:5752–5760`:
  ```lean
  open Classical in
  def modelLabels (K : Fin D.mesh.count) : Finset (ℤ × ℤ) :=
    (D.model.velocity.labels K ∪ D.model.vorticity.labels K ∪ D.model.strain.labels K ∪
        D.model.vorticityGrad.labels K).filter fun α =>
      ∃ p ∈ (D.mesh.box K).rect, ... ≠ 0
  ```
  (Non-vanishing harmonic filter — mathematically WLOG, unstated in paper B.3/B.4.)
- `CellLayerChallenge.lean:7027–7046`: `CellSystemCondition` has **15 fields** (`cell`, `shape_valueSets`, `entry_conditions`, `enclosure_numbers`, `coerciveL2_ge`, `coercivePin_ge`, `certificate`, `instantiation`, `offset_expansion`, `shift_numbers`, `frozen_form`, `adjoint_quadratic`, `adjoint_links`, `potential_entries`, `adjoint_defect`). Note p.70/p.54 of the paper leave multiple conditions "not written out in full" — `CellSystemCondition` is the de facto spec.

### Other Open Issues & Research PRs (`#16–#25`)
- **`#3`**: Concrete axisymmetric test isolating the $D$-term jump in (B.20): $D = \frac12 + |z|/(4|y|)$ gives $[\partial_z D] = 1/(2r)$ and surface term $\int_{z=0} |\nabla v_3|^2 / (2r)\,dS$ of order $\varepsilon$ vs bulk $O(\varepsilon^2)$; Lean's order-1 `plane_joins` blocks it.
- **`#7` & `#9`**: Pre-release Arb/FLINT independent verifier repos (`nwsmith3@aol.com/ns-cert-verifier`, `JCMax1A1/ns-cert-verifier`) built *before* the 1.4 TB archive dropped — schema/mock only, not run on real data!
- **`#8`**: Hash spec ambiguity (`3f7a335b...` — algorithm/serialization/file-list unstated in Nov 20 release; Dec 31 README clarifies it is SHA-256 of the list of data files, while HF ships `SHA256SUMS.parts` for the 7 tar parts).
- **`#1` / `#5` / `#6`**: Lemma linking request, missing `LICENSE` file, release timing query.
- **PR `#4` (OPEN)**: Adds `PrintAxioms.lean` command to README.
- **PRs `#10–#25` (ALL CLOSED, unmerged research PRs)**:
  - `#24/#25`: Universal homogeneous pressure monopole identity $b_0 = -(1/8\pi)\int_{S^2} |a_T|^2\,d\omega$ (exact rational check).
  - `#23`: DSS Floquet momentum-tail obstruction (transverse phase-0 deg-1 coeff $o(R^{-3})$ under nontrivial rotation).
  - `#22`: NS-11 Riccati/Picone audit + fleet checkpoint (infrastructure note).
  - `#21`: Co-rotating mean identity for relative-periodic DSS profiles.
  - `#18–#20`: (Strain-vorticity rigidity / closure audits; `#17`: finite-window residual-robust enstrophy barrier $X_{\text{rms}} \ge 3\sqrt{6}\pi\nu^{3/4}(1-4\eta)^{1/4}$ for $\eta < 1/4$).
  - `#16`: Continuous-order profile closure optimization $p \in [2,4]$.
  - `#15`: Temporal dilation coercivity $\|(∂_s + D)W\|_2 \ge \frac14\|W\|_2$ and periodic energy identity $\nu\|\nabla W\|_2^2 = \frac14\|W\|_2^2$.
  - `#10–#14`: Interface jump (`main` order 2 vs `ε/μ` order 0), periodic balances (quintic cutoff `-643/462`), critical-tail remainder obstruction, L2 tracking deduction.

---

## 3. Exact `1.4 TB` HF Certificate Breakdown (`papers/hf_tree.json` + `hf_README.md`)

**TRAP:** `hf_tree.json` contains **ONLY the 10 outer repository files**, NOT the inner 80,670 data files!

| File | Bytes | GB (10⁹) | GiB (2³⁰) | LFS |
|---|---:|---:|---:|---|
| `alpha1.tar.part00` | 195,000,000,000 | 195.000 | 181.608 | yes |
| `alpha1.tar.part01` | 195,000,000,000 | 195.000 | 181.608 | yes |
| `alpha1.tar.part02` | 195,000,000,000 | 195.000 | 181.608 | yes |
| `alpha1.tar.part03` | 195,000,000,000 | 195.000 | 181.608 | yes |
| `alpha1.tar.part04` | 195,000,000,000 | 195.000 | 181.608 | yes |
| `alpha1.tar.part05` | 195,000,000,000 | 195.000 | 181.608 | yes |
| `alpha1.tar.part06` | 192,896,250,880 | 192.896 | 179.649 | yes |
| `.gitattributes` | 2,504 | 0.000 | 0.000 | no |
| `README.md` | 1,064 | 0.000 | 0.000 | no |
| `SHA256SUMS.parts` | 588 | 0.000 | 0.000 | no |
| **Total archive (`part00..06`)** | **1,362,896,250,880** | **1,362.896** | **1,269.296** | (**1.3629 TB / 1.2395 TiB**) |
| **Total HF repo tree (10 files)** | **1,362,896,255,036** | **1,362.896** | **1,269.296** | |

Inner contents (per `hf_README.md`): single uncompressed tar holding **80,670 data files** (average ~16.9 MB/file); unpacking requires another ~1.4 TB disk (~2.73 TB peak). No per-directory manifest is in `hf_tree.json` — we cannot verify the split between profile / weights / meshes / finite-rank part from HF metadata alone!

---

## 4. `navier-stokes-certificate-julia` — ALL Stages (`513 / 866`, Dec 31 2026)

Source of truth: `status/stages.toml` (note: **NO Julia source code is in the repo yet!** Only `README.md`, `STATUS.md`, `status/make_status.py`, `status/stages.toml`).
- **Counted as proved**: **513 / 866 (59.2%)** — **185** on the Dec 31 version, **328** carried over from earlier versions via text-diff judgement (no test confirms equivalence!).
- **Missing**: **353 / 866 conditions**. **NOTE**: 22 of the 866 are elimination base-point conditions; stages are grouped `1 to 3`, `4`..`14` (12 table rows covering 14 numbered stages!).

| Stage | Content | Status | Proved / Total | Pending | Trial (not counted) | Key Bottleneck / Missing |
|---|---|---|---:|---:|---:|---|
| 1–3 | Mesh (2,548 cells), params (`k=48`), weights (coercivity `3/50`, side-cond weight `1000`) | complete | 133 / 133 | 0 | — | Confirm on final version |
| 4 | Structure of stored fields | complete | 102 / 102 | 0 | — | Confirm on final version |
| 5 | Bounds for second model (35,015 pieces) | complete | 55 / 55 | 0 | — | Confirm on final version |
| 6 | Coefficients of quadratic form (~7M table entries tested) | complete | 52 / 52 | 0 | — | Confirm on final version |
| 7 | Polynomial models on cells & pointwise estimates | partly complete | 30 / 55 | **25** | 30/32 + 8/19 | 6 constants improved for stage 10 unresolved labels; 19 pointwise ests (8 never run) |
| 8 | Approx of forcing fields & generators | partly complete | 13 / 14 | **1** | 14/14 | 1 condition verified on smaller row set; larger row argument unchecked |
| 9 | Quadratic form of each cell | implemented, not yet run | 0 / 130 | **130** | none | Single-cell program never run whole; 2 conditions' code not yet joined; depends on 7,8,10,13 |
| 10 | Row tests (18), sym plane patches (28), unresolved labels (17), exterior (52) | partly complete | 98 / 115 | **17** | none | **17 unresolved-label conditions** (44 cells too coarse initially; needs stage 9 numbers) |
| 11 | Forcing fields & generators | computation in progress | 0 / 45 | **45** | none | L² norms & pairings done; test run pending |
| 12 | Residual (26) & adjoint fields (42) | computation in progress | 0 / 68 | **68** | none | ~50% portions computed; largest portions pending |
| 13 | Elimination & count of negative directions | partly complete | 30 / 64 | **34** | none | **FP64 accuracy loss** — switched to double-double; 33 elim/count + 1 justification code not joined |
| 14 | Final inequalities | implemented, not yet run | 0 / 33 | **33** | none | Constructed data only; waits on 7–13 |
| **Total** | | | **513 / 866** | **353** | | **Stages 11–13 dominate compute** |

---

## 5. `CUDA.md` vs `glibc244.pdf` — CRITICAL PRECISION-TABLE TRAP

**TRAP:** The commonly quoted CUDA 13.3.1 numbers `exp=1.94, exp2=2.39, erfc=4.49, pow=2.60` are from **`glibc244.pdf` Table 1 (SINGLE PRECISION, binary32)**, NOT double precision! Buckmaster's certificate runs **binary64 (`double`, $u = 2^{-53}$)**, where `1 ulp ∈ (u, 2u]`.

| Function | `glibc244` T1 (bin32, ulp) | `glibc244` T3 (bin64, ulp, **lower bd**) | T3 upper eq. in `u` ($\le 2\times$ulp) | Buckmaster H200 `CUDA.md` max (`u`) | Allowed (`u`) | Calls tested |
|---|---:|---:|---:|---:|---:|---:|
| `exp` | 1.94 | 0.928 | ≤ 1.856u | 1.27u | 3.1u | 275.0B |
| `exp2` | 2.39 | 0.948 | ≤ 1.896u | — (not in bound table) | — | — |
| `erfc` | 4.49 | 4.51 | ≤ 9.02u | — (not in bound table) | — | — |
| `log` | 0.865 | 0.564 | ≤ 1.128u | 1.05u | 3.1u | 1.68B |
| `log1p` | 0.887 | 1.50 | ≤ 3.00u | 2.17u (trial 2.55u) | 4.0u | 262.7M |
| `cosh` | — | 1.40 | ≤ 2.80u | 1.99u | 4.0u | 865.7M |
| `sin` | 1.50 | 1.52 | ≤ 3.04u | 1.96u | 5.1u | 190.4M |
| `cos` | — | 1.52 | ≤ 3.04u | 1.97u | 5.1u | 449.1B |
| `tan` | 3.10 | 2.09 | ≤ 4.18u | 2.28u | 8.0u | 90.8K |
| `asin` | — | 1.99 | ≤ 3.98u | 2.99u (trial 3.07u) | 5.1u | 656.5M |
| `acos` | — | 1.53 | ≤ 3.06u | 2.39u | 5.1u | 224.4B |
| `pow` | 2.60 | 1.84 | ≤ 3.68u | 2.00u | 5.1u | 1.08B |
| `hypot` | 1.03 | 1.89 | ≤ 3.78u | 1.43u | 8.0u | 90.8K |

**Real audit blind spots from `CUDA.md` / `LIMITS.md`:**
1. **`erfc`** in bin64 CUDA 13.3.1 hits **4.51 ulp (up to 9.02u)** — safe only because it's not on the bound path.
2. **12.18 trillion** cuBLAS scalar entries (1.636M products, 108 work units, 1,080 CPU-hrs in Arblib 1.7.0 / Julia 1.12.6) satisfied $|C - \sum x_k y_k| \le (J + 1/20)uS$, **BUT**: original run's intermediate products were NOT kept (linked only by bit-for-bit final array match), zero-product rows/cols exported on card side can't be audited for false omission, and `sign(diag)` at line 741 for $S \lesssim J \cdot 2^{-1075}$ is GPU-repeat-only.
3. **739,812 complex `cos` + 739,812 complex `sin`** non-finite values accepted without comparison at `holds/covers.py:211` (incl. **96 each** truly finite in range — unused per code-reading of polar pieces where $|b|<5.5$ vs threshold $700$).
4. **23.13 trillion** math-lib values checked across 222 work units (0 outside allowed error).
5. **Audit `LIMITS.md` items #39–#45**: runtime asserts missing for degree ≤ 50 (data=5), mesh scale ratio (data 0.58–3.5), `short_product` rows < $2^{31}-16$ (max 23.7M), `SmallProducts`, `n*m` ≤ $10^6$ (data 589), `m=19, L=78, Ω₁ ∈ [17.4245371, 17.4245599]`.

---

## 6. `repos/fluid_lean` & `papers/cc_unforced_euler.pdf`

### `repos/fluid_lean` (commit `d012468`) — **3 COMPLETE FORCED-BLOWUP Lean 4 Repos (comparator-verified, NO certificate needed!)**
| Subrepo | Lean files | Lean lines | Theorem | Key Distinction vs NS |
|---|---:|---:|---|---|
| `affinecore` | 1,181 | 110,602 | **Forced 2D inviscid Boussinesq** ($\kappa=1$, explicit odd $\theta_0 = -(A_0/N_0)\sin(N_0 x_2)\chi_0$, $u_0=0$) gradient blow-up | **FORCED** ($f_\theta, f_u \in C^\infty$ bounded derivatives) |
| `boussinesq-blowup` | 1,453 | 312,944 | **Forced 2D inviscid Boussinesq** ($\forall \kappa > 0$, odd $\theta, u$, compactly supported init) gradient blow-up | **FORCED** ($f_\theta, f_u \in C^\infty$ bounded derivatives) |
| `euler-blowup` | 1,114 | 807,103 | **Forced 3D incompressible Euler** (smooth compactly supported finite-energy init, $\int_0^T \|\omega\|_\infty dt = \infty$) | **FORCED** ($f \in C^\infty$ bounded derivatives) |
| *(compare: `navier-stokes/lean`)* | *~2,270* | *~600,000* | **Unforced 3D NS** (conditional on 1.4 TB DSS certificate) | **UNFORCED** + **VISCOUS** + **DSS** |

*Note:* Total `fluid_lean` = **3,748 Lean files, 1,230,649 lines**, all using `propext`, `Quot.sound`, `Classical.choice` only, and all **forced** (not unforced!).

### `papers/cc_unforced_euler.pdf`
- **Title**: *Finite-Time Singularity Formation for the Three-Dimensional Euler Equations*
- **Authors**: **Levent Alpöge, Tristan Buckmaster, and Matei P. Coiculescu**
- **Meta**: 55 pages, `755,042` B, compiled `Fri Nov 20 05:07:49 2026 CST` (same day as NS release!).
- **Mechanism (DIFFERENT from NS DSS!)**: **Smooth odd periodic data on $\mathbb{T}^3$**, bounded velocity, vorticity blow-up concentrated at origin, smooth velocity/$∂_t u$ limits away from origin — built from **localized Craik–Criminale waves** (multi-scale inductive endpoint problem, **NO 1.4 TB DSS certificate!**).
- **Outline**: §1 Intro (p.1), §2 Wave & amplification (p.10), §3 Localized waves over smooth parent (p.21), §4 Endpoint problem (p.23), §5 Localized wave → approx soln (p.26), §6 Initial wave & inductive step (p.39), §7 Common sequence (p.41), §8 Limit & terminal behavior (p.45), App A Hölder inverse (p.47), B Frequency cutoff (p.50), C Parameter inequalities (p.51), D Finite norms/coeffs (p.51), Refs (p.54).
