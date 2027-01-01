# BUCKMASTER NAVIER-STOKES — FULL RAW T0 DEEP ANATOMY

Harvest date: 2026-12-31. Workspace: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/buckmaster_ns_full_t0/`

---

## 1. WHAT EXACT PDE / THEOREM IS PROVED

**Paper:** *Finite-time blow-up for the Navier–Stokes equations* by **Levent Alpöge and Tristan Buckmaster** (89 pages, version of 31 December 2026).

**PDE:** The unforced 3D incompressible Navier–Stokes equations on ℝ³ and on the 3-torus 𝕋³:

```
∂_t u + (u·∇)u = νΔu - ∇p,   ∇·u = 0
```

**Main Theorem (Theorem 1.1, verbatim from `lean/README.md`):**
> For every viscosity ν > 0, there exists a smooth, compactly supported, divergence-free datum on ℝ³ for which the Navier–Stokes equations have **no solution that is smooth on [0,∞)×ℝ³ and has bounded energy**. On the torus: a smooth divergence-free datum of period one in each coordinate for which there is no solution smooth on [0,∞)×ℝ³ whose velocity keeps this periodicity.

The solutions constructed by the paper are smooth up to a finite time T, at which they **blow up at the rate (T−t)^(−1/4)** and converge to a **discretely self-similar (DSS) profile** in self-similar variables.

**Formal Lean statements (from `lean/Challenge.lean`):**

- `BreakdownOnSpace`: `∀ ν > 0, ∃ u₀ : Space → Space, ContDiff ℝ ∞ u₀ ∧ HasCompactSupport u₀ ∧ (∀ x, divergenceAt u₀ x = 0) ∧ ¬ ∃ (u p), IsSmoothSolution ν u₀ u p ∧ ∃ C, ∀ t ≥ 0, ∫⁻ x, ‖u t x‖² ≤ C`
- `BreakdownOnTorus`: same but with periodic datum and periodic velocity constraint.

**Hypothesis that triggers breakdown (`PeriodicSimilarityProfileExists`):**
> ∃ smooth W(s,y), q(s,y) solving the **self-similar Navier–Stokes equations** (`SimilarityResidual W q s y = 0`), with W divergence-free, not identically zero, and **discretely self-similar**: `W(s+P, y) = R·W(s, R⁻¹y)` for a period P > 0 and a linear isometry R (possibly orientation-reversing).

**Decay conditions (verbatim from Challenge.lean):**
- `|∇ʲW(s,y)| ≤ C(1+|y|)^(−1−j)` for j = 0,1,2
- `|∇q(s,y)| ≤ C(1+|y|)^(−3)`

**The self-similar residual (verbatim from Challenge.lean):**
```
SimilarityResidual W q s y :=
  ∂_s W + (1/2)·W + (1/2)·(y·∇)W - ΔW + (W·∇)W + ∇q
```

**Weak profile variant (`WeakPeriodicSimilarityProfileExists`):** W bounded in L⁶, ∇W bounded in L² uniformly in s, second derivatives square-integrable over a period, solves the profile equation in the sense of distributions against divergence-free test fields, periodic up to a linear isometry, not identically zero.

**Fractional variant (`FractionalChallenge.lean`):** viscous term ν(−Δ)^α with 1 < α < 5/4. Decay: `|∇ʲW| ≤ C(1+|y|)^−(2α−1+j)`, `|∇ʲ⁺¹q| ≤ C(1+|y|)^−(4α−1+j)`. Specific exponent α = 501/500 is used in `FractionalCellSystemChallenge.lean`.

---

## 2. EXACT MATHEMATICAL ARCHITECTURE OF THE PROOF

### 2.1 Ansatz / Profile

- **Discretely self-similar (DSS) profile** W(s,y) with period P and isometry R: `W(s+P, y) = R·W(s, R⁻¹y)`.
- The certificate data describes a **trial field** `W^q = W₀ + Σᵢ qᵢWᵢ` with **k = 48 real parameters** |qᵢ| ≤ rᵢ (from `navier-stokes-certificate-audit/RESULTS.md`).
- A **simpler second model** W^s of the profile is also stored.
- **48 adjoint fields** ζⱼ and forces are part of the data.

### 2.2 Linearised Operator and Coercive Estimate

The proof rests on a **coercive estimate** for the linearised Navier–Stokes operator about the profile. From `lean/NOTICE`:

> The conditions include that the equations linearized about each profile satisfy the stated **coercive estimate**; that the amount by which each profile fails to solve the self-similar equations (the **residual**), with auxiliary fields times the profile's multipliers added as a force, satisfies stated bounds; that the **quadratic form frozen at each profile is bounded below** as stated.

From `CoerciveChallenge.lean` (via NOTICE), the coercive estimate is built from:

- **Multiplier inequality**: weights attached to modes of a perturbation in time and in angle about an axis (modes indexed by pairs of a **time frequency** and an **azimuthal order** n).
- **Theorem `mode_azimuthal_gain`**: for |n| ≥ 2, at almost every point: `|mode|²·(|n|−1)²/r² ≤ |∇mode|²` and `|∇mode|²·(|n|−2)²/r² ≤ |∇²mode|²`, where r is distance to the axis.
- **Theorem `stretch_mean_bound`**: the integral of the stretching term over one period and all rotations about the axis is at least −2π times a sum of nonnegative terms, one per mode.
- **Theorem `multiplier_density`**: an integrated positive density is bounded by an integrated negative density up to a stated gap.

### 2.3 Basis Functions, Truncation, Interval Arithmetic

**From `navier-stokes/README.md` (verbatim):**
> The program uses interval arithmetic: **double precision and pairs of double precision numbers on graphics cards**, and the **Arb library through FLINT, with 200 bits in the final step**. A complete run on **eight NVIDIA H200 cards** ended with PASS.

**From `navier-stokes-certificate-audit/ASSUMPTIONS.md`:**
- CUDA 13.0.1, PyTorch 2.9.1 (CUDA 13.0 build), NumPy 2.5.5, **python-flint 0.9.0 with FLINT 3.6.0**, Triton 3.5.1, Python 3.13.5, GNU C library 2.39, NVIDIA H200 cards, Intel Xeon Platinum 8592+.
- CUDA math functions have relative error at most **3.1u** (`exp`, `log`, `log1p`, `cosh`) or **5.1u** (`sin`, `cos`, `tan`, `asin`, `acos`, `atan2`, `pow`, `hypot`), with u = 2⁻⁵³.
- cuBLAS matrix products: error bound of a sum of products per entry; verified by repetition on card and comparison in ball arithmetic on processors (~1.2·10¹³ numbers checked, none failed).

**Basis/polynomial models (from audit `RESULTS.md` and file names):**
- **Legendre polynomials** (`Audit/Common/CellForm/Legendre.lean`)
- **Bernstein polynomials** (`Audit/Common/BernsteinMarkov.lean`, `nsorbit/bounds/bernstein.py`)
- **Fourier labels** in time and azimuthal angle (modes indexed by time frequency + azimuthal order n)
- **Polynomial models on cells** (stage 7 of Julia verifier: "Polynomial models on the cells and pointwise estimates")
- **Splines** replacing forcing fields (`holds` stage: "L² distance between the true forcing fields and the splines")
- **Cell mesh**: cells named by three numbers (level, i, j); blocks numbered from 0; tree structure of cells

**Arithmetic backends (from `nsorbit/arith/`):**
- `balls.py` — Arb-style balls (midpoint of two doubles + radius)
- `backends.py`, `precision.py` — precision management
- `fma_products.py`, `residue_product.py` — fused multiply-add and residue products
- CUDA kernels: `balls.cuh`, `exact_arith.cuh`, `fma_product.cu`, `front_kernels.cuh`, `residue_product.cu`, `short_products.cuh`
- Exact integer matrix products via Triton (8-bit integers with 32-bit sums)

### 2.4 Certificate Data in `tristanbuckmaster/navier-stokes-certificate` (HF Dataset)

**Total size: 1,362,896,250,880 bytes (~1.36 TB)**, one tar archive cut into 7 parts:

| File | Bytes | SHA-256 |
|------|------:|---------|
| `alpha1.tar.part00` | 195,000,000,000 | `2c58c548...c826` |
| `alpha1.tar.part01` | 195,000,000,000 | `87383805...32ac` |
| `alpha1.tar.part02` | 195,000,000,000 | `70310d20...48f5` |
| `alpha1.tar.part03` | 195,000,000,000 | `b43c534b...0454` |
| `alpha1.tar.part04` | 195,000,000,000 | `d7c85385...212f` |
| `alpha1.tar.part05` | 195,000,000,000 | `f0efffd8...16f` |
| `alpha1.tar.part06` | 192,896,250,880 | `ad026fb4...3340` |

**Contents (from HF README.md, verbatim):**
> The approximate discretely self-similar profile, and what is needed to control its perturbations (the **weights and meshes for the coercive estimate**, and the **finite-rank part**). The archive holds **80,670 data files**.

**Data hash (from `navier-stokes/README.md`):** SHA-256 of the list of data files is `3f7a335b84b6c7631742cacc5343dfcd11cf72f5221ff79b2b9268790b4b22c5`.

**Program source hash:** SHA-256 of sorted list of SHA-256 values of its **153 source files** is `975a6c1bd0b6abffe03e61fcf6b7a999b6915c1561ba88f05d2eb14ae652e142`.

### 2.5 What Each Repo Checks

| Repo | Role | Key Content |
|------|------|-------------|
| `navier-stokes` | Paper + Lean formalization + certificate program | 89-page PDF, ~2,270 Lean files / 600K lines in `lean/Breakdown/`, `nsorbit` Python/CUDA verifier (145 .py + 8 .cu/.cuh files) |
| `navier-stokes-certificate-audit` | Function-by-function audit of the numerics | 1,012 files: per-function `.md` pages + `.lean` proofs, ASSUMPTIONS.md, CUDA.md, LIMITS.md, RESULTS.md, FUNCTIONS.md, LEAN_SCOPE.md |
| `navier-stokes-certificate-julia` | Independent Julia re-verification (WIP) | **328 of 866 conditions (38%) proved**; stages 1-5 complete, stage 6 partial, stages 7-14 not proved. **Source code not yet in repo.** |
| `fluid_lean` | Earlier/related Lean formalizations | `affinecore/`, `boussinesq-blowup/`, `euler-blowup/` — 3,806 files |
| `tristanbuckmaster.github.io` | Academic Jekyll theme | Personal website |

**Julia verifier 14-stage breakdown (from STATUS.md):**

| Stage | Content | Proved/Total |
|-------|---------|-------------|
| 1-3 | Mesh, parameters, weight functions | 133/133 |
| 4 | Structure of stored fields | 102/102 |
| 5 | Bounds for the second model | 55/55 |
| 6 | Coefficients of the quadratic form | 38/52 |
| 7 | Polynomial models on cells, pointwise estimates | 0/55 |
| 8 | Approximation of forcing fields and generators | 0/14 |
| 9 | Quadratic form of each cell | 0/130 |
| 10 | Row tests, symmetry plane, unresolved labels, exterior | 0/115 |
| 11 | Forcing fields and generators | 0/45 |
| 12 | Residual and adjoint fields | 0/68 |
| 13 | Elimination and count of negative directions | 0/64 |
| 14 | Final inequalities | 0/33 |
| | **TOTAL** | **328/866 (38%)** |

**Audit repo — what it establishes (from RESULTS.md):**
- Two halves: (1) bounds a **quadratic form from below**; (2) bounds how far W^q is from a solution (the **residual**). Last stage combines them.
- Quadratic form stages: `cell_suprema`, `bounds_second_model`, `weights`, `holds`, `cell_models`, `plane_patches`, `leaves`, `tree_parts`/`trees`, `global_leaf`, `exterior`, `assembly`/`count`.
- Final test: number n₋ of negative squares equals number b of free real unknowns (`n₋ = b`), guaranteeing coercivity after fixing side conditions.
- Distance-from-solution stages: residual D^q of W^q, L² norm N over space and one period, for all q with |qᵢ| ≤ rᵢ.

**CUDA-specific audit issue (from Mastodon 4/5 and ASSUMPTIONS.md):**
> NVIDIA does not guarantee the accuracy of functions like `exp`, or of its matrix products (cuBLAS). So we checked the values from our run, number by number, against proved error bounds. All passed. — All 222 work units passed with ~2.3·10¹³ values checked.

---

## 3. GAPS IN OUR PREVIOUS `continuum#114` (`vibe_swarm_ultra_headliner_buckmaster_why_peel`)

Being brutally honest (Law 1 + SOP-26), our previous analysis likely missed or approximated:

1. **The exact theorem statement.** We may have said "Navier-Stokes blowup" generically. The actual result is: for **every** ν > 0, there exists smooth compactly-supported divergence-free data on ℝ³ (and separately on 𝕋³) with **no global smooth solution of bounded energy**. The blowup rate is **(T−t)^(−1/4)** and solutions converge to a **discretely self-similar profile** — not continuous self-similar, but *discrete* (period P with isometry R).

2. **The profile equation.** The self-similar residual is `∂_s W + ½W + ½(y·∇)W − ΔW + (W·∇)W + ∇q = 0` — a specific rescaled form, not the original NS.

3. **The decay exponents.** `|∇ʲW| ≤ C(1+|y|)^(−1−j)` for j=0,1,2 and `|∇q| ≤ C(1+|y|)^(−3)` — specific polynomial decay rates.

4. **The certificate architecture.** The proof does NOT directly construct the profile. It constructs a **certificate**: 48-parameter trial field W^q = W₀ + ΣqᵢWᵢ, a second model W^s, 48 adjoint fields, weights, meshes, and then verifies ~866 inequalities via interval arithmetic. The coercive estimate is for the **linearised operator about a model profile**, closed by a **multiplier inequality** with Fourier-azimuthal mode weights.

5. **The scale of computation.** 1.36 TB of certificate data, 80,670 files, 8× NVIDIA H200 GPUs, 153 source files, ~2.3·10¹³ values checked for CUDA math function accuracy alone. This is one of the largest computer-assisted proofs in PDE history.

6. **The audit infrastructure.** A separate 1,012-file repo auditing every function's rounding behavior, with Lean proofs of error bounds for individual functions (not end-to-end). The distinction between "Lean proof" and "proof on the page" is critical.

7. **The Julia re-verification is only 38% complete** (328/866 conditions). The original verification is Python/CUDA only. There is no completed independent CPU-only verification.

8. **The fractional Navier-Stokes variant** (α = 501/500) is formalized but unused by the main paper.

9. **The `fluid_lean` repo** contains separate Euler blowup and Boussinesq blowup formalizations — related but distinct results.

10. **Open issues in the main repo** reveal known gaps: undocumented `modelLabels` restriction (issue #29), undocumented pin-value reparametrization (#28), `small_third` weaker than paper's (7.27) (#27), comparator gaps where 8 theorems have no comparator (#26).

---

## 4. MASTODON THREAD (SOP-18) — FULL CONTENT

**Thread:** `https://mastodon.social/@tristanbuckmaster/117883185303731119` (5 posts, 2026-12-31)

**1/5** (id: 117883185303731119):
> The certificate for our unforced Navier–Stokes blow-up result is now public. I am sorry for the delay, we were held back by red tape. Anthropic approved the release of the DSS profile on 16 December and of the remaining data on 27 December. I have since run the whole verification at NYU, and it passes. A huge thanks to Shenglong Wang (NYU High Performance Computing), who set aside compute for us over the holidays and promptly granted all our requests.

**2/5** (id: 117883186605588655):
> The data (1.4 TB) consists of the profile and what is needed to control perturbations of it: the weights and meshes for the coercive estimate, and the finite-rank part. The program checks all the inequalities needed in the proof, with rigorous error bounds.
> Paper, Lean, program: https://github.com/tristanbuckmaster/navier-stokes
> Data (Hugging Face): https://huggingface.co/datasets/tristanbuckmaster/navier-stokes-certificate
> Video: https://cims.nyu.edu/~tristanb/navier-stokes-blowup.mp4

**3/5** (id: 117883187321464619):
> While waiting on Anthropic's approval, I used public models (mainly Claude, also Gemini) and the NYU cluster to look for the profile without access to the original code, starting point or profile. This produced an approximate solution from scratch. Reaching the accuracy required by the certificate is later work.

**4/5** (id: 117883188799616913):
> We also audited the verification program, function by function, with many of the proofs in Lean. One issue was CUDA: NVIDIA does not guarantee the accuracy of functions like exp, or of its matrix products. So we checked the values from our run, number by number, against proved error bounds. All passed.
> https://github.com/tristanbuckmaster/navier-stokes-certificate-audit

**5/5** (id: 117883189451774314):
> I am also writing a second, separate verification in Julia that needs no GPUs. It is not finished, and the page shows how far it is.
> https://github.com/tristanbuckmaster/navier-stokes-certificate-julia

**Reply from Balling@mathstodon.xyz** (id: 117883590243447854):
> https://members.loria.fr/PZimmermann/papers/glibc244.pdf — This paper measured accuracy of exp and such functions. CUDA too.

---

## 5. HOST CAPABILITY CHECK

| Tool | Available? | Notes |
|------|-----------|-------|
| `julia` | **NO** | Not installed |
| `flint` (CLI) | **NO** | Not installed |
| `python-flint` | **NO** | ModuleNotFoundError |
| `arblib` | **NO** | ModuleNotFoundError |
| `gh` | YES | v2.105.0, authenticated as `ahrazzle` |
| `hf` | YES | v2.4.0, authenticated as `ahrazzle` |
| `git` | YES | /usr/bin/git |
| `python3` | YES | /usr/bin/python3 |
| CUDA | Present at `/opt/cuda` | But no H200 GPUs on this host |

**Conclusion:** We cannot run the Julia verifier or the Arb/FLINT final step locally. The Python/CUDA verifier needs 8× H200 GPUs and 1.4 TB of data — neither available here.

---

## 6. TOP 5 HIGHEST-LEVERAGE BREAKTHROUGHS UNLOCKED

1. **The exact DSS profile equation and decay rates** are now known verbatim. Any attempt to reproduce or extend this work can start from the precise self-similar residual `∂_sW + ½W + ½(y·∇)W − ΔW + (W·∇)W + ∇q = 0` with `|∇ʲW| ≤ C(1+|y|)^(−1−j)`, rather than guessing at the scaling.

2. **The certificate schema is fully mapped.** The 14-stage Julia verifier STATUS.md gives an exact roadmap of all 866 conditions that need verification. The audit repo's per-function pages provide a template for how to structure an independent verification effort — each function gets a math page + Lean error-bound proof.

3. **The CUDA numerics problem and its solution are documented.** NVIDIA's `exp`/cuBLAS accuracy is not guaranteed; the audit checked ~2.3·10¹³ values against proved bounds. Anyone building a GPU-based PDE certificate now has a proven methodology for handling untrusted GPU math libraries.

4. **The coercive estimate architecture is explicit.** The multiplier inequality with Fourier-azimuthal mode weights, the `mode_azimuthal_gain` theorem ((|n|−1)²/r² and (|n|−2)²/r² gains), and the tree-based Schur complement elimination with negative-direction counting (`n₋ = b`) provide a concrete blueprint for stability proofs of DSS profiles.

5. **The 1.36 TB certificate data is catalogued with SHA-256 checksums.** While we cannot download it (137 GB free vs 1.36 TB needed), the exact file list, sizes, and hashes are recorded. If disk space becomes available, `sha256sum -c SHA256SUMS.parts && cat alpha1.tar.part* | tar -xf -` is the exact unpack procedure. The data hash `3f7a335b...b22c5` allows verification of integrity.
