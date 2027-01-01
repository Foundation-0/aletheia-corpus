# Re-entry extracts (Stage A, second pass)

Sources opened in this pass are named below. No verdict is attached. Arbiter1 was left closed. `phase5_trackB_frontier_probe.json` was not re-opened.

## Two objects under `contanpe`

### C-PSCI

Object: `contanpe/PSCI`, file `t0_raw/portal_c/psci/Theory_Paper.md`.

Case-insensitive counts in that file: `zenodo` 0, `poincare` 0, `poincaré` 0, `weil` 0, `lean` 0, `divisor` 0, `method2` 0, `method 2` 0, `spectral` 4. The four `spectral` hits are sentences inside the PSCI note (π as a Fourier spectral parameter, Axiom 2 on spectral scaling, Planck’s spectral distribution). They are not links to `poincare-ecog` or to a Zenodo record.

### C-WEIL

Object: `contanpe/poincare-ecog` together with Zenodo concept `25760921`. Manuscript: `t0_raw/portal_c/poincare/Method2_Spectral_Ball_Paper.tex`. That manuscript opens by citing the PSCI integrals. The citation runs from the spectral manuscript to the notebook.

`t0_raw/portal_c/papers_README.md` prints both `https://doi.org/10.5281/zenodo.2576691` and `https://doi.org/10.5281/zenodo.25766912`, and the line “Github repo with full lean compute proofs to 240 digits” pointing at `mariobro-3/poincare-ecog`.

API dumps:

| record | file | concept | version relation | files |
| --- | --- | --- | --- | --- |
| 25766912 | `t0_raw/portal_c/zenodo/record_25766912.json` | `25760921` | index 2, `is_last: false`, parent recid `25760921`. Created 2026-12-29, publication date 2026-12-29. | `files` length 0 |
| 25851596 | `t0_raw/portal_c/zenodo/record.json` | `25760921` | index 4, `is_last: true`, parent recid `25760921`. Created 2026-12-31, publication date 2026-12-31. | one file, `Method2_Spectral_Ball_Paper.pdf`, size 522231, checksum `md5:cbb7d8d1b8b14ff473800acdc5f51228` |

`record.json` links `latest` to `https://zenodo.org/api/records/25851596/versions/latest`. The description HTML contains `ds-markdown ds-assistant-message-main-content`. `custom.code:codeRepository` is `https://github.com/mariobro-3/poincare-ecog-handoff-2026`. The description body points at `https://github.com/contanpe/poincare-ecog`.

Board seq 5 recorded HTTP 403 for Zenodo 25851596 from that network. The API document saved here was retrieved as the record above.

The MPFR receipt in the same repo (`t0_raw/portal_c/poincare/arip_130d_sweep_receipt.json`, already inventoried) prints cert 130 / work 220. The papers README prints “240 digits.”

## Portal B — Theorems 6.6 and 6.8 beside Paper I

Paper prose for the two series, from `t0_raw/portal_b/EQUATIONS_VERBATIM.md`:

> Among finite sets of reversed spins in ℤ^3 with 6ℓ² boundary bonds, a cube attains the largest volume, ℓ³. The coefficient of y^{3ℓ²} t^{ℓ³} in V^{−1} log Q_V has a strictly positive thermodynamic limit. For transcendental y this growth is used to rule out any algebraic differential equation for f_y(t) over ℂ(t), at all but countably many positive temperatures. Theorem 6.8, under its analyticity hypotheses, excludes logarithmic integrals of trigonometric polynomials in any finite number of angles at fixed temperature.
>
> Whether the isotropic zero-field pressure is D-finite in tanh K near K = 0 is stated as open (discussion §9, citing Li et al. 2026 = arXiv:2612.02396 §5.2).

`t0_raw/portal_b/PaperI_root.lean` header and theorem:

```
/-- **The exponential of the pressure series is not D-finite.** The series `e^{p(t)}`,
`p` the isotropic reduced high-temperature pressure series in `t = tanh² K`, satisfies no
nonzero linear differential equation with polynomial coefficients. ... This does not decide whether `p`
itself is D-finite (`IsotropicSeriesNotDFinite`, open). -/
theorem exp_isotropicSeries_not_isDFinite :
    ¬ IsDFinite (PowerSeries.map (algebraMap ℚ ℂ)
      ((PowerSeries.exp ℚ).subst isotropicSeries))
```

### Theorem 6.6

Challenge copy: `t0_raw/portal_b/reentry/PaperII.lean`, declaration `magnetic_transcendence_and_block_support`, label **C69 (Theorem 6.6)**. That copy ends `sorry`.

Index row, `t0_raw/portal_b/reentry/theorems_paperII_index.md`: proof path `Ising/PaperII/Results/MagneticField/BlockSupport.lean`. The same index lists Paper II targets 4.4, 4.5, 6.1, 6.2, 6.6, 7.2, 8.1, 8.2, (8.12), (8.13).

Statement clauses in the challenge file:

```
theorem magnetic_transcendence_and_block_support :
    (∀ (β : ℝ) (m : ℕ),
      (Function.support fun x : Fin m → CubicSite ↦ ∑ H ∈ blockGraphs (m + 1),
        mayerWeight cubicLattice β H (Fin.cons 0 x : Fin (m + 1) → CubicSite)).Finite ∧
      (Function.support fun x : Fin m → FreeGroup (Fin 3) ↦ ∑ H ∈ blockGraphs (m + 1),
        mayerWeight regularTree6 β H (Fin.cons 1 x : Fin (m + 1) → FreeGroup (Fin 3))).Finite) ∧
    ¬ IsDiffAlgebraic (fSeries.map toE0) ∧
    ¬ IsDiffAlgebraic (calF.map toE0) ∧
    ¬ IsDiffAlgebraic (calB.map toE0) ∧
    ∀ y : ℝ, 0 < y → y < 1 → Transcendental ℚ y →
      ¬ IsDiffAlgebraicOver (PowerSeries.mk fun m ↦ (latticeCorrCoeff (couplingOf y) m : ℂ)) ∧
      ¬ IsDiffAlgebraicOver (taylorAtZero (fy y)) ∧
      ¬ IsDiffAlgebraicOver (taylorAtZero (minusDensity y)) ∧
      ¬ IsDiffAlgebraicOver (calF.map (specAt (y : ℂ))) ∧
      ¬ IsDiffAlgebraicOver (calB.map (specAt (y : ℂ))) := by
  sorry
```

The comment above the theorem says the three formal conclusions have no real-parameter hypothesis, and the five specialized conclusions require a transcendental real `y` in `(0,1)`.

### Theorem 6.8 in the selected index, and the Onsager declaration that is in the library

The selected index file above has no row numbered 6.8. The challenge file’s ten theorems are C8, C9, C13, C16, C69, C18, C65, C67, C110, C106. None of those labels is 6.8.

Library excerpt saved from `Ising/PaperII/DifferentialAlgebra/Closure/Onsager.lean` as `t0_raw/portal_b/reentry/Onsager_p2R_onsagerType_excluded.lean`:

```
/-- **Consequence of Theorem A for the library's class** (compare `isoFld_not_onsagerType`, which
concerns the two-variable series `f(t, y)`): for `y₀ ∈ ℂ` transcendental over `ℚ`, no series of
Onsager type in the single variable `ξ` is equal to `𝓕(ξ, y₀)` or to `𝓑(ξ, y₀)`. -/
theorem p2R_onsagerType_excluded (y₀ : ℂ) (hy : Transcendental ℚ y₀)
    (F : MvPowerSeries (Fin 1) ℂ) (hF : OnsagerType F) :
    p2R_one ℂ F ≠ p2Q_calF ℂ y₀ ∧ p2R_one ℂ F ≠ p2Q_calB ℂ y₀
```

### Identification of the spin sum with `QV` (Theorem 4.5 / C9, equation (1.6))

The statement exists under the name `partition_function_and_coefficient_traces`.

Challenge copy, `t0_raw/portal_b/reentry/PaperII.lean` lines 500–553, ends `sorry`. Header: **C9 (Sections 2–3, Theorem 4.5 and equation (1.6)).**

Library copy, `t0_raw/portal_b/reentry/SpinNormalization.lean`: 83 lines, `sorry` count 0. Imports:

```
import Ising.PaperII.Results.Arithmetic.CoefficientReconstruction
import Ising.PaperII.Results.Pressure.AdditionalIdentities
import Ising.PaperII.Results.MagneticField.Density
```

This session did not recompile the library. The equality in both copies, for `L ≥ 3` and all real `K, h`:

```
torusPartitionFn L K h =
  Real.exp ((3 * K + h) * (L : ℝ) ^ 3) *
    ((QV L).map (eval₂RingHom (Int.castRingHom ℝ) (Real.exp (-4 * K)))).eval
      (Real.exp (-2 * h))
```

with `(QV L).coeff 0 = 1` and `0 < torusPartitionFn L K h`. Later clauses, for `L > 2n`: the normalized Kummer trace of `incidenceProduct` equals `evalTY (QV L)`; `newtonSum L m = G m` for `1 ≤ m ≤ n`; cyclic norms recover `Cpoly n`; the cyclotomic-field trace and the primitive-root average each recover `(Bpoly n).coeff k`.

Index sentence (`theorems_paperII_index.md`): in Eq. (4.35), `Pal_n(y)` is the polynomial called `Bpoly n`. The C9 row says both the field trace (4.45) and the root average (1.6) recover each `a_{n,k}`.

### First three Pal polynomials and Appendix D numerals

From `t0_raw/portal_b/EQUATIONS_VERBATIM.md`, matched by `t0_raw/portal_b/b_nk_n1_to_34.csv`:

```
Pal_1(y) = 1 + y + y^2
Pal_2(y) = 3 + 6y + 9y^2 + 8y^3 + 7y^4
Pal_3(y) = 10 + 30y + 60y^2 + 85y^3 + 105y^4 + 84y^5 + 64y^6
```

Appendix D, which that sheet says is outside the Lean formalization:

```
k_B T_c / J = 4.51151873
α ≃ 0.11015 at δ = 0.52
δ = 0.49 → α = 0.11107
δ = 0.55 → α = 0.10892
```

## Portal A — ImageNet `g_c` and the 241-block

Files: `t0_raw/portal_a/reentry/im63_model.py`, `im63_freeze.md`, `round2_task.md`, `seed.md`.

Import lines of `im63_model.py`: `math`, `os`, `numpy`, `PIL.Image`, `torch`.

`directions` builds an 8-bin histogram from `atan2(dy, dx) * 4/π`. `descriptor` returns `(h / (h.sum(-1) + 32)).sqrt()`. `residuals` returns the concatenation of `mass - N*prior`, `(m - u*mass)*inv`, and `0.707107*var`, divided by `sqrt(prior)`.

Freeze note, author’s Chinese, rendered here as the quantities it names:

- 992 diagonal Gaussian components, 9 Lloyd updates, 15 EM steps, variance floor 0.14.
- Near gradient-whitening PCA 62, surround 40, color and geometry 18. Assignment uses the near 62 plus the first 9 color coordinates.
- Nine short sides 480, 384, 288, 204, 144, 102, 72, 51, 36.
- `992 × 241 = 239,072`. Each coordinate is multiplied by `16 * sqrt(239072)`, rounded, clamped to ±127, stored as int8. The same scale is `code()` in `im63_model.py`: `(x * (16 * sqrt(x.size(1)))).round().clamp_(-127, 127)`.

Coordinate penalty in the freeze note: `8 × [clip(between-class share / its median, 0.3, 5)]^(−0.75)`. Hard-sample between-class coefficient fixed at 0.65 in `start/regime.py`. Final solution has beta 0. Solve is block Cholesky.

Compression in the freeze note: per-component class scale and per-coordinate step, quantised in units of 80 and 48. The 64 coordinates of smallest root-mean-square are stored at 1 bit, the other 177 at 2 bits, order shared across components. Reverse-triangular error pass in blocks of 512.

`score_ratio` in `im63_model.py`:

```
def score_ratio(q,par,upper,k=25):
    idx=q.topk(k).indices
    selected=par['other'][idx].long()
    z=q.clamp(-2.,upper).gather(1,selected.flatten(1)).view(len(q),k,-1)
    g=(z*par['linear'][idx].float()).sum(2)+par['offset'][idx]
    c=par['coeff'][idx]
    raw=par['quads'][idx].flatten(0,1)
    v=unpack(raw,4).view(*z.shape,c.size(-1)).float()-7.5
    proj=(z[:,:,:,None]*v).sum(2)
    g=g+(proj.square()*c).sum(2)
    return t.zeros_like(q).scatter_(1,idx,g.clamp_(-10.,10.))
def rank(score,par,cfg):
    z=score/score.std(1,keepdim=True).clamp_min(1.e-8)
    return z-par['freq']+cfg['strength']*score_ratio(z,par,cfg['upper'])
```

`expand` unpacks the 1-bit plane centered at 0.5 and the 2-bit plane centered at 1.5, then multiplies by `scale/80 * step/48`.

The freeze note’s inference sentence: subtract `0.5` times a log relative false-alarm frequency from every class, then add `0.25` times the conditional log-density ratio on the original top 25, that ratio clamped to `[−10, 10]`.

### Where the 16,000 images sit, in the files that name them

`seed.md` (fresh-run prompt): archive 1,281,167; fit 1,265,167; dev 16 per class, 16,000. It calls dev “训练内 dev”. After the frozen fit is written, “之后才将 dev 加入训练”, and the last fit uses all 1,281,167 images and labels at seed 0. The same prompt says “绝不访问、预测、索取或使用官方集或 ImageNetV2.”

`round2_task.md`: archive 1,261,167; fit 1,245,167; dev 16,000, 16 per class. “仅 fit 可用于学习……禁止使用 dev 训练或校正分数.” The first 16,000 rows of `order.npy` are dev and the rest are fit.

`im63_freeze.md` (the frozen 6.3 Astra recipe): first training uses all 1,245,167 fit images and labels. The 16,000 dev images take part only in comparison and verification.

`t0_raw/portal_a/beating-neural-nets.en.md`: two rounds of selection by top-1 on 16,000 development images; “I retrained the winner of round two on the full training set. It scored 66.0% top-1 on the official validation set.”

None of these four files contains a sentence that the 16,000 rows are rows of the 50,000 official validation images. `1,245,167 + 16,000 = 1,261,167`. `1,265,167 + 16,000 = 1,281,167`.

## Portal A — Go update inside `solution.h`

Source checked: `go/6.3/selected/solution.h`, 1,886 lines. The substring `bump` occurs 0 times. Excerpt: `t0_raw/portal_a/reentry/go63_fit_excerpt.h`.

`Model::fit` comment: “Fit one categorical distribution at a time by iterative proportional fitting. Each position supplies one unit of mass, distributed over available moves by the product of all current ratios.”

Constants in `namespace cfg`: `shrink = 1.1f`, `winBoost = 1.55f`, `keepStone = 0.61f`, `retain = 0.28f`.

Per position: `v[q] = sqrt(count) * count`, `total` their sum. Mass starts at 1, is multiplied by `winBoost` when `(margin_black > 0) == (side_to_move == 1)`, and by `keepStone` when `fin.color[played] != side_to_move`. A legal move with `v[q] == 0`, not the played move, and distance greater than 5 from both the last and previous move, gets weight 9 and is skipped when `rng.r(weight)` is nonzero.

```
float freq = 0.50f * (q == p) + 0.5f * v[q] / max(total, 1.f);
```

Five passes over feature groups `k`. Smoothing table:

```
constexpr float smooth[K] = {40,40,13,9,9,10,9,8,14,7,9,8,9,12,12,10,10,13,12,11,10};
```

```
replacement = (observed[i] + smooth[k] * cfg::shrink)
            / (expected[i] / old + smooth[k] * cfg::shrink);
rate[i] = clamp(replacement, 0.008, 160);
```

Then `lograte[i] = log(rate[i])`, and when the previous vector has the same length:

```
lograte[i] += cfg::retain * (old[i] - lograte[i]);
```

Reply bytes are blended with the same `retain`. `fit.cc` parses self-play text and calls `model.fit(games, seed)`. `feedback.py` returns three win rates.
