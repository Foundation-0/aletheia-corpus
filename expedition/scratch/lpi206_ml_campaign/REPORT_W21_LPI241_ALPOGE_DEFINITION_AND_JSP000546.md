# REPORT W21 LPI-241 | Alpoge shared-root definition and dawncx0825 JSP-000546

**Date:** 2026-12-21
**Model:** `subq-savant-1.4-free`
**Scope:** Track 1, Raz's open Chromium tab lead, the `lsernau` public author graph, the shared root of the Alpoge `abc` and Riemann hypothesis proofs, Law 5 and SOP-27 distillation, and the ML / `LPI-239` transfer audit. Track 2, the `dawncx0825/JSP-000546` Erdos 672 portal, the `dawncx0825` author graph, three SOP-19 interpositions and new portal IDs 758 to 760.
**Method:** SOP-9 repository state, SOP-10 author graph, SOP-18 nested portals, SOP-19 Turn-0 interposition, Law 5 Stage A to Stage B, SOP-27 T1 to T4. Source, git, Lean-text and metadata excavation only. Zero PyTorch run, zero `lake build`, zero GPU job.
**Tags:** `N0` existing or verified by upstream, `N1` new local synthesis from exact sources, `N2` new ground, `CANDIDATE` Turn-0 hit not yet an exact transfer, `OBSTRUCTION` explicit non-transfer.
**Receipts:** this session's working copies existed under `/tmp/lpi241_savant` and were removed at the end as required. Every SHA below is copied from git or `gh api`.

---

## 0. Executive summary

1. **Share link:** `https://share.google/aimode/EMETChVpHGE8L7fbD` returns `HTTP 200` and redirects to `https://www.google.com/search?q=abc+proof&...`, which is a JavaScript-only Google Search shell with a `<noscript>` enable-JS redirect. No readable text is served. Status recorded as **`SHARE_LINK_REQUIRES_BROWSER_PASTE`**. No CAPTCHA, consent wall or bot gate was bypassed, and no second fetch was made.
2. **`lsernau` public graph:** exactly 2 public repositories, `abc-lean` (Apache-2.0, `main @ 6b1a33c1a329`, 42 stars) and `grh-lean` (Apache-2.0, `main @ 72fead102f66`, 1,376 stars). One closed PR on `abc-lean` (#1), one open PR on `grh-lean` (#14). No other branches.
3. **The shared root (N1, exact import closure):** the RH branch `New.Zeta.RiemannHypothesis.Main` and the `abc` branch `New.Vojta.Abc.Rational` share 491 modules. That includes all 33 `New.Seed` modules, 59 `New.Model` modules, 47 `New.ModP` modules, 33 `New.Lift` modules, 31 `New.Foundations` modules and 10 `Definitions` modules. No `New.Zeta` module is in the `abc` closure and no `New.Vojta` module is in the RH closure. The shared definition stack is `RankModule` (`dim W = 1`, subspaces are events, dimension is probability) then `GaussianModel` (a filtration `F(x)_b` for every Gaussian variable `x`) then `AdelicModel` (lattices at every prime plus a height `η`, imitating a Hermitian vector bundle over `𝓞 K` with its Arakelov degree). The `AdelicModel` existence theorem states in its own docstring that `New.WittVanishing.DigitHeight.Scales` and `New.Zeta.CastelnuovoSeveri` use it, one branch each. If a single declaration must be named, it is **`AdelicModel` at `src/New/Model/Adelic/Defs.lean`**.
4. **Track 2:** `dawncx0825/JSP-000546 @ 42df82f64f7d85cf791057d154f135521ba10885` has 232 Lean files and 19,123 lines, Lean 4.34.1, Mathlib `d13f23b7`, and 810 locked modules from `openai/math @ d8a83e95`. It proves the negative answer to Erdos 672 for every primitive progression of length at least 4 and every exponent at least 2. Axioms are `[propext, Classical.choice, Quot.sound]`. It has **no top-level license**, which is a K-11 reuse flag. Its companion paper is 5 pages and its supplement 29 pages.
5. **`dawncx0825` author graph:** 34 public repositories, dominated by JSP Erdos formalizations (Erdos 672, 137, 212, 267, 364, 366, 489, 521, 654, 701, 931, 939, 1075, 1155 and others), plus two Written on the Wall counterexamples, a modularity formalization over `openai/math`, a real Qwen3-VL RL training repository (`PTD-PO-repo`) and a small agent harness.
6. **New portals:** 758 `lsernau/abc-lean`, 759 `dawncx0825/JSP-000546`, 760 `dawncx0825/PTD-PO-repo`.

---

# Track 1 | The shared root of the `abc` and RH proofs

## 1.1 Raz's open Chromium tab lead

Command and exact result:

```
curl -sL --max-time 12 -A "Mozilla/5.0 (X11; Linux x86_64)" https://share.google/aimode/EMETChVpHGE8L7fbD
HTTP 200 final https://www.google.com/search?smstk=...&q=abc+proof&csuir=1&aep=34&... bytes 94135
<title>Google Search</title>
<noscript>... Please click <a href="/httpservice/retry/enablejs?sei=...">here</a> if you are not redirected within a few seconds.</noscript>
```

The body is Google's JavaScript bootstrap with base64 source maps, not the AI Mode answer. There is no readable answer text, and no consent page or CAPTCHA was present to solve. Per the hard rule:

> **Status: `SHARE_LINK_REQUIRES_BROWSER_PASTE`.**

The link's content is therefore **not** evidence in this report. Everything below comes from public primary sources.

## 1.2 `lsernau` public repository, branch and PR inventory (SOP-9 / SOP-10)

`gh api users/lsernau`: login `lsernau`, name null, company null, location null, bio null, `public_repos = 2`, followers 105, following 0, account created 2013-05-27.

| Field | `lsernau/abc-lean` | `lsernau/grh-lean` |
|---|---|---|
| URL | https://github.com/lsernau/abc-lean | https://github.com/lsernau/grh-lean |
| Description | A Lean 4 proof of the ABC conjecture and several related conjectures | A short Lean 4 proof of the Generalized Riemann Hypothesis |
| License | Apache-2.0 (Copyright 2026 Anthropic PBC) | Apache-2.0 (Copyright 2026 Anthropic PBC) |
| Pinned commit | `6b1a33c1a32933e35fb9584b09ac00f74f4eea16` (2026-12-18, "Initial release") | `72fead102f663d5c7a407964a13dc0cf9d977207` (2026-11-25, "Lean proof of GRH") |
| Branches | 1 (`main`) | 1 (`main`) |
| Pull requests | 1, **CLOSED** (#1 `feat/sharpen-explicit-abc-constant`, head `d8e7713d153b`, "Sharpen explicit ABC constant to exp(2^(2^(23n/2+84)))...") | 1, **OPEN** (#14 `ci/lean-build-1210`, head `212ad3bbe097`, "ci: add Lean build workflow (grh + grh-compact)") |
| Issues | 0 | 13 open issues+PRs by GitHub's count (it includes PR #14) |
| Stars / forks | 42 / 7 | 1,376 / 182 |
| Lean files / lines | 2,515 / 559,279 (repo inventory) | 1,601 (805 in `grh/`, 796 in `grh-compact/`); 477,151 + 112,854 lines |
| Toolchain | `leanprover/lean4:v4.36.0`, Mathlib `v4.36.0` (`fc4f59e5`) | `leanprover/lean4:v4.35.0`, Mathlib `56a00585` |
| Upstream basis | Alpoge et al. release, rewritten by Luke Sernau with Claude | Levent Alpoge's proof, rewritten with Anthropic colleagues and Claude |

`abc-lean` is a single-commit drop with a Mathlib-shaped layout: `src/Definitions` (46 files), `src/Lib` (1,560 files), `src/New` (the argument), `src/Theorems` (39 theorem files plus 27 bridge files), plus `Statements.lean`, `Check.lean` and `Challenge.lean`.

## 1.3 Cross-revisit of local and public primary materials

| Material | Location | State |
|---|---|---|
| Alpoge remark PDF | `scratch/portal_lsernau_abc_lean/alpoge_site/remark.pdf`; refetched this session from `https://alpo.ge/remark.pdf` | SHA-256 `3fc97784b71ddd44ff8aa0a177e99622a1c61b13cfa843a0989ee4a7a0cfeb8d`, 4 pages. Matches Portal 547's recorded hash. |
| 41 statement files | `statements_only.tar.gz` from `https://alpo.ge/statements_only.tar.gz` | SHA-256 `8320c39d8c43ba74d4ba5d3b2e3bb87a6340764d1c2e5d923d3f99f848636796`, 69,913 bytes, 41 files, all `:= sorry`. |
| Independent verification page | `https://math.mit.edu/~drew/alpoge-anon-claude/` (fetched this session) | 41/41 statements pass eight checks each (448 checks), 50 whole-closure replays, only the three standard axioms. Sutherland, MIT, Lean v4.34.1 and Mathlib `d13f23b7`. |
| LPI-88 excavation | `scratch/portal_alpoge_dec14_2026/{FINDINGS.md,link_dag.json,interpose_alpoge.json,PREREG_LPI88.json}` | Interposition `sha256:a36d4ffe04de51c2`; link DAG `sha256:9f6c3af47575f241`. |
| LPI-144 excavation | `scratch/portal_lsernau_abc_lean/{ALPOGE_REMARK_AND_CONVERGENCES.md,ENGINE_DISSECTION_AND_SOP27.md,ENGINE_FINDINGS.md,REMARK_FINDINGS.md,REPORT_FULL_EXCAVATION.md}` | Prior reading of the same release. No prior identification of a shared definition. |
| Deobfuscated release | `/var/tmp/portal_alpoge_dec14/alpoge-lean-deobfuscated`, also `~/.cache/aletheia-work/alpoge_base` (775 MB) | `87497b092c49`, 697 MB, `Edition/`, `Guides/`, `Notes/`. |
| Full RH archive mirror | `1337isnot1337/riemann-hypothesis-solved @ 6193bb5ef618`, shallow clone this session | 1.7 GB, 175,187 Lean files, 14-part release. Portal 745. |
| `openai/math` | `d8a83e95f2784780115951f4e26343f0de305676` | Read through `JSP-000546`'s `oai-lock.json` (810 locked modules), not cloned. |

The remark's own account of the mechanism, verbatim from `pdftotext` (note: OCR of the PDF loses some exponents, so this is quoted only as prose):

> "In Stepanov's argument resolving Riemann over function fields one uses a divisor involving multiplicity. This argument is a descendant of Stepanov's, but multiplicity is hard to find over the integers, corresponding to something like differentiating whole numbers. The simple, new, Fourier-analytic ideas in the toy setting led us to examine chaining theta lifts if we were to have the same tricks recur but work in a natively automorphic manner."

and the timeline items it gives:

> "8. 11/15/26: Iterated theta lifts U(X0) -> U(X1) -> ... -> U(Xm) between totally definite unitary groups, pi |-> pi ⊞ mu_j[t], wins multiplicity m."
> "12. 11/15/26: Seesaw: the period of the iterated lift is a Bessel period independent of the Hecke characters, Rallis."
> "13. 10/6/26: Bost slope inequality."

The remark does not contain the word "definition". No fetched public text does. The determination below is therefore made from the Lean source itself and is tagged `N1`.

## 1.4 The Definition: exact isolation

### 1.4.1 Evidence: import-closure intersection

Parsing every `import` line of the 2,515 Lean files of `lsernau/abc-lean @ 6b1a33c1a329` and taking the transitive closures of `Theorems.Riemann` and `Theorems.Abc`:

| Closure | Modules |
|---|---|
| `Theorems.Riemann` | 543 |
| `Theorems.Abc` | 598 |
| Intersection | 491 |

Intersection by top folder:

| Folder | Shared modules |
|---|---|
| `Lib` | 277 |
| `New.Model` | 59 |
| `New.ModP` | 47 |
| `New.Lift` | 33 |
| `New.Seed` | 33 (the whole step) |
| `New.Foundations` | 31 |
| `Definitions` | 10 |
| `New.Zeta` | **0** (RH-only branch, 38 modules in the RH closure) |
| `New.Vojta` | **0** (abc-only branch, 12 modules in the abc closure) |

Membership is exact, not approximate:

```
New.Seed.Main                    RH=True  abc=True
New.Model.Gaussian.Main          RH=True  abc=True
New.Model.Gaussian.Model.Basic   RH=True  abc=True
New.Model.Adelic.Defs            RH=True  abc=True
New.Model.Adelic.Main            RH=True  abc=True
New.Foundations.RankModule.Defs  RH=True  abc=True
New.Lift.FullNorm.Main           RH=True  abc=True
New.ModP.SpectralMeasure.Main    RH=True  abc=True
New.ModP.ParabolicBundle.HNFiltration.Basic  RH=True  abc=True
```

The source itself states the split. `src/New/Model/Adelic/Main.lean` ends its plan with:

> "`New.WittVanishing.DigitHeight.Scales` and `New.Zeta.CastelnuovoSeveri` use the theorem."

`New.Zeta.CastelnuovoSeveri` is on the RH branch and `New.WittVanishing.DigitHeight.Scales` is on the `abc` branch. That is the same theorem consumed on both sides.

### 1.4.2 The definition, layer 1: `RankModule`

`src/New/Foundations/RankModule/Defs.lean`, `abc-lean @ 6b1a33c1a329`:

```lean
-- docstring, verbatim excerpt:
-- As `N` doubles again
-- and again, the completed limit has subspaces of every dimension in `[0, 1]`, as in von Neumann's
-- continuous geometry: subspaces of `W` play events, and `dim` their probability.

structure _root_.RankModule (R : Type) [CommRing R] extends ValuedModule R where
  /-- Each power has a least and a greatest subspace. -/
  [boundedOrder : ∀ ι [Fintype ι], BoundedOrder (toValuedModule.Sub ι)]
  /-- Cauchy sequences of subspaces converge, for the distance `val (A + B) - val (A ∩ B)`. -/
  [completeSpace : ∀ ι [Fintype ι], CompleteSpace (toValuedModule.Sub ι)]
  /-- The least subspace has the value `val` zero (no valuation of a ring is meant). -/
  valuation_bot : ∀ ι [Fintype ι], MetricLattice.val (⊥ : toValuedModule.Sub ι) = 0
  /-- The power `W ^ ι` has the value `|ι|`. So `W` has the value one, like the total mass of a
  probability measure. -/
  val_top : ∀ ι [Fintype ι], MetricLattice.val (⊤ : toValuedModule.Sub ι) = Fintype.card ι
```

The exact conservation law, same file:

```lean
/-- **The modular law** for subspaces: `val (t A + B) + val (A ∩ t⁻¹ B) = val A + val B`. -/
theorem val_mapSup_add_val_infComap (A : M.Sub ι) (t : Matrix κ ι R) (B : M.Sub κ) :
    val (A.mapSup t B) + val (A.infComap t B) = val A + val B := M.modular A t B
```

Bare content: a complete modular lattice with a real valuation normalized to `val(W) = 1`, so the valuation is a finitely additive probability on the lattice of subobjects, and `A -> t A + B`, `A -> A ∩ t⁻¹ B` is a modular pair.

### 1.4.3 The definition, layer 2: `GaussianModel`

`src/New/Model/Gaussian/Model/Basic.lean`:

```lean
structure GaussianModel where
  /-- The underlying rank module. -/
  M : RankModule K
  /-- The action of the symmetries on the subspaces of all powers of `W`. -/
  action : Symmetry →* M.Hom M
  /-- The filtration `F(x)` of a profile `x`. -/
  filtration : PartitionProfile → M.Filtration
  /-- Equivariance: `F(g x) = g F(x)`. -/
  filtration_smul : ∀ (g : Symmetry) (x : PartitionProfile),
    filtration (g • x) = (filtration x).map (action g).subspaceHom
  /-- Homogeneity: `F(c x) = c F(x)` for `c ≥ 0`. -/
  filtration_nnreal_smul : ∀ (c : ℝ≥0) (x : PartitionProfile), filtration (c • x) = c • filtration x
  /-- Additivity in the vector of coefficients: `F(ξ + η) = F(ξ) ∔ F(η)`. -/
  filtration_ofCoeffs_add ξ η : filtration (ofCoeffs (ξ + η)) =
    filtration (ofCoeffs ξ) ∔ filtration (ofCoeffs η)
  /-- The model is not zero, and its scale is fixed ... -/
  norm_sq_eq : ‖filtration (block 1 {(2, 0)})‖ ^ 2 = Real.log 2
```

Its own docstring gives the bare reading:

> "It imitates an isonormal Gaussian process `x ↦ X`, with `F(x)_b` for the event `{X ≥ b}` and dimension for probability: `F` is positively homogeneous and additive in the coefficients, and equivariant for an action of the monoid `Symmetry`, generated by the local permutations and the rotations `X ↦ a X + b X'` (`X'` an independent copy, `a, b ≥ 0`, `a² + b² = 1`)"

And the honest limitation, verbatim:

> "The law of `F(x)` is never computed. No field says that `dim F(x)_b` equals `P (X ≥ b)`; only the model that `OfLogVolume` builds is shown to have thin tails. The rotations replace the Gaussian law"

### 1.4.4 The definition, layer 3: `AdelicModel`

`src/New/Model/Adelic/Defs.lean`:

```lean
structure AdelicModel extends GaussianModel K where
  dense ι [Fintype ι] : Dense {A : M.Sub ι | IsDefinableFrom toGaussianModel.steps A}
  dist_truncate_sq_le x (r : NNReal) : dist (filtration x) ((filtration x).truncate r) ^ 2 ≤
    Real.exp (2 ^ 17 * ‖filtration x‖ ^ 2 + 5 - r)
  /-- The lattices at the primes. -/
  lattices : GlobalLattices toGaussianModel
  lattice_step_mem_uIcc : ∀ 𝔭 ξ η a b, ...
  /-- The height of a definable subspace `A ⊆ W ^ ι`. -/
  η : toGaussianModel.Definable → ℝ
  /-- The height adds over direct sums. -/
  η_add : ∀ A B, η (A.directSum B) = η A + η B
  /-- The equations `p x = 0` raise the height by at most the size of `p` less its index. -/
  η_infKer_add_le : ∀ (A : toGaussianModel.Definable) {κ} [Fintype κ] (p : Matrix κ A.ι (𝓞 K)) s n,
    η (A.infKer p) + lattices.index s n p A.sub ≤ η A + p.hadamardSize
  /-- The height is invariant under local permutations. -/
  η_smul : ∀ (g : LocalPerm) A, η (g • A) = η A
```

The docstring's first sentence is the definition in words:

> "A Gaussian model over a number field, with thin tails, equivariant lattices at every prime and an invariant height on the definable subspaces. It imitates a Hermitian vector bundle over `𝓞 K` with its Arakelov degree, but no archimedean norm on `W` is part of the data; houses of matrix entries replace it (`boxDeg`)."

The existence theorem, `src/New/Model/Adelic/Main.lean`:

```lean
theorem AdelicModel.nonempty : Nonempty (AdelicModel K)
```

The slope inequality that both branches consume, `src/New/Model/Adelic/LocalPairing.lean:81`:

```lean
theorem slope_inequality_row {S : 𝒜.M.Sub ι} {U : 𝒜.M.Sub Unit}
    (hS : IsDefinableFrom 𝒜.steps S) (hU : IsDefinableFrom 𝒜.steps U)
    {l : ι → ℝ} {r : Matrix Unit ι (𝓞 K)} {b : ℝ}
    (norm_le : ∑ i, house (r () i : K) * (l i).exp ≤ b.exp) {x z : _ → _}
    (maps : ∀ 𝔭 ∈ s, r ∈ (𝒜.lattices 𝔭).reesHom S (x 𝔭) (z 𝔭)) :
    letI V := S.mapSup (r.mapAlgebraMap K) U
    letI Z := S.infComap (r.mapAlgebraMap K) U
    𝒜.adelicDeg s l x S + 𝒜.adelicDeg s 0 z U ≤
      𝒜.adelicDeg s l x Z + 𝒜.adelicDeg s 0 z V + b * (dim V - dim U) + 1 := by
```

Bare content: `deg` is submodular up to the additive slack `b * (dim V - dim U) + 1`.

### 1.4.5 What is rejected, and why

| Candidate | Why it is not "the definition" |
|---|---|
| `absLogHeight₁` | It is Mathlib's absolute logarithmic height, not a definition new to this tree. |
| `logRadical` (`src/Definitions/NumberField/Radical.lean`) | Used only by the `abc` branch. The RH branch never imports it. |
| The `Statements` definitions (`RiemannZetaZerosOnLine`, `AbcStatement.AbcInequality`, ...) | Each published statement file is standalone over Mathlib. `AbcInequalityRationals.lean` and `ExtendedRiemannHypothesis.lean` share no definition. |
| `Definitions.Size.*` | Shared, but it is an effectivity bookkeeping device (degree and coefficient sum of integer polynomials), not the proof engine. |
| `New.Seed.Main`, `New.Model.Gaussian.Main`, `New.Model.Adelic.Main` | These are theorems, not definitions. They are the spine built on the definition stack. |

### 1.4.6 Honest limit

No public text in any fetched source names a single definition as "The Definition". The Google AI Mode share link is unreadable without a browser paste. The determination above is `N1`: an exact, reproducible source-level identification of the root that both published proof branches share. It is not a claim about what a particular web page said.

---

# Track 2 | `dawncx0825/JSP-000546` and author graph

## 2.1 K-11 audit of `JSP-000546`

| Field | Value |
|---|---|
| URL | https://github.com/dawncx0825/JSP-000546 |
| Owner | `dawncx0825` (Xiru An) |
| Pinned SHA | `42df82f64f7d85cf791057d154f135521ba10885` (2026-12-17) |
| Commits | 4: `f099e49fcb2d` (paper), `dd98d13275dc` (Lean proof), `b58a28b7276e` (replay and finite-set answer), `42df82f64f7d` (supplement) |
| Branches / PRs / issues | 1 (`main`) / 0 / 0 |
| Stars / forks | 3 / 0 |
| License | **none at top level** (GitHub `license: null`). Embedded: OpenAI/math Apache-2.0 under `lean/vendor/OAI`, and Michael Piscitelli's license at `lean/Erdos672/LICENSE`. Reuse outside those parts is not licensed. |
| Lean | 4.34.1, Mathlib `d13f23b723b8a846827a245b89c10fc7d3f11612` |
| External proof dependency | `openai/math @ d8a83e95f2784780115951f4e26343f0de305676`, 810 modules locked by Git blob ID in `lean/oai-lock.json`, fetched by `lean/fetch_oai.py` |
| Lean files / lines | 232 / 19,123 |
| Axioms | `'JSP546.erdos_672' depends on axioms: [propext, Classical.choice, Quot.sound]` (`lean/axioms.txt`) |
| Paper | `paper/main.pdf`, 5 pages, "Perfect powers in products of consecutive terms of a primitive arithmetic progression", v1, 15 December 2026 |
| Supplement | `supplement/JSP546-supplement.pdf`, 29 pages, plus `SHA256SUMS` over 7 files and six Python checkers |
| Extra checks | `checks/{Answer.lean, Fresh.lean, ap.py, fresh.log, README.md}`: finite-set statement, upstream AP definition hash check, empty-environment kernel replay |

The main theorem, verbatim (`lean/JSP546/Erdos672.lean`):

```lean
theorem erdos_672 {a d k l : ℕ} (ha : 0 < a) (hd : 0 < d) (hc : Nat.gcd a d = 1)
    (hk : 4 ≤ k) (hl : 2 ≤ l) (y : ℕ) :
    ∏ i ∈ range k, (a + i*d) ≠ y^l := by
```

The exact deterministic operator in `lean/docs/Weighted.md`: the spectral input is `OAI.NumberTheory.Beal.Spectral.inequality` applied to the two rows `(a, d)` and `(-2a-5bd, a/b+2d)` with two zero dummy rows, whose unscaled Gram matrix is

```
E * [[5b, -2], [-2, 1/b]],  E = ((a + 2bd)^2 + (bd)^2) / b
```

and whose nonzero flags use the basis `(-i, 1), (-1, 0)` with limiting fee `σ_i = (1/2) log V_i`, `V_i = b + (i - 2b)^2 / b`. This is exactly a bordered Gram determinant with a 2 by 2 Schur complement, the same primitive class as `LPI-239`'s `FL/Schur` recurrence.

Honest limits recorded by the artifacts themselves: the paper says of its analytic input "We use that theorem as stated. Its proof is not independently verified here." The supplement says its scripts "cannot certify the analytic theorems, deductions from the tests or the entire descent." No `lake build` was run by us (K-06 and the task rule).

Other Erdos solves **inside this repository:** none. The repository is a single problem, Erdos 672. The author graph below holds the others.

## 2.2 `dawncx0825` author graph (SOP-10, 34 public repositories)

All 34 are public, none archived. Grouped by function:

**JSP / Erdos formal mathematics (24)**

| Repo | Content |
|---|---|
| `JSP-000546` | Erdos 672, perfect powers in primitive AP products |
| `jsp-000141-erdos-137` | Erdos 137, powerful products of consecutive integers, paper plus Lean companion |
| `jsp-000196-erdos-212-lean` | Erdos 212 negative, dense planar rational-distance set, from the strong Bombieri-Lang theorem |
| `jsp-000230-erdos-267` | Erdos 267, sparse reciprocal Fibonacci sums, paper plus Lean |
| `JSP-000300-Lean` | Erdos 364, Erdos-Mollin-Walsh |
| `JSP000302-Erdos366` | Erdos 366, weighted three-frequency bound |
| `JSP000396-sieved-gaps-palomar` | Erdos 489 for Palomar verification |
| `JSP000417-random-real-roots-palomar` | Erdos 521 for Palomar verification |
| `JSP000530-pinned-distances` | Erdos 654, parity construction plus pinned distances |
| `JSP000571-chvatal`, `JSP000571-chvatal-palomar` | Erdos 701 and Chvatal-related formalization |
| `jsp-000773-erdos-931-lean`, `jsp-000773-erdos-931-paper`, `erdos-931-palomar` | Erdos 931, finiteness of equal prime-divisor sets for two blocks |
| `jsp-000780-erdos-939-lean`, `jsp-000780-erdos-939-paper` | Erdos 939, powerful sums with height bound |
| `JSP000894-hypergraph-jump-palomar` | Erdos 1075 |
| `JSP000960-triangle-removal` | Erdos 1155, random triangle removal terminal graph |
| `JSP000084-erdos-66` | Erdos 66 |
| `JSP000036-modularity` | Rational elliptic curves and weight-2 eigenforms in Lean over `openai/math` `RankCircuits` |
| `JSP-000146-lean`, `JSP-000621-Lean` | Lean formalizations, no public description |
| `wowii-269`, `wowii-422c` | Counterexamples to Written on the Wall II conjectures 269 and 422c, from `formal-conjectures` |

**ML / systems (5):** `PTD-PO-repo` (Qwen3-VL RL), `agent_demo` (tiny TypeScript agent harness with deterministic replay and KV-cache-stable prompts), `dawnai` (desktop and chat client source), `DeepLearning-d2l` (d2l study code), `learn-code-by-recall` (recall-first learning notes).

**Other (5):** `awards` (fork of `TheJustinSunPrize/awards`, the canonical machine-checkable record of the Justin Sun Prize, which is the economic frame of the JSP numbering), `BuyAnElephant`, `daynightweigh`, `DoTheDeed`, `Paper-Reading`.

The graph crosses our own work in two concrete places: `JSP000396`, `JSP000417`, `JSP000571`, `JSP000894` and `erdos-931-palomar` are Palomar verification ports, the same submission channel as our Palomar work, and `JSP000036-modularity` consumes `openai/math` `RankCircuits`, the same upstream our LPI-88 portal excavated.

## 2.3 K-11 audit of `PTD-PO-repo` (new Portal 760)

| Field | Value |
|---|---|
| URL | https://github.com/dawncx0825/PTD-PO-repo |
| Pinned SHA | `dff28d2bd59166d3262e0f73cec51820fb8114be` |
| License | Apache-2.0 |
| Branches / PRs | 1 (`main`) / 0 |
| Content | Reproduction of PTD-PO on Qwen3-VL-4B-Thinking, with a repaired JSD student gradient and a six-arm KL ablation |

Measured results from `ablation/REPORT.md` (9-task PAPO average over 11,206 questions, avg@8): original model 41.57, repaired PTD-PO 55.00 to 56.50, pure GRPO 68.25 to 69.37, paper GRPO 68.06, paper PTD-PO 71.23. The report attributes the gap to response truncation at 4,096 tokens (PTD arms 41 to 44 percent, GRPO arms 0.2 to 2.2 percent) and not to hint content (teacher-without-hint arm 56.50 versus 55.24 with hint). This is a direct, measured convergence with `LPI-239`'s Value-Brake and DSSC hysteresis subsystem: pulling failed trajectories back to a frozen reference is a brake that prevents the policy from learning to terminate inside the budget.

## 2.4 SOP-19 Turn-0 interposition receipts

Both ran with `PYTHONDONTWRITEBYTECODE=1 python3 -I -B tools/portal_ingest_interpose.py ... --json`. Both emitted `"law5_guard": "TURN0_CANDIDATES_ONLY_REQUIRE_EXACT_OPERATOR_OR_OBSTRUCTION"`.

Receipts kept beside this report: `interpose_LPI241_track1_lsernau.json` (`sha256:340750c30d6cb502`) and `interpose_LPI241_track2_JSP000546.json` (`sha256:74012efb7223f6cd`).

**Track 1 (`interpose_LPI241_track1_lsernau.json`):** 2 of 7 pillars hit.

| Pillar | Score | Matched primitives |
|---|---|---|
| `pure_math_formal` | 3 | `spectral_inertia_duality` (1, "zeta"), `formal_lean_certificate` (2, "formalization", "lean 4") |
| `architecture_silicon` | 1 | `fast_transform_fourier_hadamard` (1, "spectral") |
| `optimization_quantization`, `verification_swarm`, `bio_connectome`, `historical_heritage`, `physical_engineering` | 0 | no primitive |

Top RAG hits: `track-s62b-aletheia-ceer-engine`, `repo:Foundation-0/ramanujan`, plus other tracks. All are Turn-0 candidates requiring an exact operator.

**Track 2 (`interpose_LPI241_track2_JSP000546.json`):** 3 of 7 pillars hit.

| Pillar | Score | Matched primitives |
|---|---|---|
| `pure_math_formal` | 2 | `spectral_inertia_duality` (1, "sieve"), `formal_lean_certificate` (1, "lean 4") |
| `architecture_silicon` | 1 | `fast_transform_fourier_hadamard` (1, "spectral") |
| `historical_heritage` | 1 | `classical_exact_operators` (1, "sieve") |
| `optimization_quantization`, `verification_swarm`, `bio_connectome`, `physical_engineering` | 0 | no primitive |

Top RAG hits: `track-s85-mesh-transformations-unlock`, `track-s89-islamic-heritage-corpus-atlas`, and others.

The lexical hits ("spectral", "sieve", "zeta") are **not** accepted as transfers. The exact-operator transfer audit is in section 3.

## 2.5 Portal registration

Appended to `cartography/frontier_portals.md` as **Portal 758** (`lsernau/abc-lean`), **Portal 759** (`dawncx0825/JSP-000546`) and **Portal 760** (`dawncx0825/PTD-PO-repo`). Portal 134 (`grh-lean`) and Portal 547 (the Alpoge statement release) are updated in place. The highest ID before this session was 757.

---

# 3. Law 5 (Stage A to Stage B) and SOP-27 (T1 to T4) with ML / `LPI-239` transfer

## 3.1 Stage A: strip all number-theoretic vocabulary

The bare object is a tuple `(W, Sub, dim, F, L, η)`:

1. `W` is a module over an abstract valued commutative ring `R`. `Sub_ι` is a complete modular lattice of subobjects of `W^ι`.
2. `dim : Sub_ι -> ℝ` is a valuation: `dim 0 = 0`, `dim (W^ι) = |ι|`, and the modular law holds exactly:
   `dim (t A + B) + dim (A ∩ t⁻¹ B) = dim A + dim B` for every matrix `t`.
3. `F` maps a Gaussian coefficient profile `x` to a monotone filtration `F(x)` of `Sub_1`, is additive in `x` under an operation `∔`, homogeneous for nonnegative scalars, equivariant under a monoid generated by finite-site permutations and variance-preserving rotations `(a, b)` with `a² + b² = 1`, and normalized by `‖F(e)‖² = log 2` for a two-symbol site.
4. `L_𝔭` is a family of lattices with an index function, and `η` is a real height on definable subspaces, additive under direct sum, invariant under local permutations, and 1-Lipschitz for kernels in the exact sense `η(A ∩ ker p) + index ≤ η(A) + hadamardSize(p)`.
5. `deg` is the associated degree, and `deg U + deg V ≤ deg(U+V) + deg(U∩V) + b(dim V - dim U) + 1`.

Nothing in items 1 to 5 mentions primes, zeros, discriminants, heights of points, conductors or L-functions. It is an abstract probability-like valuation on a modular lattice, a Gaussian filtration representation, and a submodular height.

The number-theoretic vocabulary enters only at the two branches:

| Branch | Instantiation | Final theorem |
|---|---|---|
| abc | `K = ℚ`, `W = ℚ^N`, point `(a, b)`, `logRadical`, auxiliary polynomial imitating `dx^D x^j`, Witt vanishing | `Theorems.abc` via `Abc.le_exp_mul_radical_rpow` |
| RH | `K` a number field, theta kernels on definite unitary groups, target forms, second moment, determinant, Selmer, Bessel periods | `Theorems.riemannHypothesis` via `Bridge.re_eq_half_of_LFunction_eq_zero`, ending at `New.Zeta.RiemannHypothesis.Main : NumberField.riemannHypothesis` |

## 3.2 Stage B: SOP-27 four-test sieve

**T1 prototype / artifact split.** Prototype: the axioms in 3.1. Artifact: `(K, 𝓞 K, specific matrices, specific theta data)`. The prototype is satisfiable: `AdelicModel.nonempty`. The artifact is an instance: `RankModule` with `W = K^N` and all subspaces, `ValuedModule` with lattices. The split is honest because the existence theorem does not construct a form over `𝓞 K` (the source says "`W` comes with no form over `𝓞 K` to localise"), and the proof of `AdelicModel.nonempty` builds `η` by Hahn-Banach and averaging rather than by exhibiting a global metric. **Verdict: `TRUE BEDROCK` for the lattice-probability core. `OPEN BOUNDARY` for the semantic fidelity of the hand-defined Shimura and Faltings objects, which the README itself does not claim equal textbook definitions.**

**T2 basis / representation swap.** Replace primes by sites, `p`-adic absolute values by valuations on a valued field, zeta zeros by steps of a filtration, L-functions by labelled matrices `(x_i, β_i)`. The laws that survive the swap are exactly the modular law, the direct-sum additivity of `η`, and the permutation invariance. The laws that do **not** survive arbitrary basis change are the Gaussian filtration equivariance, which holds only for the symmetry monoid (local permutations and rotations), not all of `GL`. **Verdict: `TRUE BEDROCK` for the modular law and the slope inequality. `OBSTRUCTION` for any claim of full `GL`-invariance.**

**T3 dual / quotient / inversion flip.** For `abc`, inversion `x -> 1/x` swaps `0`, `1`, `∞`, so `logRadical` is invariant and the height is invariant. For RH, `s -> 1 - s` is the functional equation of the completed zeta function. The dual object is the same inequality read in the complementary half-plane. The quotient operation is `A ∩ t⁻¹ B`, the kernel side of the modular law, which is exactly the "pressure projection" side of the FL/Schur resolvent. **Verdict: `TRUE BEDROCK` (the modular law is an identity in the source, `val_mapSup_add_val_infComap`).**

**T4 true-bedrock certificate or explicit `OPEN_BOUNDARY`.** Certified: `val_mapSup_add_val_infComap` (exact identity), `slope_inequality_row` (exact inequality with explicit slack), `AdelicModel.nonempty` (theorem). Open boundaries: (a) the Gaussian law is never computed, so `dim F(x)_b` is not a probability; (b) `∔` is non-associative and has no cancellation for negative coefficients, proved by the source's own three-lines example; (c) the explicit constants are towers and are computationally inert; (d) no human has read the proof through.

## 3.3 Transfer proposals for `LPI-239`, `interp` and diffusion

Each row states the exact bare operator, the exact `LPI-239` operator, the proposed transfer, a falsifiable Stage-1 kill gate, and the obstruction. `LPI-239` operators are those of `REPORT_W21_LPI239_PRIMITIVES_DOSSIER.md`: `S^{d-1}` spherical latent with RMSNorm gauge, `FL/Schur` `(I + λS)^{-1}` resolvent, `MACRO` / `eigen-swa` tangent and row-shell transport, `Suffix-KKT` allocation, `DSSC` relaminarization scan, external codec.

**P1. Modular subspace probability as an exact interpretability statistic (`interp`).**

- Bare operator: `dim (A + B) + dim (A ∩ B) = dim A + dim B`, with `dim W = 1`.
- `LPI-239` operator: the spherical latent `S^{d-1}` with gauge quotient and the RMSNorm tangent projector `P_x = I - xx^T/‖x‖²`.
- Transfer: for a family of residual-stream or head-output subspaces, compute the exact rational rank fraction `dim A = rank(A)/d`. The modular law then gives an exact decomposition of a feature space into a direct part and an interference part, `dim(A ∩ B) = dim A + dim B - dim(A+B)`. Define the interference defect `I(A,B) = dim(A ∩ B) - dim A · dim B`. This is a parameter-free, exactly computable number. Train a linear probe for a concept on `A`, another on `B`, and test whether the concept's joint activation is predicted by `I(A,B)` better than by the product baseline.
- Kill gate: on 3 seeds and 3 open models, if `I(A,B)` has Spearman correlation below 0.5 with the measured cross-feature interference (defined as the drop in probe accuracy when both features are ablated together minus the sum of single ablations), kill.
- Obstruction: the source explicitly says "No field says that `dim F(x)_b` equals `P (X ≥ b)`". `dim` is not a measure, so there is no Bayes rule and no density. The transfer is only a rank-based interference index, not a probability.

**P2. Submodular height certificate for `Suffix-KKT` allocation.**

- Bare operator: `deg U + deg V ≤ deg(U+V) + deg(U∩V) + b(dim V - dim U) + 1`.
- `LPI-239` operator: `Suffix-KKT` allocation over a laminar family of suffix experts, with the `FL/Schur` quadratic form as the value function.
- Transfer: define an empirical degree on token subsets `U` as `deg U = -log p_θ(y_U | prefix)` (or the KV reconstruction error of the suffix expert on `U`). If `deg` is submodular up to a computable slack, greedy allocation over the laminar family is certified within `1/2` of the optimum. Use the exact modular inequality as a runtime guard: compute `gap(U,V) = deg U + deg V - deg(U+V) - deg(U∩V)` and reject an allocation when `gap > slack`.
- Kill gate: on 128 preregistered sequences, if any pair violates `gap ≤ b(dim V - dim U) + 1` beyond the interval-arithmetic error, kill the submodular claim. If it holds, if greedy allocation does not beat uniform allocation by at least 5 percent on a held-out loss at matched compute, kill.
- Obstruction: the "+1" is exactly the failure of modularity. A matroid needs exact submodularity; here the slack is real, so the greedy guarantee is only approximate.

**P3. Variance-additive merge for diffusion latents (`diffusion`).**

- Bare operator: `F(a x ⊕ b x') = a F(x) ∔ b F(x')` for `a, b ≥ 0`, `a² + b² = 1`, with `‖F(e)‖² = log 2` and `∔` the root-mean-square of jumps.
- `LPI-239` operator: spherical interpolation on `S^{d-1}` and the `FL/Schur` resolvent `(I + λS)^{-1}` with the Tweedie ridge shift `(H + aI)^{-1} = λ(I + λS)^{-1}`.
- Transfer: the pair `(‖·‖, ∔)` is exactly the SNR algebra of the forward diffusion. Use `‖F(x)‖²` as a scale-free SNR coordinate in the `DSSC` scan: the scan state is a filtration, the merge of two independent noise sources is `∔`, and the rotation parameter is the cosine schedule. Because `‖F(x)‖²` is log-variance, the cosine schedule is exactly `a² + b² = 1`.
- Kill gate: matched-null experiment. For a trained diffusion model, if `‖F(x)‖²` does not explain at least 90 percent of the variance of the measured denoising residual norm across 16 SNR levels on held-out data, kill. A secondary gate: if `∔` merge order changes the predicted residual by more than 1 percent where the true posterior is path-independent, kill.
- Obstruction: the source proves `∔` is non-associative and non-cancellative when negative coefficients occur, with a three-lines example `1_A ∔ 1_B = 1_P = 1_A ∔ 1_C` but `B ≠ C`. DDIM inversion and any `x0 = x_t - σ_t ε` update uses negative coefficients. Therefore `∔` cannot be the merge operator for reversible diffusion; it is only valid for the forward noising direction, where all coefficients are nonnegative. This is a hard, exact obstruction.

**P4. Harder-Narasimhan slope filtration as a quantization/bit-allocation signal (`LPI-239` / `siliquant`).**

- Bare operator: a parabolic bundle over `Spec 𝓞 K` with a Harder-Narasimhan filtration, local parabolic degrees, and the associated spectral measure (`New.ModP.ParabolicBundle.HNFiltration.Basic`, `New.ModP.SpectralMeasure.Main`).
- `LPI-239` operator: `had16` / RHT quantization, KV cache, per-row/per-channel bit allocation, `eigen-swa` row-shell normalization.
- Transfer: HN slopes are a canonical, basis-independent multiscale decomposition of a matrix under a `p`-adic norm. Compute the HN slope profile of each weight matrix at a small prime, use the profile as the bit-allocation prior (`slope_i` to bits), analogous to `Suffix-KKT`. The exact check is that HN slopes are additive under direct sums and stable under the local permutations, which is exactly the gauge invariance required of a quantizer.
- Kill gate: on 3 models, if the HN slope profile does not beat weight-norm and Hessian-trace baselines on measured post-quantization perplexity at matched bits, kill.
- Obstruction: HN slopes depend on the choice of prime and of the lattice; the source's `η` is built by averaging over permutations precisely because a canonical choice is not available. A quantizer that depends on a non-canonical choice inherits that instability.

**P5. The `FL/Schur` Schur-complement primitive is literally the spectral inequality used by `JSP-000546` (`math0` / `LPI-239`).**

- Bare operator (from `JSP-000546`'s `docs/Weighted.md`): the bordered Gram matrix `E [[5b, -2], [-2, 1/b]]` with `E = ((a+2bd)^2 + (bd)^2)/b`, whose determinant is `E^2 (5b · 1/b - 4) = E^2`, and whose 2 by 2 Schur complement drives the limiting fee `σ_i = (1/2) log V_i`.
- `LPI-239` operator: `FL/Schur` `det(I + λS) u^T (I + λS)^{-1} u = Σ_m λ^m u^T B_m(S) u`, bordered Gram companion `det G(u_1,...,u_k,w) = det G_k (w^T w - b^T G_k^{-1} b)`.
- Transfer: the OAI spectral inequality and our FL/Schur recurrence are the same determinant identity at rank 2. This is `N0` mathematics, but it is a genuine cross-portal convergence: our `LPI-239` pressure projection primitive is the same algebraic object as the analytic input of a verified Erdos 672 proof. The concrete reusable artifact is a shared exact-rational test: for random rational `S` of rank ≤ 8, compare the `d`-term `B_m` recurrence to a dense inverse and to the bordered Gram Schur complement. Our `LPI-239` gate B11 already asks for this; `JSP-000546` supplies an independent consumer.
- Kill gate: any mismatch between the three computations at `d = 1..8` with exact rationals kills the claim that they are the same operator.
- Obstruction: the OAI inequality is analytic (it needs positivity and limits), while FL/Schur is purely algebraic. The algebraic core transfers, the analytic inequality does not.

## 3.4 Explicit obstructions

| ID | Obstruction | Exact source |
|---|---|---|
| O1 | `∔` has no cancellation and is not associative for negative coefficients, so no group action and no reversible path-independent merge | `GaussianModel` docstring, three-lines example |
| O2 | `dim` is a valuation on a modular lattice, not a countably additive measure, so no densities, no Bayes rule, no score function | `RankModule` docstring: subspaces play events, `dim` their probability; `GaussianModel`: the law is never computed |
| O3 | The Gaussian law is replaced by rotation equivariance, so `F(x)` is a qualitative Gaussian analogue | `GaussianModel` docstring |
| O4 | Explicit constants are towers (`tower 3 (12n+90)`, `2 ^ 2 ^ (12n+89)`) and are computationally inert | `Theorems.Abc` statements, prior `REMARK_FINDINGS.md` risk R5 |
| O5 | The arithmetic content is in the local terms of the degree; stripped of them the axioms are satisfied by any continuous geometry, so a transfer that uses only the axioms is `N0` unless a new inequality is used | `AdelicModel` fields |
| O6 | Semantic fidelity of hand-defined Shimura and Faltings objects to textbook definitions is not claimed | `abc-lean` README |
| O7 | `JSP-000546` has no top-level license, and its Lean depends on a pinned OpenAI revision and a preprint whose proof is not independently verified | `JSP-000546` metadata, `paper/main.tex` |
| O8 | The `JSP-000546` supplement's Python checks certify selected computations only, not the analytic theorems or the descent | `supplement/README.md` |

## 3.5 Law-5 honesty verdict

- **Exact transfer (`N2` or exact `N0` identity):** P5's determinant identity is exactly our `FL/Schur` recurrence at rank 2. P1's modular identity is exactly the lattice identity. These are exact, but both are already known mathematics; the new part is the specific consumer.
- **Falsifiable candidate (`N1` at best):** P2 (submodular `Suffix-KKT` guard) and P4 (HN slope bit allocation) are concrete and have kill gates.
- **Obstructed:** P3 for reversible diffusion (O1), any probabilistic reading of `F(x)` (O2, O3), any practical constant from the explicit towers (O4).

Zero vocabulary smuggling is claimed only for the rows where the operator is written as a formula, not for the words "spectral", "sieve" or "zeta" that SOP-19 matched lexically.

---

# 4. Convergence map

| Domain | Convergence | Evidence |
|---|---|---|
| `math0` | `Foundation-0/math0#224` (OPEN) is titled "Lean formalisation over abc-lean: uniform superelliptic finiteness and Erdos Problems #782, #373, #939, #52", with vendored `generic-many-term-abc-and-expansion` | `gh pr view 224`, this session |
| `math0` | Witt and `p`-adic machinery shared with `abc-lean` `New.WittVanishing` and `JSP-000546`'s locked `OAI.NumberTheory.ABC.Witt.*` modules | `oai-lock.json`, `abc-lean` source |
| `math0` | Erdos frontier: the author graph solves or formalizes Erdos 672, 137, 212, 267, 364, 366, 489, 521, 654, 701, 931, 939, 1075, 1155 | `dawncx0825` repo table |
| `LPI-239` | `RankModule` dimension/probability is a scale-free rank statistic for the spherical latent; the modular law is an exact conservation check | section 3.3 P1 |
| `LPI-239` | The Adelic slope inequality is submodularity with explicit slack, the same shape as the `Suffix-KKT` allocation constraint | P2 |
| `LPI-239` | The rotation law `a² + b² = 1` is the SNR algebra of the forward diffusion and of spherical interpolation | P3 |
| `LPI-239` | `FL/Schur` `(I + λS)^{-1}` and the bordered Gram Schur complement are the same determinant identity as the OAI spectral input of `JSP-000546` | P5 |
| `interp` | The modular interference defect `I(A,B) = dim(A∩B) - dim A dim B` is an exactly computable feature-interference index | P1 |
| `diffusion` | PTD-PO's measured result (KL-to-reference on failed trajectories correlates with 41 to 44 percent truncation versus 0.2 to 2.2 percent for GRPO) is a direct warning against an over-strong Value-Brake | `PTD-PO-repo/ablation/REPORT.md` |
| `verification` | `JSP-000546` ships a kernel replay from an empty environment (`checks/Fresh.lean`) plus a hash-pinned upstream AP definition check (`checks/ap.py`), the same trust pattern as `Aletheia` | `JSP-000546/checks/README.md` |
| Palomar | Five `dawncx0825` repos are Palomar verification ports | repo table |

---

# 5. Honest audit limits

1. The share link is unread, by rule. No claim in this report depends on it.
2. "The Definition" is an `N1` source-level determination, not an upstream naming. The exact import-closure facts are reproducible; the interpretation as the intended unifying root is ours.
3. No `lake build` was run for either repository. All proof claims are upstream (`N0`) or read-only text inspection. `abc-lean`'s README itself says no human has read the proof through.
4. `JSP-000546`'s axioms are an upstream report (`lean/axioms.txt`), not our replay.
5. The ML transfer proposals P1 to P4 are unexecuted candidates with kill gates, not measured gains. Only P5's algebraic identity is exact, and it is `N0` mathematics.
6. The SOP-19 lexical hits ("spectral", "sieve", "zeta") are explicitly not accepted as operator transfers.

---

# 6. Reproducibility

```sh
git clone --depth 1 https://github.com/lsernau/abc-lean
git clone --depth 1 https://github.com/lsernau/grh-lean
git clone --depth 1 https://github.com/dawncx0825/JSP-000546
git clone --depth 1 https://github.com/dawncx0825/PTD-PO-repo
gh api users/lsernau/repos --paginate
gh api users/dawncx0825/repos --paginate
gh pr view 224 --repo Foundation-0/math0
PYTHONDONTWRITEBYTECODE=1 python3 -I -B tools/portal_ingest_interpose.py --title "..." --text "..." --json
```

Import-closure check: parse every `import` line before the first non-import command in each `.lean` file, take transitive closures of `Theorems.Riemann` and `Theorems.Abc`, and intersect.

## Cleanup

`/tmp/lpi241_savant` was removed after the report and the portal entries were written.
