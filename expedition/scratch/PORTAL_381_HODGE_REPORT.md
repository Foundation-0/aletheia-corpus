# Portal 381 Excavation & Adversarial Lean Statement Audit: `hodge-computer/statement`

- **Worker:** `@scout-p381-hodge` | **Date (UTC):** `2026-12-03` | **Execution Regime:** `CPU_ONLY` (`CUDA_VISIBLE_DEVICES=""`, `PYTHONDONTWRITEBYTECODE=1`, strictly READ-ONLY on upstream `hodge-computer/*`)
- **Methodology:** Aletheia Laws 1–5; `SOP-7` (ledger persistence), `SOP-9` (full branch/PR scan), `SOP-10` (symmetric GitHub + Hugging Face author-graph portfolios), `SOP-16` (historical corpus interposition), `SOP-17` (bounded cache cleanup), `SOP-18` (acyclic nested-link DAG), `SOP-19` (Turn-0 domain-stripped 7-pillar interposition), `SOP-22` (`U-1..U-5` forward-unlock horizon), `SOP-23` (upstream catches reported to `@coordinator` first)
- **Nested-Link DAG:** `$HOME/Projects/expedition/scratch/PORTAL_381_HODGE_DAG.json` (`39` nodes: `1` depth-0, `15` depth-1, `23` depth-2; `41` edges; `acyclic: true`; `13` GitHub repos & `6` HF org/author checks)

---

## 1. Executive Summary & `Law 4` Verdict

| Item | Primary Artifact / Scope | Public & License Status | Novelty (`Law 4`) | Verdict |
|---|---|---|---|---|
| **Portal 381** | [`hodge-computer/statement`](https://github.com/hodge-computer/statement) (`main @ f65f5af0876447afc7007b0bb75a8d4bc52c262d`) | `isPrivate: false`, **`Apache-2.0`**, `1` branch (`main`), `1` open PR (`#1`), `6★`, `2` forks | **`N0`** (upstream formalization) + **`N1`** (live kernel/non-vacuity audit & `SOP-23` catches) | **MATHEMATICALLY FAITHFUL & SOUND (Lean `4.36.0` PASS, `[propext, Classical.choice, Quot.sound]`, `0` sorry/custom axioms).** Formalizes Grothendieck's amended Generalized Hodge Conjecture (`GeneralizedHodgeConjecture`) and derives `OrdinaryHodgeConjecture` in `3,352` Lean LOC (`~18.7×` smaller than `Paul-Lez/HodgeConjecture`'s `65,991`-LOC PR `#5538`). Passes `lake build` (`6908/6908` jobs), `leanchecker`, and empty-extension kernel expression replay. |
| **Open PR `#1`** | [`hodge-computer/statement#1`](https://github.com/hodge-computer/statement/pull/1) (`Robby955/statement:prove-betti-injectivity @ 4613b9c`) | `isPrivate: false`, `Apache-2.0` | `N0` (peer PR) | **VERIFIED SOUND:** Builds (`6908/6908` jobs), passes `check-lean-style.py`, proves `bettiToComplex_injective`, `complexify_eq_bot_iff`, and `hasHodgeConiveau_iff_eq_bot_of_lt_two_mul` (`2c > k` case of Claim 6.1) with strictly `[propext, Classical.choice, Quot.sound]`. |
| **Sibling Org Repo** | [`hodge-computer/sextics`](https://github.com/hodge-computer/sextics) (`main @ 28ac591`) | `isPrivate: false`, **`Apache-2.0`**, `4★`, `8` branches, `1` draft PR (`#245`) | Prior Portal `49` (`S44`/`S55`) + `N1` tooling harvest | **`68/82` solved** (`14` open targets); ships battle-tested `Audit.lean`, `sandbox.py`, and `check-lean-style.py` directly transferable to `wc-spec` & `wc-opti`. |

---

## 2. Full Repo, Branch, PR & Symmetric Org-Graph Excavation (`SOP-9`, `SOP-10`, `SOP-18`)

### 2.1 `hodge-computer/statement` Inventory
- **Repo Metadata:** Created `2026-12-02T21:42:37Z` by `benediamond` (Benjamin E. Diamond), `isPrivate: false`, `Apache-2.0`, homepage `https://hodge.computer`, `0` open issues, `1` open PR (`#1`), `1` branch (`main @ f65f5af`), `0` `.github/workflows/` CI files.
- **Exact File Inventory (`main`, `3,352` Lean LOC total):**
  - `lean-toolchain`: `leanprover/lean4:v4.36.0`
  - `lakefile.toml` / `lake-manifest.json`: `allowNonModules = true`, pinned `mathlib4 @ fc4f59e577feb1a4956671bc04ac18aaaf8cd842` (plus inherited `plausible`, `LeanSearchClient`, `importGraph`, `proofwidgets`, `aesop`, `Qq`, `batteries`, `Cli`)
  - `HodgeStatement.lean` (`5L`), `HodgeStatement/ProjectiveVariety.lean` (`393L`), `HodgeStatement/HolomorphicDeRham.lean` (`1,633L`), `HodgeStatement/BettiCohomology.lean` (`955L`), `HodgeStatement/Statement.lean` (`137L`), `HodgeStatement/SanityChecks.lean` (`229L`)
  - Prose/proof docs: `README.md` (`159L`), `EQUIVALENCE.md` (`174L`), `LICENSE` (`Apache-2.0`).
- **Forks & Downstream Port (`Depth 1`):**
  - `Robby955/statement` (`isPrivate: false`, source of PR `#1`)
  - `meta-introspector/hodge-computer-statement` (`isPrivate: false`, mirror of `main @ f65f5af`)
  - [`google-deepmind/formal-conjectures#9162`](https://github.com/google-deepmind/formal-conjectures/pull/9162) (`benediamond/formal-conjectures:feat/hodge-conjecture @ 64fca1b7`): adapts `hodge-computer/statement` into `formal-conjectures` (`v4.33.1` `module`/`public import` syntax, splitting `Statement.lean` + `SanityChecks.lean` into `Filtration.lean` `180L` + `Hodge.lean` `139L`, `3,640` LOC across `5` new files + `FormalConjecturesForMathlib.lean`; `check-changes` & `cla/google` passed, referencing `#4685` and `#5538`).

### 2.2 Symmetric `hodge-computer` Org, Contributor & HF Portfolios
- **`hodge-computer` GitHub Org (`2/2` public repos `isPrivate == false`):**
  1. `hodge-computer/statement` (`6★`, `Apache-2.0`)
  2. `hodge-computer/sextics` (`4★`, `Apache-2.0`, `8` branches including `research/current-and-residue-machinery`, `stack/pr221-cycle-q2`, `stack/pr222-cycle-and-symmetric`, `claude/remove-pr-links`, `codex/restore-original-contract`, `fix/divisor-shader-budget`, `maintenance/verification-budget`; `1` open draft PR `#245` by `fqlx` for `cycle-q2`; `82` instances in `data/catalogue.json`, `68` with `acceptance.json`, `14` still open; `176` Lean files in `formal/lean/` + `569` in `data/`; grounded in Diamond `arXiv:2603.29157` and Voisin 2015). Note continuity with prior expedition `Portal 49` (`2026-11-23`) and `Portal 57` (`Track S44`/`S55`), when `sextics` was first indexed.
- **Contributor Portfolios (`isPrivate: false` verified):**
  - `benediamond` (`9` public GH repos): `formal-conjectures` (branches `feat/hodge-conjecture`, `hodge`, `claude/hodge-mathlib-port`), `yamada-kinoshita` (`4★`), `galbraith-petit-silva` (`3★`), `LiDIA`, `chess-alpha-zero` (`17★`), `anonymous-zether` (`16★`), `benediamond.github.io`.
  - `Robby955` (`55` public GH repos, `robbysneiderman.com`): `discocat-lean-certificates` (`empty axiom sets`), `ac-square-divisibility`, `anytime-valid-mixture-cs` (axiom audit), `verified-reserving` (Lean 4).
  - `Paul-Lez/HodgeConjecture` (`Apache-2.0`, `17★`, linked in PR `#1`, upstreamed as `formal-conjectures#5538` / `#5585` with `65,991` LOC across `303` files; docs at `paul-lez.github.io/HodgeConjecture/`; sibling `Paul-Lez/oleanLoader`, `Paul-Lez/Lintro`).
  - `fqlx` (top external `sextics` solver: `16` accepted solves + PR `#245`; `open-math-agents`, `CollatzPrimeSupport`).
  - `meta-introspector` (`hodge-computer-statement`, `matter-at-a-scale-lean`, `barnes-wall-anomaly`).
- **Symmetric Hugging Face Verification (`6` checks, `0` artifacts):** `huggingface.co/api/{models,datasets,spaces}` returned `[]` across `hodge-computer`, `benediamond`, `Robby955`, `Paul-Lez`, `fqlx`, and `meta-introspector`.

---

## 3. Adversarial Formal-Statement Tomography (`Laws 2 & 3`)

### 3.1 Steelman Architecture (`Law 2`)
Rather than porting `C^∞` manifolds, Kähler metrics, harmonic Hodge theory, Borel–Moore homology, and cycle-class maps (`~66k` LOC in `Paul-Lez/HodgeConjecture`), `hodge-computer/statement` makes four equivalence-preserving pivots modulo `mathlib4 v4.36.0`:
1. **Concrete Projective Embedding & Jacobian Smoothness (`ProjectiveVariety.lean`):** Uses `CP N := Projectivization ℂ (Fin (N + 1) → ℂ)` with its ambient quotient topology (`X^an`), a custom `zariskiTopology N` via `TopologicalSpace.ofClosed`, and `SmoothProjectiveVariety N d` requiring `d ≤ N`, `IsClosed[zariskiTopology N] carrier`, and at every `z ∈ cone`, `N - d` homogeneous polynomials `F j` globally vanishing on `carrier` that locally cut out `carrier` on `W` with linearly independent `fderiv`s at `z`.
2. **Krull Codimension (`ProjectiveVariety.lean` / `Statement.lean`):** Defines `zariskiDim Z` via `topologicalKrullDim` on the induced `zariskiTopology N`, encoding `codim_X(Z) ≥ c` as `zariskiDim Z + (c : WithBot ℕ∞) ≤ (d : WithBot ℕ∞)` (automatically handling `Z = ∅` since `zariskiDim ∅ = ⊥`, and forcing `Z = ∅` when `c > d`).
3. **Derived Sheaf Cohomology & Excision (`BettiCohomology.lean` / `Statement.lean`):** Defines `HypercohomologyOn X U K k` as `Hom_{D(AbSheaf X)}(ℤ_U[0], Q(K)[k])` (`freeZ X U = j_! ℤ_U`), `bettiQRestrict` by precomposition with `freeZMap`, `complexify H := Submodule.span ℂ (bettiToComplex '' H)`, and `bettiConj` from `starRingEnd ℂ` on `constSheaf X ℂ`, phrasing geometric coniveau via Grothendieck's excision condition `H ≤ LinearMap.ker (bettiQRestrict X.topCat (X.complOpen Z hZ) k)`.
4. **Affine-Cone Holomorphic Forms & Preimage Filtration (`HolomorphicDeRham.lean` / `Statement.lean`):** Represents `Ω^{p,hol}_{X^an}(U)` without manifold atlases or sheafification as alternating `p`-forms on `X.coneTangentSpace z` (`finrank = d + 1` proved via Mathlib's `ImplicitContDiff`) that are horizontal (`ω(z, ...) = 0`), `ℂˣ`-invariant, and locally extendable to `DifferentiableOn ℂ` ambient forms (`holExtDeriv` verified well-defined, `ℂ`-linear, `d ∘ d = 0`, and vanishing for `p > d`). Defines `hodgeFiltration X k p := ι_*⁻¹(range(j_p))` (`ι : ℂ_X[0] → Ω^{•,hol}_{X^an}`, `j_p : σ_{≥ p} Ω^{•,hol} ↪ Ω^{•,hol}`), avoiding formalizing the holomorphic Poincaré lemma or inverting `ι_*` in Lean while preserving `F^p H^k(X^an, ℂ)` identically on paper (`EQUIVALENCE.md`).

### 3.2 Mathematical Faithfulness Audit
- **Missing-Hypothesis / Counterexample Traps Check (`0` critical soundness gaps):**
  - *Non-projective Kähler counterexamples (Voisin):* Excluded by requiring `carrier ⊆ CP N` Zariski-closed.
  - *Integral torsion counterexamples (Atiyah–Hirzebruch):* Excluded by using rational coefficients `BettiQ` (`ℚ`) and `ℚ`-subspaces `H`.
  - *Singular / non-equidimensional varieties:* Excluded by `SmoothProjectiveVariety.isSmooth` requiring `N - d` independent differentials at every `z ∈ cone` (pure dimension `d`). Note `d = N` forces `Fin 0` equations so `carrier` is clopen in connected `ℂℙ^N` (`Set.univ` or `∅`).
  - *Positive cohomological shift sign:* Checked directly against Mathlib's `Mathlib/Algebra/Homology/DerivedCategory/Ext/Basic.lean` (`Ext X Y n` uses `((singleFunctor C 0).obj Y)⟦(n : ℤ)⟧`), confirming `HypercohomologyOn X U K k` computes $H^{+k}$ and not $H^{-k}$.
  - *Abelian-sheaf vs `ℂ`-sheaf hypercohomology:* Because smooth projective $X^{\mathrm{an}}$ admits fine Dolbeault resolutions (`Γ`-acyclic in `AbSheaf X`), computing `Hom_{D(AbSheaf X)}(ℤ_X[0], Q(K)[k])` with `ℂ →+* End(K)` recovers the exact `ℂ`-vector space structure on $\mathbb{H}^k(X^{\mathrm{an}}, K)$.
  - *`GeneralizedHodgeConjecture → OrdinaryHodgeConjecture`:* Verified directly in `Statement.lean:107-136` by specializing `k = 2 * p`, `c = p`, `H = Submodule.span ℚ {α}`.

### 3.3 Live Lean `4.36.0` Verification & Axiom Audit Executed
- **Static Escape-Hatch Scan:** `0` occurrences of `sorry`, `admit`, `axiom`, `opaque`, `unsafe`, `native_decide`, `ofReduceBool`, `implemented_by`, `extern`, or `lcProof` across all `6` `.lean` files.
- **Style Linter (`sextics/scripts/check-lean-style.py`):** `PASS` (`6/6` files on both `main` and `PR #1`).
- **Live Compilation (`lake build`, `leanprover/lean4:v4.36.0`):** `PASS` (`6908/6908` jobs, `0` warnings) on both `main @ f65f5af` and `PR #1 @ 4613b9c`.
- **Live Kernel Replay (`lake env leanchecker HodgeStatement`):** `PASS` (`exit 0`).
- **Live Axiom & Kernel Expression Audit:**
  - `#print axioms` on `29` core `main` exports + `3` `PR #1` theorems: strictly `[propext, Classical.choice, Quot.sound]`.
  - Independent `Audit.lean`-style empty-extension kernel dependency walker (`withImportModules #[{module := `HodgeStatement}] {}` over `ci.type`, `ci.value?`, `inductInfo.ctors`) across `8` core declarations (`GeneralizedHodgeConjecture`, `OrdinaryHodgeConjecture`, `ordinaryHodgeConjecture_of_generalizedHodgeConjecture`, `fermatSexticFourfold`, `zariskiDim_cp0`, `finrank_coneTangentSpace`, `holExtDeriv_comp_zero`, `filtrationSubmodule_eq_bot_of_isZero_ge_of_quasiIso`): strictly `[propext, Classical.choice, Quot.sound]`.
- **Live Non-Vacuity & Sign Probes (written & compiled in Lean `4.36.0` during audit, deleted with cache):**
  - `constHolForm_one_ne_zero : constHolForm pointVariety ⊤ 1 ≠ 0` — **PASS** (`HolForm` sections are non-trivial).
  - `bettiQ_cp0_neg_subsingleton : Subsingleton (BettiQ pointVariety.topCat (-1))` — **PASS** (negative cohomological degrees vanish via `DerivedCategory.subsingleton_hom_of_isStrictlyLE_of_isStrictlyGE`).

---

## 4. Verified `SOP-23` Catches (Read-Only Upstream; Report to `@coordinator` First)

1. **Missing CI + Kernel/Style Audit on `hodge-computer/statement`:** Unlike sibling `hodge-computer/sextics` (which enforces `Audit.lean`, `leanchecker`, and `check-lean-style.py` in GitHub Actions), `statement` has `0` `.github/workflows/` CI files and `0` automated axiom/style checks (`check-lean-style.py` already passes `6/6`).
2. **`SanityChecks.lean` Only Tests `H = ⊥` for Coniveau & Omits Positive Cohomology/Form Non-Triviality:** Every `HasGeometricConiveau` check instantiates `H = ⊥`; adding `constHolForm_one_ne_zero` and `bettiQ_cp0_neg_subsingleton` (live-verified above) plus `Nontrivial (BettiQ pointVariety.topCat 0)` proves non-collapse directly inside `SanityChecks.lean`.
3. **Minor Precision Catches in `EQUIVALENCE.md` & `README.md`:**
   - `EQUIVALENCE.md:24` writes $F_j(w) = z_i^{e_j} g_j(w / w_i)$ instead of $w_i^{e_j} g_j(w / w_i)$ (clearing denominators in variable $w_i$, not base point $z_i$).
   - `EQUIVALENCE.md:22,26` claims every `X : SmoothProjectiveVariety N d` has pure dimension $d$, whereas `SmoothProjectiveVariety N d` allows `carrier = ∅` (which vacuously satisfies `isSmooth` and has `zariskiDim ∅ = ⊥ ≠ d`, though it leaves GHC/OHC truth values unchanged). Adding `carrier.Nonempty` (or explicitly noting the `∅` convention in Claim 1.1) tightens the formal contract.
   - `README.md:3` calls `ordinaryHodgeConjecture_of_generalizedHodgeConjecture` a "15-line specialization" (`Statement.lean:107-136` is `30` lines); `PR #1` (`4613b9c`) cleanly formalizes the `2c > k` claim noted in `EQUIVALENCE.md:127`.
4. **Aletheia / `wc-spec` Tooling Catch:** `aletheia audit-check --lean-audit` flags internal project imports (`HodgeStatement.ProjectiveVariety`, etc.) as `LEAN4_NON_INIT_IMPORT` when run directly on individual files without `--allow-project-import HodgeStatement`.

---

## 5. Turn-0 Interposition (`SOP-19`), Historical (`SOP-16`) & Forward Unlocks (`SOP-22`)

### 5.1 Turn-0 `portal_ingest_interpose.py` Results
- **Pillars Hit:** `pure_math_formal` (`score=5`: `spectral_inertia_duality`, `formal_lean_certificate`, `collective_sheaf_game_topology` -> `S204`, `S21h`, `S21d`, `S105`), `verification_swarm` (`score=1`: `eval_governance_efficiency` -> `S160`, `S168`, `S201`, `S147`).
- **Lexical False Hit Quarantined (`Law 5`):** `architecture_silicon` (`score=1` on `"kernel"`) = **`NO_FORCED_BRIDGE`** (Lean type-checking kernel $\neq$ GPU/Fourier arithmetic kernel). `bio_connectome`, `historical_heritage`, `optimization_quantization`, `physical_engineering` = `0`.

### 5.2 Cross-Repo Operator Transfers & Honest `NO_FORCED_BRIDGE` Walls

| Target | Verdict | Exact Operator Transfer or Structural Obstruction (`Law 5`) |
|---|---|---|
| **`wc-spec`** | **STRONG BRIDGE** (`EXP-P381-WCSPEC-ORACLE`, `EXP-P381-AUDIT-MUTANTS`) | (1) Port `sextics` `Audit.lean` (`withImportModules #[...] {}` empty-initializer guard + exact `trusted.constants` comparison + transitive `ci.type`/`value?`/`ctors` walk) + `check-lean-style.py` nested-comment/raw-string lexer (`lex_lean_lines`) into `wc-spec` `R1–R3` (`lean_oracle.py`); (2) harvest `statement` + `EQUIVALENCE.md` + adversarial mutations (filtration index shift, `⟦-k⟧` shift sign flip, missing `isSmooth`/`carrier.Nonempty`, `ℕ` vs `WithBot ℕ∞` codimension truncation) as a **`formal-claims-audit` eval track** (`allow_mathlib=true`, `R1` allowlist `[propext, Classical.choice, Quot.sound]`). **`NO_FORCED_BRIDGE`** into `wc-spec` Pure-`Init` `corpus_stage3` (`statement` imports `Mathlib` and uses `Classical.choice`). |
| **`wc-opti`** | **TOOLING BRIDGE** (`EXP-P381-OPTI-AUDIT`) / **MATH `NO_FORCED_BRIDGE`** | Port `sextics` `Audit.lean` empty-extension environment check + `trusted.constants` anti-tamper diff into `wc-opti/lean/VerifyAxioms.lean` (`0`-axiom checks on `OptiEquiv.lean`). **`NO_FORCED_BRIDGE`** between `statement` derived sheaf cohomology and `OptiEquiv.lean` Hadamard/quotient kernel certs. |
| **`math0`** | **METHOD BRIDGE** (`EXP-P381-MATH0-VERIFY`) | Apply the 2-layer architecture (`statement` minimal-equivalence statement + `sextics` `Verify.lean` polynomial witness checker) to `math0` non-binary GF(q) code and Hardin transfer-matrix checkers (`AREAS.md`). |
| **`transverse-interp`** | **`NO_FORCED_BRIDGE`** (`Law 5`) | Zero exact-operator overlap between complex projective Hodge filtration / derived sheaf cohomology and empirical LLM linear representation whitening (`W_white`, `H_4/H_{16}`, `Had.16.3`). |
| **`incentre-lattices`** | **`NO_FORCED_BRIDGE`** (`Law 5`) | Zero exact-operator overlap between Euclidean polyhedral incentre rigidity and complex projective Zariski Krull dimension / holomorphic de Rham hypercohomology. |
| **`Bayt al-Ḥikma` (`SOP-16`)** | **STRICT `NO_FORCED_BRIDGE` on `statement`** / Partial on `sextics` | Modern homological/complex-analytic Hodge coniveau (Grothendieck 1969) has **`NO_FORCED_BRIDGE`** to classical Arabic heritage mathematics (`OWN_TERMS_FIRST`). Only sibling `sextics`'s homogeneous polynomial resultant/elimination reduction overlaps the classical algebraic elimination lineage (`al-Kāshī` / `al-Samawʾal`, already scoped under `Portal 49` / `Track S55`). |

### 5.3 Recursive Depth-1/2 Forward Unlocks (`SOP-22` `U-1..U-5`)
1. **`U-1` (Compositional Multiply):** Combine `sextics` `Audit.lean` empty-initializer constant-table verification + `check-lean-style.py` nested Lean lexer with `wc-spec` `R1–R3` (`lean_oracle.py`) and `wc-opti` `VerifyAxioms.lean` -> eliminates initializer/shadowing evasion in Mathlib & Pure-`Init` harnesses.
2. **`U-2` (Parameter-Free Equivalence Pivot):** `hodge-computer/statement`'s preimage-filtration trick ($\iota_*^{-1}(\mathrm{im}\, j_p)$) yields an `~18.7×` LOC reduction (`65,991 -> 3,352` LOC) by avoiding inverting a quasi-isomorphism inside Lean — a reusable formalization pattern for `formal-claims-audit` benchmarks in `wc-spec`.
3. **`U-4` (`LOCK × KEY`):** `wc-spec`'s `formal-claims-audit` eval spec (`EVAL_AND_CONTAMINATION_PROTOCOL.md` §2.1) unlocks immediate non-contaminated Mathlib-level faithfulness testing when paired with `hodge-computer/statement` + `EQUIVALENCE.md` + `Robby955` PR `#1` + synthetic mutant statements.
4. **`U-5` (Depth-2 Chain):** `statement` + `sextics/Audit.lean` $\to$ `wc-spec` `R1–R3` Mathlib-enabled `formal-claims-audit` oracle $\to$ post-Stage-3 Frontier Eval on `EXP-HALO-SCALE-01` models (`0` Pure-`Init` contamination; gated by `R1–R5` + `0` `ground0` 13-gram overlap).
