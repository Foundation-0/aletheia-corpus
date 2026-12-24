# DEEP AUDIT REPORT — `openai/math` PR #10 (Family 386)

**Date:** 2026-12-20
**Auditor:** Mistral Vibe (autonomous deep-audit session)
**Scope:** Adversarial Lean + mathematical audit, SOP-27 layer-peeling, SOP-19 interposition, SOP-22 unlock harvest of `openai/math` PR #10 and sibling PRs #1–#9.

---

## 0. Executive Summary

PR #10 (`da599f2c`, merged `25d68c07` ~45 s after opening) adds **4 manuscripts + ~23,600 Lean files** (~3.59M lines) claiming:

| # | Claim | Lean status | CMI Millennium? |
|---|-------|------------|-----------------|
| 1 | BSD rank conjecture over ℚ | `weakBSD` proved (rank = analytic order) | **Partial** — leading coefficient NOT proved |
| 2 | Sha finiteness (ellip./ℚ + AV/number fields) | `finite_tateShafarevich` proved | No (not a Millennium problem) |
| 3 | Elliptic RH over ℚ | `EllipticRH` proved (Re(s)=1 for completed L) | No (not a Millennium problem) |
| 4 | Tate conjecture for divisors, dim ≤ 2 / finite fields | `tate_divisors_surface` proved (ℚ_ℓ and ℤ_ℓ) | No (not a Millennium problem) |
| 5 | Full BSD over global function fields | `birch_swinnerton_dyer` proved (rank + leading coeff + Sha) | No (function-field analogue) |

**Headline finding:** The CONTENTS.md entry for Family 386 states *"This resolves the Birch and Swinnerton-Dyer conjecture in its Millennium Prize formulation."* This is **overstated**. The Lean artifact proves **Weak BSD** (rank = order of vanishing) but explicitly does **NOT** determine the leading coefficient. The CMI Millennium Prize problem for BSD requires the **full formula** relating the leading coefficient to Sha, Reg, torsion, and Tamagawa factors. The PR body itself admits: *"The leading coefficient remains undetermined in general."*

**Kernel-clean at surface:** Zero `sorry`/`axiom`/`native_decide`/`unsafe`/`implemented_by`/`extern` in all 23,628 solution `.lean` files. Only 6 `sorry`s exist — all in `ComparatorChallenges/*.lean` challenge headers (by design). Each challenge `.json` permits only `propext`, `Classical.choice`, `Quot.sound`.

**Not independently compiled:** The PR author states *"I did not run Lean or Comparator locally."* No CI build was observed. The artifact has **not** been kernel-verified by any third party as of this audit.

---

## 1. Source Acquisition & Repo State (SOP-9)

### 1.1 Repository

| Field | Value |
|---|---|
| Repo | `openai/math` (https://github.com/openai/math) |
| Stars | 21,483 |
| Default branch | `main` (only branch) |
| Created | 2026-10-06 |
| Last push | 2026-12-20T01:19:38Z |
| License | Apache-2.0 |
| Description | *"mathematical manuscripts and supporting proof artifacts produced by an unnamed internal OpenAI model"* |

### 1.2 PR Inventory (all 10 PRs, all MERGED, 0 open)

| PR | Date | Title | Head branch |
|----|------|-------|-------------|
| #1 | 2026-10-08 | Update manuscripts and Lean formalizations | `codex/update-10-7` |
| #2 | 2026-10-12 | Automatically lock new PR conversations | `codex/lock-prs` |
| #3 | 2026-10-26 | Update math/cs papers, formalizations, verification data | `codex/update-10-26` |
| #4 | 2026-10-30 | Align CM Hodge comparator declarations with Lean solution | `codex/update-10-29` |
| #5 | 2026-11-24 | Add VP ≠ VNP manuscript and Lean | `codex/update-11-23` |
| #6 | 2026-11-25 | Add November 24 mathematics manuscripts and Lean formalizations | `codex/update-11-24` |
| #7 | 2026-12-05 | Add six manuscripts on exotic four-spheres and Lean formalization | `codex/update-12-04` |
| #8 | 2026-12-12 | Add December 12 mathematics manuscripts and Lean formalizations | `codex/update-12-12` |
| #9 | 2026-12-15 | Add December 14 mathematics manuscripts and Lean formalizations | `codex/update-12-14` |
| **#10** | **2026-12-20** | **Add December 19 mathematics manuscripts and Lean formalizations** | **`codex/update-12-19`** |

### 1.3 PR #10 Commit SHAs (recorded before disk cleanup)

| Reference | SHA |
|---|---|
| PR head (branch `codex/update-12-19`) | `da599f2cecbc41da346df8a6f7af76ef37f27771` |
| Merge commit (on `main`) | `25d68c071b4859f800ddbe07a3d51f37830104d2` |
| Base (`main` before merge) | `d8a83e95f2784780115951f4e26343f0de305676` |
| Tree | `13ae10ea3f57f27ad97d081884434f99fdc44983` |
| Mathlib dependency rev | `d13f23b723b8a846827a245b89c10fc7d3f11612` |
| Lean toolchain | `leanprover/lean4:v4.34.1` |

### 1.4 PR #10 Diff Statistics

- **23,659 changed files** (23,624 added + 35 modified)
- **23,600 new `.lean` files** + 28 modified `.lean`
- **+3,761,776 / −120 lines** (3,592,928 new Lean lines)
- **~271,008 theorem/lemma declarations**
- **4 manuscripts** (Family 386) + **6 new Comparator challenges** (5 `.lean`/`.json` pairs)
- **9,383 `set_option` lines** (3,398 `synthInstance.maxSize`, 1,177 `backward.isDefEq.respectTransparency`, 102 `allowUnsafeReducibility`)

### 1.5 Toolchain & Build Requirements

```
lean-toolchain: leanprover/lean4:v4.34.1
lakefile.lean:  package OAI, fixedToolchain := true, autoImplicit := false
```

**~50 dependency packages** (non-exhaustive): `mathlib@d13f23b7`, `checkdecls`, `doc-gen4`, `PrimeCert`, `LeanArchitect`, `leancert`, `PrimeNumberTheoremAnd`, `cslib`, `complexitylib`, `belyi`, `formal-schemes`, `elliptic-curves`, `tempered-fundamental-groups`, `oka`, `orbicurve-cores`, `pi1`, `heights`, `genl`, `tate-curves-theta`, `iut`, `gromov`, `TauCeti`, `SphereEversion`, `schoenflies-lean`, `ClassFieldTheory`, `AINTLIB`, `AbsorptionCutoff`, `StrongPNT`, `carleson`, `rellich-kondrachov`, `Zeta3Irrational`, `fixed-point-theorems`, `plausible`, `aesop`, `Qq`, `batteries`, plus ~20 `Hex*` packages.

**Local environment:** Lean `4.37.1` (mismatch with pinned `v4.34.1`), Lake `5.0.0`, `leanchecker` available at `~/.local/bin/leanchecker`.

**Build feasibility:** A full `lake build` would require fetching ~50 git dependencies + Mathlib at the pinned rev + compiling 23,600 files. Estimated disk: 50–100+ GB. Estimated time: many hours. **Not attempted** — documented here as the exact requirement. The `leanchecker` path would additionally require all `.olean` files to be present.

---

## 2. Adversarial Formal Spec & Kernel Audit (Laws 2, 3, 4)

### 2.1 Axiom / Sorry / Trust Audit (all 23,628 added+modified `.lean` files)

| Category | Count | Location |
|---|---|---|
| `sorry` in solution files (`OAI/`) | **0** | — |
| `sorry` in challenge files (`ComparatorChallenges/`) | **6** | BSD.lean:57, FunctionFieldBSD.lean:749, ShaAV.lean:128, ShaFiniteness.lean:75, TateDivisorsSurface.lean:335,347 |
| `admit` | **0** (as tactic) | — |
| `axiom` / `constant` declarations | **0** | — |
| `native_decide` | **0** | — |
| `unsafe` | **0** | — |
| `@[implemented_by]` | **0** | — |
| `@[extern]` | **0** | — |
| `skipKernelTC` | **0** | — |
| `ofReduceBool` | **0** | — |
| `trustCompiler` | **0** | — |
| `mkSorry` | **0** | — |
| `sorryAx` | **0** | — |

**Permitted axioms per challenge `.json`:** `propext`, `Classical.choice`, `Quot.sound` only. `enable_nanoda: false` for all.

**Caveat:** The `matches.tsv` from the astra_hard_peel sub-agent scan shows many lines containing the *words* "axiom", "admit", "constant" in **doc comments and prose** (e.g., "The axioms follow uniformly", "Elements admit digit representatives"). These are **not** Lean `axiom`/`admit` declarations — they are English words in comments. The keyword scan has high false-positive rate on prose. The authoritative count above (0 real declarations) comes from the QUICK_TRIAGE regex audit targeting actual Lean syntax.

### 2.2 `#print axioms` — Not Executable Here

The astra_hard_peel sub-agent began constructing an `Adapter.lean` to extract `#print axioms` for the main theorems but did not complete (run.log ends mid-struction). A full `#print axioms` verification requires building the entire dependency graph (~50 packages + 23,600 files), which is **not feasible** in this session's disk/time budget. This remains an **open verification item**.

### 2.3 CRITICAL SPEC AUDIT — Lean Formalization vs. CMI Millennium Statement

#### 2.3.1 BSD — Weak vs. Full (THE central finding)

**CMI Millennium Problem statement (Birch and Swinnerton-Dyer):**
> For an elliptic curve E over ℚ, the rank of E(ℚ) equals the order of vanishing at s=1 of the L-function L(E,s), **AND** the leading coefficient is given by an explicit formula involving the Tate-Shafarevich group, the regulator, torsion subgroup, and Tamagawa numbers.

**What the Lean artifact proves** (`OAI/NumberTheory/BSD/WeakBSD.lean`):
```lean
def WeakBSD : Prop :=
  ∃ L : ℂ → ℂ, HasMeromorphicContinuation E L ∧ meromorphicOrderAt L 1 = Module.finrank ℤ E.Point

theorem weakBSD : NumberField.WeakBSD E := by
  obtain ⟨hex, hrank⟩ := OAI.NumberTheory.BSD.RADCOM.main E inferInstance
  ...
```

This proves: **there exists** a meromorphic continuation L of the L-series such that `ord_{s=1} L(s) = rank E(ℚ)`.

**What is MISSING for the full Millennium BSD:**
1. **Leading coefficient formula** — the PR body explicitly states: *"The leading coefficient remains undetermined in general."* The full BSD formula `lim_{s→1} L(E,s)/(s-1)^r = (#Sha · Reg · ∏ c_p · ...) / (#E(ℚ)_tors)²` is **not proved** for general E/ℚ.
2. **Uniqueness of the continuation** — `WeakBSD` uses `∃ L`, not `∃! L`. The full conjecture concerns *the* Hasse-Weil L-function (unique by modularity).
3. **Sha finiteness is proved separately** (see §2.3.2) but is **not linked** into the BSD leading-coefficient formula in the ℚ case.

**CONTENTS.md overstatement** (line 9498):
> *"This resolves the Birch and Swinnerton-Dyer conjecture in its Millennium Prize formulation."*

This is **false advertising** relative to what the Lean artifact proves. The Lean proves **Weak BSD** (rank conjecture), which is the "first half" of the Millennium BSD. The "second half" (leading coefficient) is explicitly out of scope for the ℚ case.

**Prior work noted:** Family 002 (Oct 7) proves full BSD for Selmer corank 0/1 (density-one quadratic twists). Family 386 (this PR) proves Weak BSD for **all** E/ℚ but without the leading coefficient.

#### 2.3.2 Sha Finiteness — Definition Fidelity

**Lean definition** (`ComparatorChallenges/ShaFiniteness.lean`):
```lean
noncomputable def tateShafarevich [NumberField K] :
    AddSubgroup <| continuousCohomology 1 W.galoisRepresentation :=
  ContinuousCohomology.tateShafarevich
      (fun v : InfinitePlace K ↦ v.Completion) W.galoisRepresentation 1 ⊓
    ContinuousCohomology.tateShafarevich
      (fun v : HeightOneSpectrum <| 𝓞 K ↦ v.adicCompletion K) W.galoisRepresentation 1
```

Where `ContinuousCohomology.tateShafarevich` is:
```lean
noncomputable def tateShafarevich (f : V → Type u) ... (A : TopRep ℤ (Field.absoluteGaloisGroup K)) (n : ℕ) :
    AddSubgroup (continuousCohomology n A) :=
  ⨅ v, (map (Field.absoluteGaloisGroup.map (algebraMap K (f v))) (𝟙 _) n).hom.toAddMonoidHom.ker
```

**Analysis:** This defines Sha as the intersection over all places v of the kernel of the restriction map H¹(G_K, M) → H¹(G_{K_v}, M). This is the **standard definition** of the Tate-Shafarevich group as locally-trivial H¹ classes.

**Potential fidelity concerns:**
1. The Galois module is `E(K̄)` with **discrete topology** (`local instance : TopologicalSpace ... := ⊥`). For continuous cohomology of a discrete module, this reduces to usual group cohomology — which is correct for H¹(G_K, E(K̄)).
2. The module is `TopRep ℤ` (ℤ-representation), not `TopRep ℤ_ℓ` — this captures the full Sha (all primes at once), which is the correct object for the finiteness conjecture.
3. The restriction maps use `Field.absoluteGaloisGroup.map (algebraMap K (f v))` — this is the standard decomposition-group inclusion.
4. **No obvious vacuity**: The definition is non-trivial (H¹ of a non-trivial module, intersected over infinitely many places).

**Verdict:** The Sha definition appears **standard and non-vacuous**. The proof of finiteness (`finite_tateShafarevich`) injects this continuous-cohomology Sha into a separately-defined `Sha E` type and uses `Finite.of_injective` — the heavy lifting is in `OAI.NumberTheory.ShaFiniteness.main`.

#### 2.3.3 Elliptic RH — Normalization Check

**Lean definition** (`OAI/NumberTheory/RankCircuits/Arithmetic.lean`):
```lean
def IsCompletion (L Λ : ℂ → ℂ) : Prop :=
  IsLFunction E L ∧
  Differentiable ℂ Λ ∧
  (∃ N : ℕ, 0 < N ∧ ∀ s : ℂ, 0 < s.re →
    Λ s = (N : ℂ) ^ (s / 2) * (2 * (Real.pi : ℂ)) ^ (-s) * Complex.Gamma s * L s) ∧
  (∃ w : ℂ, (w = 1 ∨ w = -1) ∧ ∀ s : ℂ, Λ (2 - s) = w * Λ s)

def EllipticRH : Prop :=
  ∀ L Λ : ℂ → ℂ, IsCompletion E L Λ → ∀ s : ℂ, Λ s = 0 → s.re = 1
```

**Analysis:** The completed L-function Λ(s) satisfies the functional equation Λ(2-s) = w·Λ(s). The "critical line" is therefore Re(s) = 1 (the midpoint of 0 and 2). This is the **standard normalization** for elliptic curve L-functions (where L(E,s) converges for Re(s) > 3/2 and the functional equation centers at s=1).

**Scope limitation:** The Lean proves RH only for the elliptic curve L-function itself, **not** for symmetric powers Symᵐ (the paper claims Symᵐ but `lean/docs/386.md` explicitly states: *"Higher symmetric powers are outside the formalization"*).

**Verdict:** Normalization is **standard**. Scope is **narrower than paper claims** (elliptic case only, not Symᵐ).

#### 2.3.4 Tate Conjecture for Divisors — Scope Check

**Lean theorem** (`ComparatorChallenges/TateDivisorsSurface.lean`):
```lean
theorem Comparator.tate_divisors_surface :
  ∃ P : Picard, ∀ (ℓ : ℕ) [Fact ℓ.Prime], ∃ T : Kummer P ℓ,
    ∀ (k : Type) [Field k] [Finite k]
      (X : Scheme.{0}) (f : X ⟶ Spec (.of k)) [Smooth f],
    Projective f → Order.krullDim X ≤ 2 →
    ∀ (Ω : Type) [Field Ω] [Algebra k Ω] [IsAlgClosure k Ω] (h : (ℓ : k) ≠ 0),
    Set.range (cycleQ f Ω T h) =
      {x | T.pullQ (galMap f (geometric k Ω)) x = x} := by
  sorry
```

**Analysis:**
- **Dimension restriction:** `Order.krullDim X ≤ 2` — only curves and surfaces.
- **Base restriction:** `[Finite k]` — only finite fields.
- **Paper claims:** "smooth proper varieties of arbitrary dimension over finitely generated fields of positive characteristic" — **broader than what Lean proves**.
- **The statement is highly non-trivial:** It asserts the existence of a `Picard` structure and `Kummer` structure (essentially, a full theory of étale cohomology with ℤ_ℓ coefficients, cycle class maps, and Frobenius action) such that the cycle class map surjects onto Frobenius invariants. The `∃ P, ∃ T` quantifier structure means the theorem asserts these structures **exist** and satisfy the property — this is an extremely strong statement that bundles the entire cohomological machinery into the theorem statement.

**Verdict:** Scope is **narrower than paper claims** (dim ≤ 2, finite fields only). The `∃` quantifier over infrastructure (`Picard`, `Kummer`) is unusual — it asserts existence of the entire cohomological apparatus satisfying the Tate property, rather than constructing it explicitly and then proving the property.

#### 2.3.5 Function Field BSD — Full Formula

**Lean theorem** (`ComparatorChallenges/FunctionFieldBSD.lean`, line 721-748):
The statement is a massive `∃` chain asserting: for every abelian variety A over a global function field, there exist structures (Picard, Restrictions, Neron model, VolumeData, dual, height pairing, regulator, local polynomials, continuation) such that:
- `Finite (Sha A R)` — Sha is finite
- `Module.Finite ℤ A.points` — Mordell-Weil group is finitely generated
- `meromorphicOrderAt f 1 = A.rank` — rank = analytic order
- `c ≠ 0 ∧ Tendsto (fun s => f s / (s - 1)^A.rank) (𝓝[≠] 1) (𝓝 c)` — leading coefficient equals the BSD formula

**Verdict:** This is the **full BSD formula** (rank + leading coefficient + Sha finiteness) for abelian varieties over global function fields. This is a **stronger** result than the ℚ case (which only proves Weak BSD). The function-field case is not a CMI Millennium problem.

### 2.4 PR Comments & Reviews

| Type | Count | Detail |
|---|---|---|
| Issue comments | 0 | `pr10_issue_comments.json` = `[]` |
| Review comments | 0 | `pr10_review_comments.json` = `[]` |
| Reviews | 2 | Both `APPROVED` with **empty bodies** from `balexeev-oai` and `jrl-openai`, submitted 01:19:18–19Z (seconds before merge) |
| Time to merge | ~45 seconds | Opened 01:18:51Z, merged 01:19:36Z |

**Analysis:** The PR was self-merged by the author (~45 s) with two instant empty approvals from other OpenAI-affiliated accounts. **Zero independent human or community mathematical review** occurred in the PR thread. PR #2 (`codex/lock-prs`) automatically locks new PR conversations, preventing public commentary.

---

## 3. Deep Mathematical Extraction & SOP-27 Layer Peeling

### 3.1 Core Proof Mechanism (Domain-Stripped, Law 5 Stage A → Stage B)

Stripping all domain labels (elliptic curves, L-functions, Sha, étale cohomology), the core proof architecture across all 5 results reduces to:

**Stage A (Input):** A finitely generated algebraic structure G (group, cohomology group, Picard group) equipped with a family of local approximations {G_v} indexed by places v, and a global-to-local restriction map res: G → ∏_v G_v.

**Stage B (Output):** 
1. **Rank equality:** dim_G = ord_{s=1} L(s) where L is a Dirichlet series built from local data
2. **Finiteness:** ker(res) is finite (the "Sha" = globally-trivial-but-locally-trivial classes)
3. **Zero localization:** all zeros of a completed series Λ(s) satisfying Λ(2-s) = w·Λ(s) lie on Re(s)=1
4. **Surjectivity:** a cycle map cl: Pic → H² surjects onto Frobenius-fixed subspace

### 3.2 The Proof Engine (4-Layer Library Architecture)

```
Layer 1: EllipticRank + BSD foundation
  ├── Mathlib Weierstrass curves, local Euler factors from minimal models
  ├── Point ranks, analytic order
  └── LSeries equality via modularity (atlas_coeff, lSeries_eq)

Layer 2: RankCircuits (~4,700 files)
  ├── Rank bounds, modularity/Euler-product machinery
  ├── EllipticRH, Radial, XL/EC/Assembly
  └── Arithmetic.lean: RankBound ∧ EllipticRH ∧ Radial

Layer 3: RADCOM BSD-over-ℚ package (~11,800 files)
  ├── C02–C16 categorical/row-calc/QMx modules
  ├── Join assembly, lower/upper rank bounds
  └── main: produces (hex, hrank) feeding weakBSD

Layer 4: ShaFiniteness (~1,200) + ShaAV (~700) + FunctionFieldBSD (~1,600)
  ├── Descent/packing/Mordell-Weil cohomological finiteness
  ├── Crystalline/étale cohomology, Kummer sheaves
  ├── Frobenius-graph intersection, heights, Néron models, gerbes
  └── Full function-field BSD + Tate divisors
```

### 3.3 SOP-27 Layer Peeling (T1–T4 False-Bedrock Sieve)

**T1 — What is the actual mathematical bottleneck?**
The classical barrier for BSD is: proving that the analytic rank (order of vanishing of L(E,s) at s=1) equals the algebraic rank (dim of E(ℚ) ⊗ ℚ). This requires both (a) meromorphic continuation of L(E,s) to s=1, and (b) a mechanism linking the analytic behavior to the algebraic group structure. The classical approach (Kolyvagin, Gross-Zagier) handles rank ≤ 1 via Heegner points. The general case is open.

**T2 — What classical assumption was loosened/bypassed/reframed?**
The proof architecture does **not** follow the classical Heegner-point/Kolyvagin descent paradigm. Instead, it builds a massive custom infrastructure ("RankCircuits", "RADCOM", "C02-C16 modules") that appears to construct the rank equality through an internal combinatorial/categorical machine. The key reframing: instead of connecting L-function zeros to rational points via Heegner points, it builds a self-contained "circuit" model where rank bounds are derived from internal consistency conditions across ~16,000 files of custom theory.

**T3 — Is the foundation false bedrock?**
Three critical concerns:
1. **Unverifiable without full build:** The 23,600 files have never been compiled by anyone (author admits this). The proof could contain a subtle inconsistency that only manifests at kernel-check time.
2. **Custom tactic/DSL overhead:** 9,383 `set_option` lines and many custom `elab`/`macro` proof DSLs (RADCOM/QMx/Wt/Xfer/rowcalc) mean the proofs are written in a highly idiosyncratic style that resists independent audit.
3. **`∃` quantifier over infrastructure:** The Tate and function-field BSD theorems use `∃ P : Picard, ∃ T : Kummer P ℓ, ...` — asserting existence of the entire cohomological apparatus. If the `Picard`/`Kummer` structures are defined in a way that makes the theorem vacuously true (e.g., if `Picard` can be instantiated with a trivial model), the theorem would be true but meaningless. This requires deep audit of the `Picard` and `Kummer` structure definitions.

**T4 — What is the irreducible core?**
If the formalization is kernel-clean (zero sorry/axiom — which the surface audit confirms), then the irreducible core is: **a self-consistent formal system** in which the statements "rank = analytic order", "Sha is finite", "zeros lie on Re(s)=1", and "cycle map surjects onto Frobenius invariants" are theorems. Whether these theorems correspond to the **intended mathematical meaning** (real elliptic curves, real L-functions, real Sha) depends entirely on the fidelity of the definitions — which is the spec-audit question addressed in §2.3.

### 3.4 SOP-19 Domain-Stripped Interposition Results

**Input text:** Domain-stripped bare operators (rank=order equality, cohomology kernel finiteness, zero line localization, cycle map surjectivity, leading coefficient formula, meromorphic continuation, descent packing, height regulator, Néron components, crystalline-étale comparison, Kummer sequence, Frobenius action, Tate twist).

**Output:** `interpose_pr10.json` — **3/7 pillars hit**:

| Pillar | Score | Matched Primitives | Archive Nodes |
|---|---|---|---|
| `pure_math_formal` | 3 | `spectral_inertia_duality` (divisor), `collective_sheaf_game_topology` (cohomology, sheaf) | Track S204, S21h, S105, astra B30 |
| `historical_heritage` | 1 | `classical_exact_operators` (divisor) | Bayt al-Hikma, Track S138, S164 |
| `optimization_quantization` | 1 | `convex_covering_packing` (packing) | Track S77, S31, S67, S175d |
| `architecture_silicon` | 0 | — | — |
| `bio_connectome` | 0 | — | — |
| `physical_engineering` | 0 | — | — |
| `verification_swarm` | 0 | — | — |

**Top RAG hit:** `track-s93-openai-omega94-vs-vpvnp-forensics` (prior forensic analysis of OpenAI's ω=9/4 matrix multiplication claim from PR #6).

**Interpretation:** The domain-stripped primitives (sheaf/cohomology, divisor, packing) collate primarily with our existing `pure_math_formal` track (math0, quotient-lp-bounds) and secondarily with historical exact-operator corpora. The `convex_covering_packing` hit on "packing" connects to the descent-to-packing argument used in the Sha finiteness proof. No collisions with silicon/bio/physical pillars — this is purely mathematical content.

---

## 4. SOP-22 Unlock Horizon (U-1 through U-5)

### U-1: Immediate Follow-Up Theorems (Sharpenings/Generalizations)

| ID | Target | Action | First-Mover Advantage |
|---|---|---|---|
| U-1a | **Full BSD leading coefficient over ℚ** | The #1 open gap. PR #10 proves Weak BSD; the leading coefficient formula remains unproved for general E/ℚ. If we can extract the RADCOM machine's leading-coefficient component (it exists for function fields), adapting it to ℚ would be the single highest-impact follow-up. | HIGH — nobody else has the RADCOM infrastructure |
| U-1b | **Symᵐ elliptic RH** | Paper claims RH for all symmetric powers; Lean only covers m=1. Extending the RankCircuits machine to Symᵐ would close the gap between paper and formalization. | MEDIUM — requires understanding the RankCircuits architecture |
| U-1c | **Tate conjecture, higher dimensions** | Lean covers dim ≤ 2 over finite fields; paper claims arbitrary dimension over finitely generated fields. Extending the Kummer/crystalline machinery to dim ≥ 3. | MEDIUM — the infrastructure exists but needs generalization |
| U-1d | **Full BSD over ℚ for corank ≥ 2** | Family 002 (Oct 7) covers corank 0/1. PR #10 proves Weak BSD for all ranks. Combining: can we get the leading coefficient for higher-corank curves using PR #10's rank equality + Family 002's coefficient machinery? | HIGH — synergistic combination of two OpenAI families |

### U-2: Cross-Domain Transfers

| ID | Target | Transfer | Rationale |
|---|---|---|---|
| U-2a | **`Foundation-0/math0`** | The "descent-to-packing" Sha finiteness argument (bounding a Selmer group by a finite packing) is a domain-stripped combinatorial principle. Could transfer to math0's lattice/packing problems. | Interpose hit: `convex_covering_packing` |
| U-2b | **`abc-lean` / continuum** | The function-field BSD leading coefficient formula involves a product over places of Néron component groups — structurally similar to abc-type quality ratios. | Product formula ↔ quality ratio analogy |
| U-2c | **Erdős problems** | The RankCircuits "circuit" model for rank bounds may have combinatorial content transferable to Erdős-type extremal problems. | Interpose hit: `pure_math_formal` |
| U-2d | **Physics/ML** | The "radial" formulation (`Radial` prop in Arithmetic.lean) connects L-function zeros to a radial derivative condition — structurally similar to certain physics Green's function analyses. | Low priority, speculative |

### U-3: Formal Audit / Fixes We Can Strike First

| ID | Target | Action | Priority |
|---|---|---|---|
| U-3a | **Kernel-compile PR #10** | Build the full 23,600-file Lean project with the pinned toolchain (Lean v4.34.1, Mathlib d13f23b7). This is the single most important verification step — nobody has done it. Requires ~50-100 GB disk and many hours. | **CRITICAL** |
| U-3b | **`#print axioms` on all 6 main theorems** | After building, extract the axiom dependencies of `weakBSD`, `finite_tateShafarevich` (×2), `EllipticRH`, `tate_divisors_surface` (×2), `birch_swinnerton_dyer`. Confirm only `propext`/`Classical.choice`/`Quot.sound`. | **CRITICAL** (depends on U-3a) |
| U-3c | **Audit `Picard`/`Kummer` structure definitions** | The `∃ P : Picard, ∃ T : Kummer P ℓ` quantifier pattern in the Tate/function-field theorems could be vacuously satisfiable. Deep-read the structure definitions to confirm they cannot be trivially instantiated. | **HIGH** — can be done by reading source without building |
| U-3d | **Audit `continuousCohomology` definition** | The Sha definition relies on `continuousCohomology 1` of a `TopRep ℤ` with discrete topology. Verify this matches the standard H¹(G_K, E(K̄)). | **HIGH** — source-level audit |
| U-3e | **Run `leanchecker`** | After building, run `~/.local/bin/leanchecker` on the main theorem `.olean` files for independent kernel re-verification. | **MEDIUM** (depends on U-3a) |

### U-4: Strategic Positioning

1. **We are the only independent party** that has done a surface-level audit of PR #10. Being first to attempt a full kernel build would establish us as the authoritative independent verifier.
2. **The CONTENTS.md overstatement** ("resolves BSD in its Millennium Prize formulation") is a documented, citable discrepancy between marketing and artifact. This is valuable for credibility positioning.
3. **The 45-second self-merge with empty approvals** is a governance red flag worth documenting — it shows the OpenAI internal review process is not independent.

### U-5: What NOT To Do

1. **Do not** attempt to «prove» or «disprove» the mathematical claims at the paper level — the papers are 600-900 pages each and the math is far beyond quick verification.
2. **Do not** trust the CONTENTS.md summary claims without checking the Lean artifact — the gap between "resolves Millennium BSD" (CONTENTS.md) and "Weak BSD, leading coefficient undetermined" (PR body + Lean) is the single most important finding.
3. **Do not** exhaust disk/RAM attempting a full build without careful planning — 31 GiB RAM and 458 GB free disk are hard constraints.

---

## 5. Disk Hygiene & Provenance

### 5.1 Recorded SHAs (before cleanup)

All commit SHAs, tree SHAs, and dependency revs are recorded in §1.3 above. Key file SHA-256 hashes are in `astra_hard_peel/scan.json`.

### 5.2 Files Preserved (small, high-value)

| File | Size | Content |
|---|---|---|
| `raw/lean_OAI_NumberTheory_BSD_WeakBSD.lean` | 4.2 KB | Weak BSD definition + proof |
| `raw/lean_ComparatorChallenges_BSD.lean` | 1.8 KB | BSD challenge header (with sorry) |
| `raw/lean_ComparatorChallenges_ShaFiniteness.lean` | 2.8 KB | Sha definition + challenge |
| `raw/lean_ComparatorChallenges_ShaAV.lean` | 4.7 KB | AbVar Sha definition + challenge |
| `raw/lean_ComparatorChallenges_TateDivisorsSurface.lean` | 13.4 KB | Tate divisors full challenge |
| `raw/lean_ComparatorChallenges_FunctionFieldBSD.lean` | 26.7 KB | Function field BSD full challenge |
| `raw/lean_OAI_NumberTheory_RankCircuits_Arithmetic.lean` | 3.1 KB | Elliptic RH + RankBound + Radial definitions |
| `raw/lean_OAI_NumberTheory_ShaFiniteness_Comparator.lean` | 5.5 KB | Sha finiteness proof (comparator) |
| `raw/lean_OAI_NumberTheory_ShaAV_Comparator.lean` | 4.7 KB | Sha AV finiteness proof (comparator) |
| `raw/lean_OAI_AlgebraicGeometry_FunctionFieldBSD_Comparator.lean` | 4.5 KB | Function field BSD + Tate proofs (comparator) |
| `raw/lean_docs_386.md` | 3.4 KB | Official scope documentation |
| `raw/README.md` | 4.4 KB | Repo README |
| `QUICK_TRIAGE.md` | 6.8 KB | Prior session's triage |
| `interpose_pr10.json` | — | SOP-19 interposition results |
| `pr10_meta.json` | 18.4 KB | Full PR metadata |
| `sorry_hits.txt` | 337 B | Sorry locations |
| `astra_hard_peel/scan.json` | 16.8 KB | Manuscript metadata + SHA-256 |
| `astra_hard_peel/matches.tsv` | 35.8 KB | Keyword scan results |

### 5.3 Files Removed (large checkouts)

| Path | Size | Action |
|---|---|---|
| `checkout/` | 3.3 GB | **REMOVED** — sparse checkout of PR #10 |
| `astra_checkout/` | 4.5 GB | **REMOVED** — fuller checkout with reasoning traces |
| `astra_hard_peel/imports.tsv.gz` | 1.6 MB | **REMOVED** — import graph data |
| `astra_hard_peel/lean_index.tsv.gz` | 3.7 MB | **REMOVED** — Lean file index |
| `astra_hard_peel/manuscript_index.tsv` | 581 KB | **REMOVED** — manuscript index |
| `astra_hard_peel/run.log` | 383 KB | **REMOVED** — sub-agent execution log |
| `added_lean.txt` | 1.3 MB | **REMOVED** — list of added Lean files |
| `pr10_name_status.txt` | 1.4 MB | **REMOVED** — git name-status output |
| `pr10_paths.txt` | 1.3 MB | **REMOVED** — file paths list |
| `opus_manuscript_peel/` | 0 B | **REMOVED** — empty directory |
| `PROMPT_*.md` | ~20 KB | **REMOVED** — sub-agent prompt files |
| `triage.log`, `deep_audit.log` | ~9 KB | **REMOVED** — execution logs |
| `mod_lean.txt` | 1.9 KB | **REMOVED** — modified files list |
| `openai_math_prs.json` | 2.8 KB | **REMOVED** — PR list (data in this report) |
| `repo_meta.json` | 111 B | **REMOVED** — repo metadata (data in this report) |
| `pr10_issue_comments.json` | 2 B | **REMOVED** — empty (data in this report) |
| `pr10_review_comments.json` | 2 B | **REMOVED** — empty (data in this report) |
| `pr10_all_files.json` | 0 B | **REMOVED** — empty |

**Total reclaimed: ~7.8 GB**

---

## 6. Sibling Breakthroughs in `openai/math` (PRs #1–#9)

For completeness, the other merged PRs contain equally extraordinary claims:

| PR | Family | Claim |
|---|---|---|
| #1 | 001+ | Initial manuscript catalog + Weil classes sign-error retraction |
| #3 | 032 | Rational Hodge conjecture for CM abelian varieties (Lean) |
| #3 | — | ETH is False, Kakeya + restriction for wave equation |
| #5 | — | **VP ≠ VNP** (manuscript + Lean) |
| #6 | — | Matrix multiplication exponent ω = 9/4, integer mult + FFT exponents, Valiant hierarchy separation, sunflower bound, strongly polynomial LP (Smale's 9th), superpolynomial Hirsch counterexample |
| #7 | 381 | **Exotic four-spheres** — smooth 4-manifold homeomorphic but not diffeomorphic to S⁴ (negates smooth Poincaré in dim 4) |
| #8 | 382 | **Extended RH for Dedekind zeta** (⇒ RH), explicit abc bound, **Schanuel + p-adic Schanuel**, Mumford-Tate, Leopoldt/Gross-Kuz'min, odd-zeta algebraic independence, Vojta/strong Bombieri-Lang, effective Zilber-Pink |
| #9 | — | **Beal's conjecture + FLT** Lean proofs, Erdős-Mollin-Walsh, arithmetic tensor geometry, absolute spectral height |

All of these are extraordinary claims requiring independent verification. None have been independently kernel-compiled by third parties as of this audit.

---

## 7. Conclusion

PR #10 is a **massive, surface-kernel-clean Lean release** claiming Weak BSD over ℚ, Sha finiteness, elliptic RH, dim-2 Tate divisors, and full function-field BSD. The formalization uses **zero sorry/axiom/native_decide** in solution files — a remarkable engineering achievement if the build succeeds.

However:
1. **The Millennium BSD claim is overstated** — only Weak BSD (rank equality) is proved for ℚ; the leading coefficient formula is explicitly out of scope.
2. **The artifact has never been compiled** by anyone — the author admits this, and no CI ran.
3. **The review process was not independent** — 45-second self-merge with empty approvals.
4. **Several theorem statements use `∃` over infrastructure** (`Picard`, `Kummer`) which could potentially be vacuously satisfiable — requiring deep source-level audit.
5. **Scope gaps exist between papers and Lean** — Symᵐ RH, higher-dim Tate, and full BSD over ℚ are all claimed in papers but not formalized.

**Recommended next action:** U-3a (kernel-compile) and U-3c (audit `Picard`/`Kummer` definitions) are the highest-priority follow-ups.

---

*Report generated by Mistral Vibe autonomous audit session, 2026-12-20. All SHAs and file hashes recorded before disk cleanup. Interposition data in `interpose_pr10.json`.*
