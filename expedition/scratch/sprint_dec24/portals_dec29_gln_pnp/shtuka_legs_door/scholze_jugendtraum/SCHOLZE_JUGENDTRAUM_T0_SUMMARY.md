# SCHOLZE `Jugendtraum.pdf` + ALPOGE SHTUKA COMPONENTS — T0 EXTRACTION SUMMARY

Fetch date: 2026-12-29 ~13:27 UTC. All sources public HTTP, read-only, zero bypass, NO repo cloning.
Work dir: `shtuka_legs_door/scholze_jugendtraum/`.

## 1. `Jugendtraum.pdf` metadata (https://people.mpim-bonn.mpg.de/scholze/Jugendtraum.pdf)

- HTTP status: **200 OK** (Apache/2.4.72); Content-Type: application/pdf
- Content-Length: **2376431** bytes; Last-Modified: **Tue, 29 Dec 2026 09:54:36 GMT** (matches the claimed Dec 29, 2026 10:05 UTC MO-edit timeframe)
- SHA-256: `6d7e95abfee8d1224ce0c8243555dfe02827fadfaea371e49f58841913e226a0`
- Pages: **69** (PDF 1.5, letter); Producer: MiKTeX pdfTeX-1.40.24; CreationDate: Tue Dec 29 03:54:35 2026 CST
- Title page: "Shtukas over Spec(Z): Ein Jugendtraum — Peter Scholze"
- Preface (verbatim): "These are lecture notes for an ongoing course at MPIM in Winter 2026/27. Warning: Not proofread; use at your own risk. Peter Scholze, December 2026"
- Full text with page markers: `Jugendtraum_fulltext.txt` (2818 lines, "===== PAGE n =====" markers)

### Table of Contents / section outline (verbatim)

```
Shtukas over Spec(Z)                                     5
  Preface                                                5
  1. Lecture I: Introduction                             6
  2. Lecture II: Shtukas over function fields           16
  3. Lecture III: Shtukas over function fields, 2       23
  4. Lecture IV: Shtukas over function fields, 3        27
  5. Lecture IV: p-adic shtukas                         36
  6. Lecture V: p-adic shtukas and local Langlands      43
  7. Lecture VI: Transmutation into Gestalten           51
  8. Lecture VII: Coherent Duality vs Cartier Duality   56
  9. Lecture VIII: The real part                        60
Bibliography                                            67
```

### Core Spec(Z) shtuka statements (verbatim, Lecture I, pp. 14-15)

> **Dream.** There is a theory of shtukas over Spec(Z).
>
> **Goal of course.** Explain how such a theory might look like, and how the various themes above are related to it.
>
> **Disclaimer.** I cannot currently construct the theory.

Footnote 6 (p. 15, verbatim) — Scholze's own pointer to the Lean repo:
> "Independently, while this course was going on, a proposed definition of shtukas over Spec(Z) has appeared, resolving virtually all the questions mentioned above, via very heavy use of AI; cf. https://github.com/constantterm/gln. The relation to the contents of this course is not clear to me."

Also (p. 15, verbatim): "No AI was used in the generation of the ideas, or any part of this manuscript."

### Key definitions / theorems / conjectures in the notes

- **Definition 2.1** (p. 16, shtukas with no legs, function-field case): "An S-family of shtukas over X with no legs is a vector bundle E on X_S together with an isomorphism φ_E : F_S^* E → E of vector bundles on X_S."
- **Theorem 2.2 (Drinfeld)**: for S = Spec(k), k algebraically closed / F_q, the functor VB(X) → {(E, φ_E)} is an equivalence.
- **Definition 2.5**: S-family of shtukas over X **with m legs** (tuple; full text in extracted fulltext).
- **Conjecture 4.2 ([FS21], categorical local Langlands)**: "There is an equivalence D(Bun_{G,F}, Qℓ) ≅ IndCoh(LocSys_{x→Ǧ,F_x})."
- **Conjecture 4.3 (global Langlands)**: under the product equivalence, the objects f_!^Aut Qℓ and f_*^Gal ω "match, compatibly with the action of Hecke operators away from Z" (cf. Li–Huerta [LH26], Gaitsgory [Gai25]).
- Later results cited: Fargues–Fontaine curve (Def 4.1), Dieudonné–Manin (Thm 5.9), Anschütz–Le Bras (Thm 8.2), real Fargues–Fontaine curve = twistor-P1 (Def 9.2, Thm 9.5).

## 2. `lsernau/abc-lean` + `constantterm/gln` metadata

- `gh api repos/lsernau/abc-lean` → HTTP 200; description: "A Lean 4 proof of the ABC conjecture and several related conjectures" (id 1502543291, public, not a fork). README (fetched verbatim to `abc_lean_README.md`): "Research artifact. Not maintained... The proof is by Alpöge et al., with Claude. The simplification is by Luke Sernau, with Claude... proves them in one tree on Mathlib, from the axioms `propext`, `Classical.choice` and `Quot.sound` only." Lists theorem files incl. Riemann, Abc, Faltings, BombieriLang, LangVojta, ZilberPink, etc.
- `constantterm/gln` (created 2026-12-29T06:10:22Z, ~166 stars, 370 MB, default branch `main`; pinned commit `9924a353b78b2920c20fdf585ae0e302d6206451`).
- Root `README.md` at that commit is a single citation line: "12/25/66–12/25/26, anonymous, Langlands reciprocity, Ramanujan, Selberg, etc. for GL_n over number fields... may be found in [`Challenge.lean`](Challenge.lean). Eclectic fun, too: cusp forms as covers, and play with anabelian reciprocity."
- **No exposition PDF and no other Markdown files exist in the repo**: all 145,560 file paths enumerated via per-directory git-trees API contain zero `.pdf` and zero `.md` files (outside the root README). Top-level dirs: AbcConjecture, AbelianVarieties, AlgebraicGeometry, AnabelianGeometry, ArtinConjecture, AutomorphicForms, ForMathlib, Functoriality, GaussianModel, Motives, PCurvature, PadicHodgeTheory, Reciprocity, Results, ZilberPink (+ Challenge.lean, comparator.json, lake files).

## 3. Verbatim Lean statements (full raw snippets: `alpoge_shtukas_components.lean.txt`)

All from `raw/mit_gln_challenge.lean` (local concat of gln statements) and `constantterm/gln@9924a35` raw fetches.

**`Scaling.TheoremC`** (namespace `ShtukaTheory.Scaling`, def at challenge line 28577):
```lean
def TheoremC : Prop := ∀ (Ω : Type) [Finite Ω] [Nonempty Ω] (K : Level) (w : Weight) (C : AlgebraicPrime → W.Flag Ω) (p : ℕ),
  K.Sees w.d → K.Sees C → (∀ v, W.height (C v) = 0) → K.Good p → (∀ v, w.d v ≠ 0 → K.Good v.p ∧ v.p ≠ p) →
  ∀ ω, W.char ω = p → ∀ s > 0, ∀ σ,
    (W.red ω 0).flag (horizontal W w C (p * s) ((W.frob ω)⁻¹ * σ)) = (W.red ω 0).flag (horizontal W w C s σ)
```

**`LangTheoremOverIntegers`** (namespace `ShtukaTheory.Statement`, line 28702):
```lean
def LangTheoremOverIntegers [NoisesExist] (W : HeightedPlaceSystem) : Prop :=
  ∀ (I : Index) (R O Q : Type) [CommRing R] [Adic R] [Ring O] [Algebra R O] [AddCommGroup Q] [Module R Q]
    [Module.Free R Q] [Module.Finite R Q] (V : I → GalRep R O) (tr) (g : I → O →ₗ[R] Q) (ω : I → W.Place),
    Shtuka.Small V tr → GoodPlace W V ω → (∀ᶠ i in I.𝒰, Function.Surjective (g i)) →
    (∀ᶠ i in I.𝒰, ∀ z, g i z = 0 → Commute ((V i).ρ (W.frob (ω i))) z) → (W.fibre I ω 0).Closed (Z W V 1) g →
    (∀ T > 0, ∃ ν₀, ∀ n t ν, I.PowSize R n ν → ν₀ ≤ ν → t ≤ n → I.PowSize R t T →
      ∀ s : I → ℝ, (∀ i, 1 ≤ s i) → (∀ᶠ i in I.𝒰, s i ≤ W.char (ω i)) →
      (W.fibre I ω 0).partMod (Z W V s) g n t = (W.fibre I ω 0).partMod (Z W V 1) g n t) →
    ∃ (k : ℕ) (x : Fin k → I → O) (τ : Fin k → ℝ), ∀ T, (W.fibre I ω 0).Spans (Z W V 1) g x τ T
```

**`Positive.Motive`** (namespace `ShtukaTheory.Positive`, structure at line 28596) — fields: `O : Type`, `[Ring O]`, `[Algebra ℤ_[2] O]`, `V : GalRep ℤ_[2] O`, `tr : O →ₗ[ℤ_[2]] ℤ_[2]`, `small`, `character`, `d : O →ₗ[ℤ_[2]] O` with `d_d`/`d_mul`/`tr_d`, `scalar`, `frob` (V.ρ v.frob * d (V.ρ v.frob) = (v.p : O)^2), `traces` (bounded trace bound C·v.p). Full verbatim in snippets file.

**`m.IsPositive`** (line 28625):
```lean
def Motive.IsPositive (m : Motive) (W : HeightedPlaceSystem) : Prop :=
  ∀ (I : Index) (v : Spot) (x : I → m.O) (q : I → ℤ), m.Fixed W v x q → ∀ᶠ i in I.𝒰, 0 ≤ q i
```
(`Motive.Fixed`, line 28615, requires: prime, notMem, degOne, commute, a `vec` condition via `Shtuka.Z W ...`, `negligible`, and a `norm` congruence condition.)

**`NoisesExist`** (line 28377) and **`HeightedPlaceSystem`** (structure at line 27988, 58 lines of fields: ht_bot/ht_top/ht_submod/height_lowerSemicontinuous/ht_dense/ht_map/ht_inl/ht_chart, `law : MeasurePreserving ...`, `char_spec`, meet measurability/antitone/tendsto/neutral, `liouville`, `exact`, `exact_zero`, … `size_harderNarasimhan`) — verbatim in snippets file.

**Top-level conjunction** (`AbelianMotives.Shtukas`, line 37222):
```lean
def Shtukas : Prop := ∃ (_ : NoisesExist) (B : Base) (S : ModelOverPrimes.Sites B.zones.D) (W : HeightedPlaceSystem), Nonempty (W.In S) ∧
  Scaling.TheoremC W ∧ Statement.RepresentationHasShtuka W ∧ LangTheoremOverIntegers W ∧ ∀ m : Positive.Motive, m.IsPositive W
```

**`ShtukaCondition` usage in `constantterm/gln`:** defined at `Results/Clauses/Shtukas/Defs.lean:221-235` (namespace `MainClauses.ShtukasOverIntegers`; fields `dense`, `compact`, `left_const`, `strictMono`, `type_ne`, `modification` — verbatim in snippets file). Findings:
- GitHub code search (`gh api search/code?q=ShtukaCondition+repo:constantterm/gln`, also `user:constantterm`) returns **0 hits** — the search index has not yet ingested this repo (created ~7 h before fetch); the term demonstrably exists on `main` (1 occurrence in Defs.lean).
- Tree-based check instead: full path enumeration (145,560 files) shows shtuka-named files only under `GaussianModel/`, `Motives/`, `Results/Clauses/` (Defs/Shtuka.lean, Shtukas/Defs.lean, Shtukas/OverIntegers.lean).
- `ShtukaCondition` does **not** appear in: `Challenge.lean`, `Results/Clauses/Shtukas/OverIntegers.lean`, `Results/Clauses/Defs/Shtuka.lean`, any of the 9 `Motives/Shtukas/**` statement files checked, or the 37,779-line local `mit_gln_challenge.lean` concatenation.
- **Conclusion:** within everything fetched, `ShtukaCondition` appears only at its definition site; it is not referenced or proved anywhere else in `constantterm/gln` (no bridge to `ShtukaOf`/`RepresentationHasShtuka` found — consistent with the prior session's audit in `../SHTUKACONDITION_AND_SCHOLZE_MO_REPORT.md`).

## 4. Live MIT scoreboard (https://math.mit.edu/~drew/gln/, fetched 2026-12-29 ~13:26 UTC, HTTP 200)

Stamp verbatim: "Page last updated **2026-12-29 06:34 UTC**. **4 of 8 checks passed; 2 still running (comparator and Lean paranoid); 2 gave no verdict (the export is too large for con-ron). Nothing has been rejected.**"
- Page title: "Verification files for Lean proofs of Langlands reciprocity for GLn and related results"
- Also noted on page: at 29 Dec 06:18 UTC comparator's Lean-kernel run was using 105 GB RAM.
- **Unchanged since the 06:34 UTC snapshot** (and since the prior 13:15 UTC check): comparator and Lean paranoid still running; con-ron checks gave no verdict (export too large); nothing rejected.

## 5. Artifacts in this directory

`Jugendtraum.pdf`, `headers.txt`, `Jugendtraum_fulltext.txt` (69 pages, page-marked), `abc_lean_repo.json`, `abc_lean_README.md`, `gln_repo.json`, `gln_README.md`, `gln_tree.json`, `gln_allpaths.json` (145,560 paths), `Challenge.lean`, `shtuka_defs.lean` (+ `_main` copy), `OverIntegers.lean`, `cand/` (5 statement files), `shtukacondition_search.json`, `mit_gln_live.html`, `alpoge_shtukas_components.lean.txt`.

# VERDICT: SCHOLZE_JUGENDTRAUM_T0_EXTRACTED
