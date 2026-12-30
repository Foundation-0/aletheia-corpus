# ShtukaCondition + Scholze MO Dec 29 + MIT Scoreboard Report

Fetch date: 2026-12-29 ~13:15 UTC. All sources public, read-only. No repo cloning.
Repo commit fetched: `9924a353b78b2920c20fdf585ae0e302d6206451` (current `main` HEAD of `constantterm/gln`).
Raw Lean files saved in `shtuka_legs_door/raw_shtuka_src/` (10 files). MO excerpts in `shtuka_legs_door/scholze_mo_dec29_raw.txt`. MIT HTML in `shtuka_legs_door/fetched_mit/index_refresh.html`.

## 1. Verbatim Lean definitions

### 1a. `ShtukaCondition` — `Results/Clauses/Shtukas/Defs.lean:221-235` (namespace `MainClauses.ShtukasOverIntegers`)

```lean
structure ShtukaCondition {K : Type*} [Field K] [CharZero K] {n m : ℕ} (𝒯 : Subgroup PositiveReals)
    (T : PositiveReals → JetFiltration K n) (a : Fin m → PositiveReals) (l : Fin m → Multiset ℤ) : Prop where
  dense : Dense (𝒯 : Set PositiveReals)
  compact : ∃ x y : PositiveReals, ∀ μ, μ ∉ Set.Icc x y → T μ = 0
  left_const : ∀ μ, ∃ ν, ν < μ ∧ ∀ ξ ∈ Set.Ioc ν μ, T ξ = T μ
  strictMono : StrictMono a
  type_ne : ∀ i, l i ≠ Multiset.replicate n 0
  modification : ∃ ε : ℝ, 0 < ε ∧ ∀ t ∈ 𝒯, 1 < t.1 → t.1 < 1 + ε →
    (∀ μ, (∀ i, μ ∉ Set.Ioc (a i) (t * a i)) → T (μ / t) = T μ) ∧
      ∀ i, ∀ μ ∈ Set.Ioc (a i) (t * a i), (T (μ / t)).pos (T μ) = l i
```

### 1b. Jet filtration + `pos` (relative position) — same file

`JetFiltration` (line 14):
```lean
structure JetFiltration (K : Type*) [Field K] [CharZero K] (n : ℕ) where
  W : ℕ → Submodule K (Forms K n)
  antitone : Antitone W
  W_zero : W 0 = ⊤
  eventually_bot : ∃ N, ∀ j, N ≤ j → W j = ⊥
```
(`Forms K n := Module.Dual K (Fin n → K)`, line 13.)

Relative position machinery (lines 60-68):
```lean
def d (A B : JetFiltration K n) (i j : ℕ) : ℕ :=
  Module.finrank K (A.W i ⊓ B.W j : Submodule K (Forms K n))

def m (A B : JetFiltration K n) (i j : ℕ) : ℤ :=
  (d A B i j : ℤ) - d A B (i + 1) j - d A B i (j + 1) + d A B (i + 1) (j + 1)

def pos (A B : JetFiltration K n) : Multiset ℤ :=
  ∑ᶠ p : ℕ × ℕ, Multiset.replicate (m A B p.1 p.2).toNat ((p.2 : ℤ) - (p.1 : ℤ))
```
Also: `reesLattice` (line 56, the Rees-lattice construction ⨅ over jets) and `c` (line 49, total finrank).

### 1c. `ShtukaOf` + `RepresentationHasShtuka` — `Motives/AbelianVarieties/Shtukas/Statement/RepresentationHasShtuka.lean:30-56` (namespace `ShtukaTheory.Statement`)

```lean
structure ShtukaOf (θ : ℝ) (tr : Spanned ρ →ₗ[ℤ_[ℓ]] ℤ_[ℓ]) (Z : ℝ → W.Boxes ℤ_[ℓ] (Spanned ρ)) (I : Index)
    (s : I → ℝ) : Prop where
  low : W.LowLattice (Z ∘ s) s
  scale (m : I → ℝ) (n t : I → ℕ) : I.HasSize m 0 → I.Modulus n → t ≤ n →
    (W.generic I).Same (fun i => Z (m i * s i) (n i) (t i)) fun i => Z (s i) (n i) (t i)
  value (ω F) (Δ : I → ℝ) : FrobAt W ρ ω F → (W.fibre I ω Δ).IsLattice (Z ∘ s)
  frobenius (ω F) (j : I → ℕ) : FrobAt W ρ ω F → ... (Bdd conditions under Frobenius conjugation)
  short : AtPrimes W ρ I fun a ω F => (W.fibre I ω s).Vec (Z ∘ s) (fun i => matrixOf ρ (F i)) (θ * a)
  unique (Y : I → W.Boxes ℤ_[ℓ] (Spanned ρ)) : ...
  algebra : AtPrimes W ρ I fun _ ω _ => ... (Vec multiplicativity + trace duality)

def RepresentationHasShtuka : Prop := ∀ (ℓ : ℕ) [Fact ℓ.Prime] (K : Type) ... (ρ : Representation ...),
  IsNumberFieldGaloisRepresentation ρ → ρ.IsSemisimpleRepresentation → 0 ≤ θ →
  (∀ᶠ u : Place K in cofinite, ∀ σ, IsFrobeniusAt u σ → SmallTrace (ρ σ) (C * (ResidueFieldSize u : ℝ) ^ θ)) →
  ∃ (tr : Spanned ρ →ₗ[ℤ_[ℓ]] ℤ_[ℓ]) (Z : ℝ → W.Boxes ℤ_[ℓ] (Spanned ρ)), ... ∧
    ∀ (I : Index) (s : I → ℝ), (∀ i, 0 < s i) → ShtukaOf W ρ θ tr Z I s
```

### 1d. Bridge between the two layers

- Top-level conjunction: `Motives/AbelianVarieties/ClassicalResults/Assembly/MainTheorems/Shtukas.lean`:
  ```lean
  def Shtukas : Prop := ∃ (_ : NoisesExist) (B : Base) (S : ModelOverPrimes.Sites B.zones.D) (W : HeightedPlaceSystem), Nonempty (W.In S) ∧
    Scaling.TheoremC W ∧ Statement.RepresentationHasShtuka W ∧ LangTheoremOverIntegers W ∧ ∀ m : Positive.Motive, m.IsPositive W
  ```
  and `theorem shtukas : Shtukas := ...` (proof assembled from `base_exists`, `Shtuka.theoremD`, `Lang.theoremE`, `Positive.isPositive_of`).
- **Honest finding:** no lemma directly linking `ShtukaCondition` (Results/Clauses layer, `MainClauses.ShtukasOverIntegers`) to `ShtukaOf`/`RepresentationHasShtuka` (Motives layer, `ShtukaTheory.Statement`) exists in the 10 fetched files. `ShtukaCondition` is defined at Defs.lean:221 and not referenced elsewhere in the fetched sources; the two definitions live in different namespaces and import layers. The only bridge is the top-level `AbelianMotives.Shtukas` conjunction above, which requires `Statement.RepresentationHasShtuka W` but never mentions `ShtukaCondition`.

## 2. Scholze Dec 29, 2026 MathOverflow update (verbatim)

Source: MO question 518553 "Would a shtuka over Spec Z prove effective results in number theory?", **answer 519575 by Peter Scholze**, created 2026-12-10T20:49:20Z, **last edited 2026-12-29T10:05:20Z**.
URL: https://mathoverflow.net/questions/518553/would-a-shtuka-over-spec-z-prove-effective-results-in-number-theory/519575
Fetched via official StackExchange API 2.3 (public, no bypass). Full verbatim text in `scholze_mo_dec29_raw.txt`.

**[Edit (29.12.26)] — verbatim:**
> "The announced definition of shtukas seems to be in this GitHub repository [https://github.com/constantterm/gln], which also proves global Langlands among many other things. Independently, a preliminary version of my lecture notes is here [https://people.mpim-bonn.mpg.de/scholze/Jugendtraum.pdf]. The relation, if any, remains unclear to me."

Earlier edits in the same answer (verbatim):
- **[Edit (12.12.26)]:** "OpenAI has uploaded several papers including abc, Vojta, and many other things. As far as I can see there is no mention of 'shtukas', and their method is completely unrelated to my work." (link: github.com/openai/math history.md)
- **[Edit (14.12.26)]:** "The Lean announced by Alpöge has been made public. Alpöge told me that the definition of shtukas is not in there." (link: math.mit.edu/~drew/alpoge-anon-claude/)
- **[Edit (19.12.26, by Timothy Chow)]:** "Cleaned-up version of the Lean, posted by Luke Sernau." (link: github.com/lsernau/abc-lean)

Scholze's disclaimer (verbatim, opening of answer): "I have no knowledge of the mathematical content behind Alpöge's claims (I don't even know, at this point, that the claimed proofs and definitions in fact exist). Also, critically, I think the 'key definition' mentioned by Alpöge may be different from the definition of shtukas."

Community audit findings: no open/closed issues on `constantterm/gln` (issues list empty via API). The only public audit is the MIT scoreboard (below) plus Scholze's own edits noting the relation between the Lean and his theory "remains unclear".

## 3. Live MIT verification scoreboard — https://math.mit.edu/~drew/gln/

Fetched live 2026-12-29 ~13:15 UTC (HTTP 200). Stamp verbatim:
> "Page last updated 2026-12-29 06:34 UTC. 4 of 8 checks passed; 2 still running (comparator and Lean paranoid); 2 gave no verdict (the export is too large for con-ron). Nothing has been rejected."

**Unchanged from the 06:34 UTC snapshot** — comparator and Lean paranoid still running (at 06:18 UTC they were using 105 GB / 131 GB RAM, started 28 Dec 19:22 UTC).

Status of all 8 checks (from the page's checks table):

| # | Check | Status |
|---|-------|--------|
| 1 | challenge export | pass — exit 0, 28 Dec 19:19 UTC |
| 2 | comparator (Lean v4.36.0) | **running** |
| 3 | con-leche --compare (v4.37.0-rc2) | pass — exit 0, 28 Dec 19:29 UTC |
| 4 | con-ron --compare (v4.37.0-rc2) | no verdict — export too large for con-ron, exit 2, 28 Dec 19:29 UTC |
| 5 | Lean paranoid (v4.36.0) | **running** |
| 6 | nanoda (v4.36.0) | pass — exit 0, 28 Dec 21:01 UTC |
| 7 | con-leche (v4.37.0-rc2) | pass — exit 0, 28 Dec 19:29 UTC |
| 8 | con-ron (v4.37.0-rc2) | no verdict — export too large for con-ron, exit 2, 28 Dec 19:29 UTC |

Context from page: export is 99.7 GB / 1,714,615,667 lines; con-ron accepted first 69% of declarations then hit its arena capacity limit (a checker size limit, not a rejection). Challenge: 3,858 theorems, sha256-checked. "Nothing has been rejected."

# VERDICT: SHTUKACONDITION_AND_SCHOLZE_FETCHED
