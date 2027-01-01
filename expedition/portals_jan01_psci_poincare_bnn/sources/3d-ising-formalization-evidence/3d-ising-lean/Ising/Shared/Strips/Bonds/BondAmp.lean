import Ising.Shared.Strips.Bonds.BondTrees
import Ising.Shared.Analysis.PowerSeries.RegAt

/-!
# Chain sums and the creation amplitude of a tree

`chainSum G F` is the sum over the chains `∅ = F₀ ⊂ F₁ ⊂ ⋯ ⊂ F_p = F` of finite sets of the
products `∏_{0 < i < p} G F_i` (the weight `G` is only evaluated at the intermediate sets).
The creation amplitude of a bond set `J` is `a_J = bondAmp J = chainSum bondGain J` with
`bondGain F = g(|∂F| / 2)`, `g(m) = q^m / (1 - q^m)`.

For an all-odd spanning tree `J` of a set `S` of `2r` sites the intermediate sets have
`0 < |∂F| / 2 < r`, so `a_J` is regular at every primitive `r`-th root of unity `ζ`, and
`a_J(ζ)` is the chain sum of the complex weights `ζ^m / (1 - ζ^m)`.

`treeResidue 𝔅 z S = Σ_J a_J(z) w^J` (over the all-odd spanning trees `J ⊆ 𝔅` of `S`) and
`stripResidue Ω 𝔅 r z = Σ_{S ⊆ Ω, |S| = 2r} (treeResidue 𝔅 z S)²` are the polynomials of the
strip normal form.
-/

open Finset

namespace Ising3D

/-! ### Chain sums -/

/-- The sum over the chains `∅ = F₀ ⊂ F₁ ⊂ ⋯ ⊂ F_p = F` of `∏_{0 < i < p} G F_i`, defined by
recursion on the last step: `chainSum G ∅ = 1` and, for `F ≠ ∅`,
`chainSum G F = Σ_{F' ⊂ F} chainSum G F' * G̃ F'` with `G̃ ∅ = 1` and `G̃ F' = G F'` otherwise. -/
noncomputable def chainSum {α K : Type*} [DecidableEq α] [CommSemiring K] (G : Finset α → K)
    (F : Finset α) : K :=
  if F = ∅ then 1
  else ∑ F' ∈ F.ssubsets.attach, chainSum G F'.1 * if F'.1 = ∅ then 1 else G F'.1
termination_by F.card
decreasing_by exact Finset.card_lt_card (Finset.mem_ssubsets.mp F'.2)

/-- The chain sum of the empty set is `1` (the chain of length `0`). -/
theorem chainSum_empty {α K : Type*} [DecidableEq α] [CommSemiring K] (G : Finset α → K) :
    chainSum G ∅ = 1 := by
  rw [chainSum]
  simp

/-- The recursion of the chain sum on the last step of the chain. -/
theorem chainSum_of_ne_empty {α K : Type*} [DecidableEq α] [CommSemiring K]
    (G : Finset α → K) {F : Finset α} (hF : F ≠ ∅) :
    chainSum G F = ∑ F' ∈ F.ssubsets, chainSum G F' * if F' = ∅ then 1 else G F' := by
  rw [chainSum]
  simp only [hF, ↓reduceIte]
  exact Finset.sum_attach F.ssubsets fun F' ↦ chainSum G F' * if F' = ∅ then 1 else G F'

/-- The chain sum of `F` only depends on the weights of the non-empty proper subsets of `F`. -/
theorem chainSum_congr {α K : Type*} [DecidableEq α] [CommSemiring K] {G G' : Finset α → K}
    {F : Finset α} (h : ∀ F', F' ⊂ F → F' ≠ ∅ → G F' = G' F') :
    chainSum G F = chainSum G' F := by
  have key : ∀ F', F' ⊆ F → chainSum G F' = chainSum G' F' := by
    intro F'
    induction F' using Finset.strongInduction with
    | H F' ih =>
      intro hF'
      by_cases h0 : F' = ∅
      · rw [h0, chainSum_empty, chainSum_empty]
      · rw [chainSum_of_ne_empty G h0, chainSum_of_ne_empty G' h0]
        refine Finset.sum_congr rfl fun F'' hF'' ↦ ?_
        have hs := Finset.mem_ssubsets.mp hF''
        rw [ih F'' hs (hs.subset.trans hF')]
        by_cases h1 : F'' = ∅
        · simp only [h1, ↓reduceIte]
        · simp only [h1, ↓reduceIte, h F'' (hs.trans_subset hF') h1]
  exact key F Finset.Subset.rfl

/-- Chain sums commute with ring homomorphisms. -/
theorem map_chainSum {α K L : Type*} [DecidableEq α] [CommSemiring K] [CommSemiring L]
    (φ : K →+* L) (G : Finset α → K) (F : Finset α) :
    φ (chainSum G F) = chainSum (fun F' ↦ φ (G F')) F := by
  induction F using Finset.strongInduction with
  | H F ih =>
    by_cases h0 : F = ∅
    · rw [h0, chainSum_empty, chainSum_empty, map_one]
    · rw [chainSum_of_ne_empty G h0, chainSum_of_ne_empty _ h0, map_sum]
      refine Finset.sum_congr rfl fun F' hF' ↦ ?_
      rw [map_mul, ih F' (Finset.mem_ssubsets.mp hF')]
      by_cases h1 : F' = ∅
      · simp only [h1, ↓reduceIte, map_one]
      · simp only [h1, ↓reduceIte]

/-! ### The creation amplitude -/

/-- The gain `g(|∂F| / 2)`, `g(m) = q^m / (1 - q^m)`, of an intermediate bond set `F`. -/
noncomputable def bondGain (F : Finset Bond) : RatFunc ℚ :=
  RatFunc.X ^ ((oddSites F).card / 2) / (1 - RatFunc.X ^ ((oddSites F).card / 2))

/-- The creation amplitude `a_J ∈ ℚ(q)` of a bond set `J`: the sum over the chains
`∅ = F₀ ⊂ F₁ ⊂ ⋯ ⊂ F_p = J` of `∏_{0 < i < p} g(|∂F_i| / 2)`. -/
noncomputable def bondAmp (J : Finset Bond) : RatFunc ℚ := chainSum bondGain J

/-- The complex gain `ζ^m / (1 - ζ^m)`, `m = |∂F| / 2`: the value of `bondGain F` at `ζ` when
`ζ^m ≠ 1`. -/
noncomputable def bondGainAt (ζ : ℂ) (F : Finset Bond) : ℂ :=
  ζ ^ ((oddSites F).card / 2) / (1 - ζ ^ ((oddSites F).card / 2))

/-- The gain `g(m)` is regular at a primitive `r`-th root of unity when `r ∤ m`, with value
`ζ^m / (1 - ζ^m)`. -/
theorem bondGain_mem_regAt {ζ : ℂ} {r : ℕ} (hζ : IsPrimitiveRoot ζ r) {F : Finset Bond}
    (hF : ¬ r ∣ (oddSites F).card / 2) :
    bondGain F ∈ regAt ζ ∧ ratEval ζ (bondGain F) = bondGainAt ζ F := by
  have hne := ratEval_one_sub_X_pow_ne_zero hζ hF
  have hX : (RatFunc.X : RatFunc ℚ) ^ ((oddSites F).card / 2) ∈ regAt ζ :=
    Subring.pow_mem _ (X_mem_regAt ζ) _
  refine ⟨div_mem_regAt_of_ne_zero hX hne, ?_⟩
  rw [bondGain, ratEval_div hX hne, ratEval_pow (X_mem_regAt ζ), ratEval_X,
    ratEval_one_sub_X_pow, bondGainAt]

/-- Regularity and value of the creation amplitude of an all-odd spanning tree `J` of a set of
`2r` sites at a primitive `r`-th root of unity `ζ`: `a_J` is the image of a chain sum in the
subring `regAt ζ`, and evaluation at `ζ` is a ring homomorphism on that subring. -/
theorem bondAmp_mem_regAt_and_ratEval {ζ : ℂ} {r : ℕ} (hζ : IsPrimitiveRoot ζ r)
    {J : Finset Bond} {S : Finset Site} (hJ : IsOddSpanTree J S) (hS : S.card = 2 * r) :
    bondAmp J ∈ regAt ζ ∧ ratEval ζ (bondAmp J) = chainSum (bondGainAt ζ) J := by
  have hnd : ∀ F', F' ⊂ J → F' ≠ ∅ → ¬ r ∣ (oddSites F').card / 2 := by
    intro F' hF' hne hdvd
    have h := card_oddSites_half_of_isOddSpanTree hJ hF' hne
    rw [hS] at h
    have := Nat.le_of_dvd h.1 hdvd
    omega
  let G₀ : Finset Bond → regAt ζ := fun F' ↦
    if h : r ∣ (oddSites F').card / 2 then 0 else ⟨bondGain F', (bondGain_mem_regAt hζ h).1⟩
  have h1 : bondAmp J = (regAt ζ).subtype (chainSum G₀ J) := by
    rw [map_chainSum, bondAmp]
    refine chainSum_congr fun F' hF' hne ↦ ?_
    simp [G₀, hnd F' hF' hne]
  have h2 : ratEval ζ (bondAmp J) = regEval ζ (chainSum G₀ J) := by
    rw [h1]
    rfl
  refine ⟨h1 ▸ (chainSum G₀ J).2, ?_⟩
  rw [h2, map_chainSum]
  refine chainSum_congr fun F' hF' hne ↦ ?_
  simp [G₀, hnd F' hF' hne, regEval_apply, (bondGain_mem_regAt hζ (hnd F' hF' hne)).2]

/-- The creation amplitude of an all-odd spanning tree of a set of `2r` sites is regular at
every primitive `r`-th root of unity. -/
theorem bondAmp_mem_regAt {ζ : ℂ} {r : ℕ} (hζ : IsPrimitiveRoot ζ r) {J : Finset Bond}
    {S : Finset Site} (hJ : IsOddSpanTree J S) (hS : S.card = 2 * r) :
    bondAmp J ∈ regAt ζ :=
  (bondAmp_mem_regAt_and_ratEval hζ hJ hS).1

/-- The value at a primitive `r`-th root of unity `ζ` of the creation amplitude of an all-odd
spanning tree of a set of `2r` sites is the chain sum of the complex gains
`ζ^m / (1 - ζ^m)`. -/
theorem ratEval_bondAmp {ζ : ℂ} {r : ℕ} (hζ : IsPrimitiveRoot ζ r) {J : Finset Bond}
    {S : Finset Site} (hJ : IsOddSpanTree J S) (hS : S.card = 2 * r) :
    ratEval ζ (bondAmp J) = chainSum (bondGainAt ζ) J :=
  (bondAmp_mem_regAt_and_ratEval hζ hJ hS).2

/-! ### The polynomials of the strip normal form -/

open Classical in
/-- `Σ_J a_J(z) w^J` over the all-odd spanning trees `J ⊆ 𝔅` of `S`. -/
noncomputable def treeResidue (𝔅 : Finset Bond) (z : ℂ) (S : Finset Site) :
    MvPolynomial Bond ℂ :=
  ∑ J ∈ 𝔅.powerset.filter (fun J ↦ IsOddSpanTree J S),
    MvPolynomial.monomial (bondExp J) (ratEval z (bondAmp J))

/-- `Σ_{S ⊆ Ω, |S| = 2r} (Σ_J a_J(z) w^J)²`: the polar coefficient of `log λ` at degree
`4r - 2`. -/
noncomputable def stripResidue (Ω : Finset Site) (𝔅 : Finset Bond) (r : ℕ) (z : ℂ) :
    MvPolynomial Bond ℂ :=
  ∑ S ∈ Ω.powersetCard (2 * r), treeResidue 𝔅 z S ^ 2

/-- The coefficients of `treeResidue`: at the multilinear monomial of an all-odd spanning tree
`J ⊆ 𝔅` of `S` the coefficient is `a_J(z)`. -/
theorem coeff_treeResidue_bondExp (𝔅 : Finset Bond) (z : ℂ) (S : Finset Site)
    {J : Finset Bond} (hJ : J ⊆ 𝔅) (hJS : IsOddSpanTree J S) :
    (treeResidue 𝔅 z S).coeff (bondExp J) = ratEval z (bondAmp J) := by
  classical
  rw [treeResidue, MvPolynomial.coeff_sum]
  simp only [MvPolynomial.coeff_monomial, bondExp_injective.eq_iff]
  rw [Finset.sum_ite_eq']
  simp only [Finset.mem_filter, Finset.mem_powerset, hJ, hJS, and_self, ↓reduceIte]

/-- The coefficients of `treeResidue` vanish away from the multilinear monomials of the
all-odd spanning trees of `S` inside `𝔅`. -/
theorem coeff_treeResidue_eq_zero (𝔅 : Finset Bond) (z : ℂ) (S : Finset Site)
    {μ : Bond →₀ ℕ} (h : ∀ J ⊆ 𝔅, IsOddSpanTree J S → bondExp J ≠ μ) :
    (treeResidue 𝔅 z S).coeff μ = 0 := by
  classical
  rw [treeResidue, MvPolynomial.coeff_sum]
  refine Finset.sum_eq_zero fun J hJ ↦ ?_
  rw [Finset.mem_filter, Finset.mem_powerset] at hJ
  rw [MvPolynomial.coeff_monomial]
  simp only [h J hJ.1 hJ.2, ↓reduceIte]

/-- `treeResidue 𝔅 z S` is homogeneous of degree `|S| - 1`: its coefficients vanish at the
other degrees. -/
theorem coeff_treeResidue_eq_zero_of_degree_ne (𝔅 : Finset Bond) (z : ℂ) (S : Finset Site)
    {μ : Bond →₀ ℕ} (h : μ.degree + 1 ≠ S.card) : (treeResidue 𝔅 z S).coeff μ = 0 := by
  refine coeff_treeResidue_eq_zero 𝔅 z S fun J _ hJS hμ ↦ h ?_
  rw [← hμ, degree_bondExp]
  exact hJS.2.1

end Ising3D
