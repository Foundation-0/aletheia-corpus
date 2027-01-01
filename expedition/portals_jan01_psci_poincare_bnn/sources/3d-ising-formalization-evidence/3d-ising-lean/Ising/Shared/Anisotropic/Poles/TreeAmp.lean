import Ising.Shared.Strips.Bonds.BondAmp
import Ising.Shared.Strips.Slices.StripDefs

/-!
# Tree amplitudes of sets of sites, and anchored sets

`treeAmp ζ S = Σ_J a_J(ζ)` is the sum of the creation amplitudes of all all-odd spanning trees of
`S` (they consist of bonds between sites of `S`, so the sum does not depend on an ambient box).

* The sum of all coefficients of the polar polynomial `stripResidue Ω (bonds Ω) r ζ` of a
  strip is `Σ_{S ⊆ Ω, |S| = 2r} (treeAmp ζ S)²` (`sum_coeff_stripResidue_bonds`).
* Inclusion–exclusion (L7): the mixed difference over the cross-sections
  `(N + 1 - ε₀) × (N + 1 - ε₁)` of a sum over the `k`-subsets is the sum over the *anchored*
  `k`-subsets of the `(N + 1) × (N + 1)` cross-section, those that meet both far faces
  (`sum_mixedDifference_powersetCard`).
* `treeAmp` is invariant under translations, and a planar set with an all-odd spanning tree has
  an anchored translate.
-/

open Finset

namespace Ising3D

/-! ### The tree amplitude of a set of sites -/

open Classical in
/-- `A_S(ζ) = Σ_J a_J(ζ)`: the sum of the values at `ζ` of the creation amplitudes of the all-odd
spanning trees `J` of `S` (sets of bonds between sites of `S`). -/
noncomputable def treeAmp (ζ : ℂ) (S : Finset Site) : ℂ :=
  ∑ J ∈ (bonds S).powerset.filter (fun J ↦ IsOddSpanTree J S), ratEval ζ (bondAmp J)

/-- An all-odd spanning tree of `S` consists of bonds between sites of `S`. -/
theorem subset_bonds_of_isOddSpanTree {J : Finset Bond} {S : Finset Site}
    (h : IsOddSpanTree J S) : J ⊆ bonds S :=
  subset_bonds_iff.mpr fun _ hx ↦ (sitesOf_eq_of_isOddSpanTree h) ▸ hx

open Classical in
/-- The trees do not see the box: for `S ⊆ Ω`, the sum of the amplitudes of the all-odd spanning
trees of `S` inside `bonds Ω` is `treeAmp ζ S`. -/
theorem sum_filter_isOddSpanTree_bonds {Ω S : Finset Site} (hS : S ⊆ Ω) (z : ℂ) :
    ∑ J ∈ (bonds Ω).powerset.filter (fun J ↦ IsOddSpanTree J S), ratEval z (bondAmp J) =
      treeAmp z S := by
  rw [treeAmp]
  refine Finset.sum_congr ?_ fun _ _ ↦ rfl
  ext J
  simp only [Finset.mem_filter, Finset.mem_powerset]
  constructor
  · rintro ⟨-, hJ⟩
    exact ⟨subset_bonds_of_isOddSpanTree hJ, hJ⟩
  · rintro ⟨-, hJ⟩
    exact ⟨subset_bonds_iff.mpr fun _ hx ↦ hS ((sitesOf_eq_of_isOddSpanTree hJ) ▸ hx), hJ⟩

/-- If `J` is the only all-odd spanning tree of `S`, then `treeAmp ζ S = a_J(ζ)`. -/
theorem treeAmp_eq_of_unique (ζ : ℂ) {J : Finset Bond} {S : Finset Site}
    (hJ : IsOddSpanTree J S) (huniq : ∀ J' ⊆ bonds S, IsOddSpanTree J' S → J' = J) :
    treeAmp ζ S = ratEval ζ (bondAmp J) := by
  classical
  rw [treeAmp, Finset.sum_eq_single J]
  · intro J' hJ' hne
    rw [Finset.mem_filter, Finset.mem_powerset] at hJ'
    exact absurd (huniq J' hJ'.1 hJ'.2) hne
  · intro h
    refine absurd ?_ h
    rw [Finset.mem_filter, Finset.mem_powerset]
    exact ⟨subset_bonds_of_isOddSpanTree hJ, hJ⟩

/-! ### The sum of the coefficients of the polar polynomial -/

open Classical in
/-- The sum of all coefficients of `stripResidue Ω 𝔅 r z` (a polynomial in the variables of
`𝔅`, homogeneous of degree `4r - 2`): evaluating `Σ_S (Σ_J a_J w^J)²` at `w = 1` gives
`Σ_{S ⊆ Ω, |S| = 2r} (Σ_J a_J(z))²`, the inner sum over the all-odd spanning trees of `S` inside
`𝔅`. -/
theorem sum_coeff_stripResidue (Ω : Finset Site) (𝔅 : Finset Bond) (r : ℕ) (z : ℂ) {d : ℕ}
    (hd : d + 2 = 4 * r) :
    ∑ μ ∈ 𝔅.finsuppAntidiag d, (stripResidue Ω 𝔅 r z).coeff μ =
      ∑ S ∈ Ω.powersetCard (2 * r),
        (∑ J ∈ 𝔅.powerset.filter (fun J ↦ IsOddSpanTree J S), ratEval z (bondAmp J)) ^ 2 := by
  rw [stripResidue]
  simp only [MvPolynomial.coeff_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun S hS ↦ ?_
  rw [Finset.mem_powersetCard] at hS
  rw [treeResidue, sq, sq, Finset.sum_mul_sum, Finset.sum_mul_sum]
  simp only [MvPolynomial.monomial_mul_monomial, MvPolynomial.coeff_sum,
    MvPolynomial.coeff_monomial]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun J hJ ↦ ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun J' hJ' ↦ ?_
  rw [Finset.sum_ite_eq]
  rw [Finset.mem_filter, Finset.mem_powerset] at hJ hJ'
  have hsupp : (bondExp J + bondExp J').support ⊆ 𝔅 :=
    Finsupp.support_add.trans (Finset.union_subset ((support_bondExp J).trans_subset hJ.1)
      ((support_bondExp J').trans_subset hJ'.1))
  have hmem : bondExp J + bondExp J' ∈ 𝔅.finsuppAntidiag d := by
    refine Finset.mem_finsuppAntidiag.2 ⟨?_, hsupp⟩
    rw [← Finset.sum_subset hsupp fun i _ hi ↦ Finsupp.notMem_support_iff.mp hi,
      ← Finsupp.degree_apply, map_add, degree_bondExp, degree_bondExp]
    have h1 := hJ.2.2.1
    have h2 := hJ'.2.2.1
    omega
  simp only [hmem, ↓reduceIte]

/-- The sum of all coefficients of the polar polynomial of the strip with cross-section `Ω` and
all bonds of `Ω`: `Σ_{S ⊆ Ω, |S| = 2r} (treeAmp z S)²`. -/
theorem sum_coeff_stripResidue_bonds (Ω : Finset Site) (r : ℕ) (z : ℂ) {d : ℕ}
    (hd : d + 2 = 4 * r) :
    ∑ μ ∈ (bonds Ω).finsuppAntidiag d, (stripResidue Ω (bonds Ω) r z).coeff μ =
      ∑ S ∈ Ω.powersetCard (2 * r), treeAmp z S ^ 2 := by
  rw [sum_coeff_stripResidue Ω (bonds Ω) r z hd]
  refine Finset.sum_congr rfl fun S hS ↦ ?_
  rw [sum_filter_isOddSpanTree_bonds (Finset.mem_powersetCard.mp hS).1]

/-! ### Anchored sets and inclusion–exclusion -/

/-- The anchored `k`-subsets of the `(N + 1) × (N + 1)` cross-section: those that meet the two
far faces `x 1 = N` and `x 2 = N`. Every translation class of planar sets of extent `≤ N` in both
directions has exactly one anchored representative. -/
def anchoredSets (N k : ℕ) : Finset (Finset Site) :=
  ((crossSection (N + 1) (N + 1)).powersetCard k).filter
    fun S ↦ (∃ x ∈ S, x 1 = (N : ℤ)) ∧ (∃ x ∈ S, x 2 = (N : ℤ))

/-- Membership in `anchoredSets`. -/
theorem mem_anchoredSets {N k : ℕ} {S : Finset Site} :
    S ∈ anchoredSets N k ↔ S ⊆ crossSection (N + 1) (N + 1) ∧ S.card = k ∧
      (∃ x ∈ S, x 1 = (N : ℤ)) ∧ (∃ x ∈ S, x 2 = (N : ℤ)) := by
  rw [anchoredSets, Finset.mem_filter, Finset.mem_powersetCard, and_assoc]

/-- A site lies in the cross-section `(N + 1 - ε₀) × (N + 1 - ε₁)`, `ε₀, ε₁ ≤ 1`, iff it lies in
the `(N + 1) × (N + 1)` cross-section and avoids the far faces that are cut off. -/
theorem mem_crossSection_sub_iff {N ε₀ ε₁ : ℕ} (h₀ : ε₀ ≤ 1) (h₁ : ε₁ ≤ 1) {x : Site} :
    x ∈ crossSection (N + 1 - ε₀) (N + 1 - ε₁) ↔ x ∈ crossSection (N + 1) (N + 1) ∧
      (ε₀ = 1 → x 1 ≠ (N : ℤ)) ∧ (ε₁ = 1 → x 2 ≠ (N : ℤ)) := by
  rw [crossSection, crossSection, mem_box_three_iff, mem_box_three_iff]
  omega

/-- **Inclusion–exclusion (L7).** For a function `φ` of finite sets of sites, the mixed
difference over the four cross-sections `(N + 1 - ε₀) × (N + 1 - ε₁)` of the sums of `φ` over
the `k`-subsets is the sum of `φ` over the anchored `k`-subsets. -/
theorem sum_mixedDifference_powersetCard {M : Type*} [CommRing M] (N k : ℕ)
    (φ : Finset Site → M) :
    ∑ ε₀ ∈ Finset.range 2, ∑ ε₁ ∈ Finset.range 2, (-1 : M) ^ (ε₀ + ε₁) *
        ∑ S ∈ (crossSection (N + 1 - ε₀) (N + 1 - ε₁)).powersetCard k, φ S =
      ∑ S ∈ anchoredSets N k, φ S := by
  classical
  have hL : ∀ ε₀ ∈ Finset.range 2, ∀ ε₁ ∈ Finset.range 2,
      ∑ S ∈ (crossSection (N + 1 - ε₀) (N + 1 - ε₁)).powersetCard k, φ S =
        ∑ S ∈ (crossSection (N + 1) (N + 1)).powersetCard k,
          if (ε₀ = 1 → ¬ ∃ x ∈ S, x 1 = (N : ℤ)) ∧ (ε₁ = 1 → ¬ ∃ x ∈ S, x 2 = (N : ℤ))
          then φ S else 0 := by
    intro ε₀ h₀ ε₁ h₁
    rw [Finset.mem_range] at h₀ h₁
    have hm := fun x ↦ mem_crossSection_sub_iff (N := N) (x := x) (by omega : ε₀ ≤ 1)
      (by omega : ε₁ ≤ 1)
    rw [← Finset.sum_filter]
    refine Finset.sum_congr ?_ fun _ _ ↦ rfl
    ext S
    simp only [Finset.mem_filter, Finset.mem_powersetCard]
    constructor
    · rintro ⟨hS, hk⟩
      exact ⟨⟨fun x hx ↦ ((hm x).1 (hS hx)).1, hk⟩,
        fun he ⟨x, hx, hx1⟩ ↦ ((hm x).1 (hS hx)).2.1 he hx1,
        fun he ⟨x, hx, hx2⟩ ↦ ((hm x).1 (hS hx)).2.2 he hx2⟩
    · rintro ⟨⟨hS, hk⟩, hA, hC⟩
      exact ⟨fun x hx ↦ (hm x).2
        ⟨hS hx, fun he h ↦ hA he ⟨x, hx, h⟩, fun he h ↦ hC he ⟨x, hx, h⟩⟩, hk⟩
  rw [Finset.sum_congr rfl fun ε₀ h₀ ↦ Finset.sum_congr rfl fun ε₁ h₁ ↦ by rw [hL ε₀ h₀ ε₁ h₁]]
  simp only [Finset.mul_sum]
  rw [Finset.sum_congr rfl fun ε₀ _ ↦ Finset.sum_comm, Finset.sum_comm, anchoredSets,
    Finset.sum_filter]
  refine Finset.sum_congr rfl fun S _ ↦ ?_
  simp only [Finset.sum_range_succ, Finset.sum_range_zero]
  by_cases hA : ∃ x ∈ S, x 1 = (N : ℤ) <;> by_cases hC : ∃ x ∈ S, x 2 = (N : ℤ) <;>
    simp [hA, hC]

/-! ### Translations -/

/-- Chain sums are invariant under relabelling by an injective map. -/
theorem chainSum_image {α β K : Type*} [DecidableEq α] [DecidableEq β] [CommSemiring K]
    {e : α → β} (he : Function.Injective e) (G : Finset β → K) (F : Finset α) :
    chainSum G (F.image e) = chainSum (fun F' ↦ G (F'.image e)) F := by
  induction F using Finset.strongInduction with
  | H F ih =>
    by_cases h0 : F = ∅
    · rw [h0, Finset.image_empty, chainSum_empty, chainSum_empty]
    · have h0' : F.image e ≠ ∅ := fun h ↦ h0 (Finset.image_eq_empty.mp h)
      have hss : (F.image e).ssubsets = F.ssubsets.image (Finset.image e) := by
        rw [Finset.ssubsets, Finset.ssubsets, Finset.powerset_image,
          Finset.image_erase (Finset.image_injective he)]
      rw [chainSum_of_ne_empty G h0', chainSum_of_ne_empty _ h0, hss,
        Finset.sum_image fun A _ B _ h ↦ Finset.image_injective he h]
      refine Finset.sum_congr rfl fun F' hF' ↦ ?_
      rw [ih F' (Finset.mem_ssubsets.mp hF')]
      simp only [Finset.image_eq_empty]

/-- The gain of a translated bond set. -/
theorem bondGain_shift (a : Site) (F : Finset Bond) : bondGain (shift a F) = bondGain F := by
  rw [bondGain, bondGain, oddSites_shift,
    Finset.card_image_of_injective _ (add_left_injective a)]

/-- The creation amplitude is translation invariant. -/
theorem bondAmp_shift (a : Site) (J : Finset Bond) : bondAmp (shift a J) = bondAmp J := by
  rw [bondAmp, bondAmp, shift, chainSum_image (shiftBond_injective a)]
  exact chainSum_congr fun F _ _ ↦ bondGain_shift a F

/-- Translates of all-odd spanning trees are all-odd spanning trees. -/
theorem isOddSpanTree_shift (a : Site) {J : Finset Bond} {S : Finset Site}
    (h : IsOddSpanTree J S) : IsOddSpanTree (shift a J) (S.image (· + a)) := by
  obtain ⟨hc, hcard, hodd⟩ := h
  refine ⟨?_, ?_, ?_⟩
  · have key : ∀ x y : Site, (bondGraph J).Reachable x y →
        (bondGraph (shift a J)).Reachable (x + a) (y + a) := by
      intro x y hxy
      refine mem_of_reachable_of_adj_closed
        (T := {z | (bondGraph (shift a J)).Reachable (x + a) (z + a)}) hxy
        (SimpleGraph.Reachable.refl _) ?_
      intro u v hu huv
      refine SimpleGraph.Reachable.trans hu (SimpleGraph.Adj.reachable ?_)
      obtain ⟨b, hb, hb'⟩ := (bondGraph_adj_iff J u v).1 huv
      refine (bondGraph_adj_iff _ _ _).2 ⟨(b.1 + a, b.2), Finset.mem_image_of_mem _ hb, ?_⟩
      rcases hb' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact Or.inl ⟨rfl, add_right_comm _ _ _⟩
      · exact Or.inr ⟨rfl, add_right_comm _ _ _⟩
    rintro _ hx' _ hy'
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hx'
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hy'
    exact key x y (hc x hx y hy)
  · rw [shift, Finset.card_image_of_injective _ (shiftBond_injective a),
      Finset.card_image_of_injective _ (add_left_injective a), hcard]
  · rw [oddSites_shift, hodd]

/-- The tree amplitude is translation invariant. -/
theorem treeAmp_image_add (ζ : ℂ) (S : Finset Site) (a : Site) :
    treeAmp ζ (S.image (· + a)) = treeAmp ζ S := by
  classical
  have hS : (S.image (· + a)).image (· + -a) = S := by
    rw [Finset.image_image]
    simp [Function.comp_def]
  rw [treeAmp, treeAmp]
  symm
  refine Finset.sum_nbij' (shift a) (shift (-a)) (fun J hJ ↦ ?_) (fun J hJ ↦ ?_) (fun J _ ↦ ?_)
    (fun J _ ↦ ?_) (fun J _ ↦ ?_)
  · rw [Finset.mem_filter, Finset.mem_powerset] at hJ ⊢
    have h := isOddSpanTree_shift a hJ.2
    exact ⟨subset_bonds_of_isOddSpanTree h, h⟩
  · rw [Finset.mem_filter, Finset.mem_powerset] at hJ ⊢
    have h := isOddSpanTree_shift (-a) hJ.2
    rw [hS] at h
    exact ⟨subset_bonds_of_isOddSpanTree h, h⟩
  · rw [shift_shift, add_neg_cancel, shift_zero]
  · rw [shift_shift, neg_add_cancel, shift_zero]
  · rw [bondAmp_shift]

/-- Slab argument for paths: if `y` is reachable from `x` through the bonds of `J` and
`x d ≤ c < y d`, then `J` has a bond in direction `d` with base point at level `c`. -/
theorem exists_bond_level_of_reachable {J : Finset Bond} {x y : Site}
    (h : (bondGraph J).Reachable x y) (d : Fin 3) {c : ℤ} (hxc : x d ≤ c) (hcy : c < y d) :
    ∃ b ∈ J, b.2 = d ∧ b.1 d = c := by
  by_contra hno
  push Not at hno
  have hy : y ∈ {z : Site | z d ≤ c} := by
    refine mem_of_reachable_of_adj_closed h hxc ?_
    intro u v hu huv
    obtain ⟨b, hb, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ := (bondGraph_adj_iff J u v).1 huv
    · have hu' : b.1 d ≤ c := hu
      show (b.1 + unitVec b.2) d ≤ c
      rw [add_unitVec_apply]
      split_ifs with he
      · have := hno b hb he
        omega
      · omega
    · have hu' : (b.1 + unitVec b.2) d ≤ c := hu
      show b.1 d ≤ c
      rw [add_unitVec_apply] at hu'
      split_ifs at hu' <;> omega
  exact absurd hy (not_le.mpr hcy)

/-- The `d`-coordinates of two sites joined through the bonds of `J` differ by at most
`|J|`. -/
theorem sub_le_card_of_reachable {J : Finset Bond} {x y : Site}
    (h : (bondGraph J).Reachable x y) (d : Fin 3) : y d - x d ≤ J.card := by
  have hsub : Finset.Ico (x d) (y d) ⊆ J.image fun b ↦ b.1 d := by
    intro c hc
    rw [Finset.mem_Ico] at hc
    obtain ⟨b, hb, -, hbc⟩ := exists_bond_level_of_reachable h d hc.1 hc.2
    exact Finset.mem_image.mpr ⟨b, hb, hbc⟩
  have h₁ := (Finset.card_le_card hsub).trans Finset.card_image_le
  rw [Int.card_Ico] at h₁
  omega

/-- A set of sites in the plane `x 0 = 0` that has an all-odd spanning tree has extent at most
`|S| - 1` in both transverse directions; if `|S| ≤ N + 1` it has a translate that is anchored in
the `(N + 1) × (N + 1)` cross-section. -/
theorem exists_image_add_mem_anchoredSets {J : Finset Bond} {S : Finset Site} {N : ℕ}
    (hJ : IsOddSpanTree J S) (hplane : ∀ x ∈ S, x 0 = 0) (hN : S.card ≤ N + 1) :
    ∃ a : Site, S.image (· + a) ∈ anchoredSets N S.card := by
  obtain ⟨hc, hcard, -⟩ := hJ
  have hne : S.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨p, hp, hpmax⟩ := Finset.exists_max_image S (fun x : Site ↦ x 1) hne
  obtain ⟨q, hq, hqmax⟩ := Finset.exists_max_image S (fun x : Site ↦ x 2) hne
  have hext : ∀ d : Fin 3, ∀ x ∈ S, ∀ y ∈ S, y d - x d ≤ (N : ℤ) := by
    intro d x hx y hy
    have := sub_le_card_of_reachable (hc x hx y hy) d
    omega
  refine ⟨![0, (N : ℤ) - p 1, (N : ℤ) - q 2], ?_⟩
  rw [mem_anchoredSets]
  refine ⟨?_, Finset.card_image_of_injective _ (add_left_injective _),
    ⟨_, Finset.mem_image_of_mem _ hp, ?_⟩, ⟨_, Finset.mem_image_of_mem _ hq, ?_⟩⟩
  · intro z hz
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hz
    rw [crossSection, mem_box_three_iff]
    have h0 := hplane x hx
    have h1 := hpmax x hx
    have h2 := hqmax x hx
    have h3 := hext 1 x hx p hp
    have h4 := hext 2 x hx q hq
    simp only [Pi.add_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.tail_cons, Matrix.head_cons]
    omega
  · simp
  · simp

end Ising3D
