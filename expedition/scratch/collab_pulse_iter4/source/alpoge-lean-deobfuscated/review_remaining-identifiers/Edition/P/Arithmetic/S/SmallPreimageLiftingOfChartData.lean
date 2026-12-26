/- Reading edition
Defines when a set has small preimages under a ring map relative to a size function, and
shows that polynomial and chart branch data then lift with iterated size bounds.
-/

module
public import P.Arithmetic.G.GrowthBoundsForCoefficientSets
public import P.Arithmetic.W.WeightedBasisCombinatorialBounds
public import P.Arithmetic.T.TrivialCoefficientSizeAndDegreeBounds

@[expose] public section

noncomputable section

open ArithmeticCore.V.Vojta Polynomial
open scoped Polynomial.Bivariate

namespace ArithmeticCore.FrobeniusProjectiveFiltration

variable {R S : Type} [CommRing R] [CommRing S]

def RingSize2.HasSmallLifts (ν : RingSize2 R) (ρ : R →+* S) (Z : Set S) : Prop := ∀ z ∈ Z, ∃ r, ν.size r ≤ 1 ∧ ρ r = z

private theorem exists_lift_poly_size_le (ν : RingSize2 R) (ρ : R →+* S) {q : S[X]} {c : ℕ}
    (h : ∀ k, ∃ r, ν.size r ≤ c ∧ ρ r = q.coeff k) :
    ∃ q₀ : R[X], q₀.map ρ = q ∧ ν.doubleCoverPoly.size q₀ ≤ q.natDegree + c := by
  choose r hr hρ using h
  refine ⟨∑ k ∈ Finset.range (q.natDegree + 1), monomial k (r k), ?_, ?_⟩
  · rw [Polynomial.map_sum]
    simp only [map_monomial, hρ]
    exact (q.as_sum_range' _ (Nat.lt_succ_self _)).symm
  · refine ν.polySize_le_degree_add_coeff ?_ fun k => ?_
    · refine natDegree_sum_le_of_forall_le _ _ fun k hk => ?_
      exact (natDegree_monomial_le _).trans (Nat.lt_succ_iff.1 (Finset.mem_range.1 hk))
    · simp only [finsetSum_coeff, coeff_monomial, Finset.sum_ite_eq', Finset.mem_range]
      split_ifs
      · exact hr k
      · rw [ν.size_zero]
        exact Nat.zero_le _

namespace RingSize2.HasSmallLifts

variable {ν : RingSize2 R} {ρ : R →+* S} {Z W : Set S}

theorem mono (h : ν.HasSmallLifts ρ Z) (hW : W ⊆ Z) : ν.HasSmallLifts ρ W :=
  fun z hz => h z (hW hz)

variable {G : ℕ → ℕ} (hG : Good G) {i b : ℕ}
include hG

theorem exists_preimage_size_le_iterate (h : ν.HasSmallLifts ρ Z) {z : S} (hz : z ∈ Z) : ∃ r, ρ r = z ∧ ν.size r ≤ G^[i + 5] b := by
  obtain ⟨r, hr, e⟩ := h z hz
  exact ⟨r, e, hr.trans (hG.one_le_bound3 (i := i + 4))⟩

theorem exists_poly_lift_size_le_iterate {q : S[X]} (h : ν.HasSmallLifts ρ (coeffRange q)) (hq : (trivialSize S).doubleCoverPoly.size q ≤ G^[i] b) :
    ∃ q₀ : R[X], q₀.map ρ = q ∧ ν.doubleCoverPoly.size q₀ ≤ G^[i + 5] b := by
  obtain ⟨q₀, e, hs⟩ := exists_lift_poly_size_le ν ρ fun k => h _ (Set.mem_range_self k)
  rw [trivialSize_poly_eq_natDegree] at hq
  exact ⟨q₀, e, hs.trans (hG.up (hG.add_one_le_iterate_succ hq) (by omega))⟩

theorem exists_renaming_transport {q : S[X][Y]} (h : ν.HasSmallLifts ρ (bivariateCoeffSet q)) (hq : (trivialSize S).bivariatePolySize.size q ≤ G^[i] b) :
    ∃ q₀ : R[X][Y], q₀.map (mapRingHom ρ) = q ∧ ν.bivariatePolySize.size q₀ ≤ G^[i + 5] b := by
  have hc : ∀ j, ∃ p : R[X], ν.doubleCoverPoly.size p ≤ G^[i + 2] b ∧ mapRingHom ρ p = q.coeff j := by
    intro j
    obtain ⟨p, e, hp⟩ := exists_lift_poly_size_le ν ρ (q := q.coeff j) fun k => h _ ⟨(k, j), rfl⟩
    refine ⟨p, hp.trans ?_, by rw [coe_mapRingHom, e]⟩
    have h₁ := (trivialSize S).doubleCoverPoly.size_coeff_le_iterate hG hq j
    rw [trivialSize_poly_eq_natDegree] at h₁
    exact hG.add_one_le_iterate_succ h₁
  obtain ⟨q₀, e, hs⟩ := exists_lift_poly_size_le ν.doubleCoverPoly (mapRingHom ρ) hc
  refine ⟨q₀, e, hs.trans ?_⟩
  have h₂ : q.natDegree ≤ G^[i] b := (trivialSize S).doubleCoverPoly.natDegree_le2 hG hq
  exact hG.up (hG.val_add_le (hG.up h₂ (by omega)) le_rfl) (by omega)

end RingSize2.HasSmallLifts

variable {G : ℕ → ℕ} (hG : Good G) {i b : ℕ} {s : WeightedBasisSetup}
include hG

theorem ChartBranchData.PolynomialSizeBound.exists_small_lifting_set {t : ChartBranchData s S} (ht : t.PolynomialSizeBound (trivialSize S) (G^[i] b))
    (hs : s.PolynomialSizeBound (G^[i] b)) : ∃ Z : Set S, Z.encard ≤ (G^[i + 30] b : ℕ) ∧
      ∀ (R : Type) [CommRing R] (ν : RingSize2 R) (ρ : R →+* S), ν.HasSmallLifts ρ Z →
        ∃ t₀ : ChartBranchData s R, t₀.filtrationRingMap ρ = t ∧ t₀.PolynomialSizeBound ν (G^[i + 5] b) := by
  refine ⟨Set.range t.core ∪ Set.range t.branch ∪
      Set.range (fun p : Σ k : PluricanonicalIndex s.σ.g, Fin (weightSpaceDimension s.σ.g k.1) × BivariateCoeffIndex (k.1 * s.σ.chartDegree2 ^ 2) =>
        t.left p.1 p.2.1 p.2.2) ∪ {t.U, t.invU, t.q, t.scale33} ∪
      ⋃ η, bivariateCoeffSet (t.numer3 η) ∪ coeffRange (t.denom η) ∪ coeffRange (t.numerator4 η), ?_, ?_⟩
  · have hA := hG.encard_range_le_iterate (hs.model.card_core_index_le_iterate hG) t.core
    have hB := hG.encard_range_le_iterate (hG.up (hs.branch.card_branch_index_le_iterate hG) (by omega : i + 3 ≤ i + 16)) t.branch
    have hg := hs.model.genus2
    have hp := hs.model.plane_degree_le_iterate hG
    have hL : Nat.card (Σ k : PluricanonicalIndex s.σ.g, Fin (weightSpaceDimension s.σ.g k.1) × BivariateCoeffIndex (k.1 * s.σ.chartDegree2 ^ 2)) ≤
        G^[i + 16] b := by
      refine hG.up (hG.natCard_sigma_le_iterate (hG.up (card_weight_range_le_iterate hG hg) (by omega : i + 6 ≤ i + 10)) fun k => ?_)
        (by omega)
      have hk := index_le_iterate2 hG hg k
      have hd : k.1 * s.σ.chartDegree2 ^ 2 ≤ G^[i + 6] b :=
        hG.val_prod_le_add (hG.up hk (by omega))
          (hG.twice_pow_le (hG.up hp (by omega)) (show 2 ≤ G^[i + 4] b from hG.le_iterate_add_two_of_le_thousand2 (by norm_num)))
      exact hG.card_prod_le_iterate_succ (hG.natCard_fin_le_iterate (hG.up (weightSpaceDimension_le_iterate hG (i := i + 5) (hG.up hg (by omega)) hk)
        (by omega))) (hG.up (hG.card_bivariate_coeff_index_le hd) (by omega))
    have hC := hG.encard_range_le_iterate hL fun p => t.left p.1 p.2.1 p.2.2
    have hD : ({t.U, t.invU, t.q, t.scale33} : Set S).encard ≤ (G^[i + 4] b : ℕ) :=
      hG.encard_insert_le_iterate _ (hG.encard_insert_le_iterate _ (hG.encard_insert_le_iterate _ (hG.encard_singleton_le_iterate (i := i) _)))
    have hE : (⋃ η, bivariateCoeffSet (t.numer3 η) ∪ coeffRange (t.denom η) ∪ coeffRange (t.numerator4 η)).encard ≤
        (G^[i + 8] b : ℕ) := by
      refine hG.encard_i_union_le_iterate (hG.up (hs.card_line_index_le_iterate hG) (by omega)) fun η => ?_
      refine hG.encard_union_le_iterate (hG.encard_union_le_iterate ((trivialSize S).encard_bivariateCoeffSet_le_iterate hG (ht.numer3 η))
        (hG.encard_le_iterate_mono ((trivialSize S).encard_coeffs_le_iterate hG (ht.denom η)) (by omega))) ?_
      exact hG.encard_le_iterate_mono ((trivialSize S).encard_coeffs_le_iterate hG (ht.numerator4 η)) (by omega)
    have h₁ := hG.encard_union_le_iterate hA hB
    have h₂ := hG.encard_union_le_iterate h₁ (hG.encard_le_iterate_mono hC (by omega))
    have h₃ := hG.encard_union_le_iterate h₂ (hG.encard_le_iterate_mono hD (by omega))
    exact hG.encard_le_iterate_mono (hG.encard_union_le_iterate h₃ (hG.encard_le_iterate_mono hE (by omega))) (by omega)
  intro R _ ν ρ hρ
  choose core hCore18 hCoordZero4 using fun l => hρ (t.core l) (Or.inl (Or.inl (Or.inl (Or.inl ⟨l, rfl⟩))))
  choose branch hBranch9 hCoordFirst using fun l => hρ (t.branch l) (Or.inl (Or.inl (Or.inl (Or.inr ⟨l, rfl⟩))))
  choose left hleft hCoordSecond using fun k a c => hρ (t.left k a c) (Or.inl (Or.inl (Or.inr ⟨⟨k, a, c⟩, rfl⟩)))
  obtain ⟨U, hU, hUSpec⟩ := hρ t.U (Or.inl (Or.inr (Or.inl rfl)))
  obtain ⟨invU, hUinv, hFirstCoord4⟩ := hρ t.invU (Or.inl (Or.inr (Or.inr (Or.inl rfl))))
  obtain ⟨q, hq, eq⟩ := hρ t.q (Or.inl (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
  obtain ⟨scale33, hRhoSpec, hSecondCoord2⟩ := hρ t.scale33 (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr rfl)))))
  choose cof hCoordThird hKappaBound using fun η =>
    (hρ.mono fun x hx => Or.inr (Set.mem_iUnion.2 ⟨η, Or.inl (Or.inl hx)⟩)).exists_renaming_transport hG (ht.numer3 η)
  choose den hCoordLast hden using fun η =>
    (hρ.mono fun x hx => Or.inr (Set.mem_iUnion.2 ⟨η, Or.inl (Or.inr hx)⟩)).exists_poly_lift_size_le_iterate hG (ht.denom η)
  choose output hCoordFourth hwit using fun η =>
    (hρ.mono fun x hx => Or.inr (Set.mem_iUnion.2 ⟨η, Or.inr hx⟩)).exists_poly_lift_size_le_iterate hG (ht.numerator4 η)
  have h₁ : 1 ≤ G^[i + 5] b := hG.one_le_bound3 (i := i + 4)
  refine ⟨⟨core, branch, left, U, invU, q, scale33, cof, den, output, t.degree12⟩, ?_, ?_⟩
  · simp only [ChartBranchData.filtrationRingMap, hCoordZero4, hCoordFirst, hCoordSecond, hUSpec, hFirstCoord4, eq, hSecondCoord2, hCoordThird, hCoordLast, hCoordFourth]
  · exact ⟨fun l => (hCore18 l).trans h₁, fun l => (hBranch9 l).trans h₁, fun k a c => (hleft k a c).trans h₁,
      hU.trans h₁, hUinv.trans h₁, hq.trans h₁, hRhoSpec.trans h₁, hKappaBound, hden, hwit,
      fun η => hG.up (ht.degree12 η) (by omega)⟩

end ArithmeticCore.FrobeniusProjectiveFiltration
