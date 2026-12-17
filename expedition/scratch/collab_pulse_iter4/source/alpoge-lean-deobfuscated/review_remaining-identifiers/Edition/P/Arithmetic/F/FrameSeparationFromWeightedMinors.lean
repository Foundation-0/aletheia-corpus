/- Reading edition
Factors the absolute value of a logarithmic determinant into a minor and coordinate ratios
to derive frame separation from weighted minor selection.
-/

import P.Arithmetic.P.ParametrizationFrameBoundReductions

noncomputable section
namespace ArithmeticCore.WeightedCopyFamily.parametrizationPoles
open Finset V V.CenteredGaussianCombinations MaximalMinorSelection MinorFactorization

namespace SeparationFromWeightedSelection

variable (S : System)

open Classical in
theorem abs_log_deriv_det_eq_minor_mul_prod {F : Type} [Field F] (abv : AbsoluteValue F ℝ) (Λ : Set (S.σ ⊕ S.ν)) (x : S.σ ⊕ S.ν → F)
    (v : S.σ → S.σ ⊕ S.ν → F) (I J : S.σ → S.σ ⊕ S.ν) :
    abv (weightedMinor Λ x v I J) =
      abv (minorDet S v I) * ∏ t, if I t ∈ Λ then abv (x (J t)) / abv (x (I t)) else 1 := by
  rw [weightedMinor, minorDet, map_mul, map_prod]
  congr 1
  refine prod_congr rfl fun t _ => ?_
  split_ifs <;> simp [map_div₀]

end SeparationFromWeightedSelection

open SeparationFromWeightedSelection in
theorem separation_of_weighted_selection : SeparationFromWeightedSelection := by
  intro hW S Λ lead hl F _ x v h hN hΛ abv κ hKappa hκ
  classical
  have hbl : ∀ B, ∃ b : S.σ ⊕ S.ν, (∃ s, S.β (.inl s) = B) →
      S.β b = B ∧ ∀ l, S.β l = B → abv (x l) ≤ abv (x b) := by
    intro B
    by_cases hB : ∃ s, S.β (.inl s) = B
    · obtain ⟨s, hs⟩ := hB
      obtain ⟨b, hb, hmax⟩ := exists_max_image (univ.filter fun l => S.β l = B) (fun l => abv (x l))
        ⟨.inl s, by simp [hs]⟩
      exact ⟨b, fun _ => ⟨(mem_filter.mp hb).2, fun l hl' => hmax l (by simp [hl'])⟩⟩
    · exact ⟨.inl (lead B), fun h' => absurd h' hB⟩
  choose shiftedVertexProduct hbl using hbl
  have hb : ∀ s, S.β (shiftedVertexProduct (S.β (.inl s))) = S.β (.inl s) := fun s => (hbl _ ⟨s, rfl⟩).1
  have hmax : ∀ s l, S.β l = S.β (.inl s) → abv (x l) ≤ abv (x (shiftedVertexProduct (S.β (.inl s)))) :=
    fun s => (hbl _ ⟨s, rfl⟩).2
  have hxb : ∀ s, x (shiftedVertexProduct (S.β (.inl s))) ≠ 0 := fun s h0 => by
    have h1 := hmax s (.inl (lead (S.β (.inl s)))) (hl s)
    rw [hN.2 s, map_one, h0, map_zero] at h1
    linarith
  obtain ⟨I, hI, hlead, hBound⟩ := hW S Λ F x v h hΛ lead abv κ hKappa hκ shiftedVertexProduct hb hmax hxb
  have hPos : ∀ t l, S.β l = S.β (.inl t) → 0 < lossWeight S Λ abv x shiftedVertexProduct l := by
    intro t l hlt
    unfold lossWeight
    split_ifs with hlMem
    · exact abv.pos (hΛ l hlMem)
    · rw [hlt]
      exact abv.pos (hxb t)
  have hPerm : ∀ K : S.σ → S.σ ⊕ S.ν, (∀ t, S.β (K t) = S.β (.inl t)) →
      0 < ∏ t, lossWeight S Λ abv x shiftedVertexProduct (K t) := fun K hK => prod_pos fun t _ => hPos t (K t) (hK t)
  have hDetOne : minorDet S v Sum.inl = 1 := by
    rw [minorDet]
    convert Matrix.det_one (n := S.σ) (R := F)
    ext s t
    simp [h.2.2.1, Matrix.one_apply]
  have hI0 : minorDet S v I ≠ 0 := by
    intro h0
    have h1 := hBound Sum.inl fun _ => rfl
    rw [hDetOne, h0, map_one, map_zero, one_mul, mul_zero, zero_mul] at h1
    exact absurd h1 (not_le.mpr (hPerm I hI))
  refine ⟨shiftedVertexProduct, I, hI, hb, fun t => hmax t (I t) (hI t), hxb, fun s => ?_, fun c hc0 hu => ?_⟩
  · apply le_antisymm
    · exact le_ciSup (f := fun l : {l // S.β l = S.β (.inl s)} => abv (x l)) (Finite.bddAbove_range _)
        ⟨shiftedVertexProduct (S.β (.inl s)), hb s⟩
    · exact Real.iSup_le (fun l => hmax s l.1 l.2) (abv.nonneg _)
  have hfac : minorDet S v I = (∏ s, x (shiftedVertexProduct (S.β (.inl s)))) * (∏ t, S.frameRatio2 lead x (shiftedVertexProduct, I, c) t) *
      S.frameLogJacobian lead x v (shiftedVertexProduct, I, c) := minor_eq_coord_prod_mul_log_jacobian S h hl hN (shiftedVertexProduct, I, c) hI hlead hxb hu
  refine ⟨fun hZero => hI0 (by rw [hfac, hZero, mul_zero]), fun I' J' hI' hJ' => ?_⟩
  have hBetaI : ∀ t, S.β (I' t) = S.β (.inl t) := fun t => congrFun hI' t
  have hBetaJ : ∀ t, S.β (J' t) = S.β (.inl t) := fun t => congrFun hJ' t
  have hP0 : 0 ≤ ∏ s, abv (x (shiftedVertexProduct (S.β (.inl s)))) := prod_nonneg fun s _ => abv.nonneg _
  have hB : (∏ t, if I' t ∈ Λ then abv (x (J' t)) / abv (x (I' t)) else 1) ≤
      ∏ t, abv (x (shiftedVertexProduct (S.β (.inl t)))) / lossWeight S Λ abv x shiftedVertexProduct (I' t) := by
    refine prod_le_prod₀ (fun t _ => ?_) (fun t _ => ?_)
    · split_ifs <;> positivity
    · unfold lossWeight
      split_ifs with h1
      · gcongr
        exact hmax t (J' t) (hBetaJ t)
      · rw [hBetaI t, div_self (abv.pos (hxb t)).ne']
  have hProdEq : (∏ t : S.GridBoundary lead, abv (S.frameRatio2 lead x (shiftedVertexProduct, I, c) t)) *
      ∏ t, abv (x (shiftedVertexProduct (S.β (.inl t)))) / lossWeight S Λ abv x shiftedVertexProduct (I t) =
      ∏ t : S.GridBoundary lead, if I t.1 ∈ Λ then 1 else abv (S.frameRatio2 lead x (shiftedVertexProduct, I, c) t) := by
    rw [← Fintype.prod_subtype_mul_prod_subtype (fun t => lead (S.β (.inl t)) ≠ t),
      prod_eq_one (s := univ) (f := fun t : {t // ¬lead (S.β (.inl t)) ≠ t} => _) fun t _ => ?_, mul_one,
      ← prod_mul_distrib]
    · refine prod_congr rfl fun t _ => ?_
      unfold lossWeight
      by_cases hInLambda : I t.1 ∈ Λ
      · have hct : c t.1 = 0 := hc0 t hInLambda
        have hxI : x (I t.1) ≠ 0 := hΛ _ hInLambda
        simp only [hInLambda, ite_true, System.frameRatio2, hct, Fin.val_zero, Nat.cast_zero, add_zero, map_div₀]
        field_simp [(abv.pos hxI).ne', (abv.pos (hxb t.1)).ne']
      · simp only [hInLambda, ite_false, hI t.1, div_self (abv.pos (hxb t.1)).ne', mul_one]
    · have ht : lead (S.β (.inl t.1)) = t.1 := not_not.mp t.2
      unfold lossWeight
      rw [hlead t.1 ht, hb t.1]
      split_ifs <;> exact div_self (abv.pos (hxb t.1)).ne'
  have hC := hBound I' hBetaI
  calc abv (weightedMinor Λ x v I' J')
      = abv (minorDet S v I') * ∏ t, if I' t ∈ Λ then abv (x (J' t)) / abv (x (I' t)) else 1 :=
        abs_log_deriv_det_eq_minor_mul_prod S abv Λ x v I' J'
    _ ≤ abv (minorDet S v I') * ∏ t, abv (x (shiftedVertexProduct (S.β (.inl t)))) / lossWeight S Λ abv x shiftedVertexProduct (I' t) :=
        mul_le_mul_of_nonneg_left hB (abv.nonneg _)
    _ = abv (minorDet S v I') * (∏ t, abv (x (shiftedVertexProduct (S.β (.inl t))))) / ∏ t, lossWeight S Λ abv x shiftedVertexProduct (I' t) := by
        rw [prod_div_distrib, mul_div_assoc]
    _ ≤ κ ^ Fintype.card S.σ * abv (minorDet S v I) * (∏ t, abv (x (shiftedVertexProduct (S.β (.inl t))))) /
          ∏ t, lossWeight S Λ abv x shiftedVertexProduct (I t) := by
        rw [div_le_div_iff₀ (hPerm I' hBetaI) (hPerm I hI)]
        calc abv (minorDet S v I') * (∏ t, abv (x (shiftedVertexProduct (S.β (.inl t))))) * ∏ t, lossWeight S Λ abv x shiftedVertexProduct (I t)
            = (abv (minorDet S v I') * ∏ t, lossWeight S Λ abv x shiftedVertexProduct (I t)) * ∏ t, abv (x (shiftedVertexProduct (S.β (.inl t)))) := by
              ring
          _ ≤ (κ ^ Fintype.card S.σ * abv (minorDet S v I) * ∏ t, lossWeight S Λ abv x shiftedVertexProduct (I' t)) *
                ∏ t, abv (x (shiftedVertexProduct (S.β (.inl t)))) := mul_le_mul_of_nonneg_right hC hP0
          _ = _ := by ring
    _ = κ ^ Fintype.card S.σ * ((∏ s, abv (x (shiftedVertexProduct (S.β (.inl s))))) *
          ((∏ t : S.GridBoundary lead, abv (S.frameRatio2 lead x (shiftedVertexProduct, I, c) t)) *
            ∏ t, abv (x (shiftedVertexProduct (S.β (.inl t)))) / lossWeight S Λ abv x shiftedVertexProduct (I t)) *
          abv (S.frameLogJacobian lead x v (shiftedVertexProduct, I, c))) := by
        rw [hfac, map_mul, map_mul, map_prod, map_prod, prod_div_distrib]
        ring
    _ = _ := by rw [hProdEq]

end ArithmeticCore.WeightedCopyFamily.parametrizationPoles
