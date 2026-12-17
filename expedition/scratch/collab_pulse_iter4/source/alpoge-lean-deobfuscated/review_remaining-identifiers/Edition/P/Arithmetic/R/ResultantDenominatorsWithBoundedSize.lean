/- Reading edition
Shows resultants against plane equations stay nonzero after specialization, constructs
size-bounded Bezout certificates with nonvanishing denominators, and produces
monic-coefficient companions in height-controlled rings.
-/

module
public import P.Arithmetic.S.SizeBoundsForResultantsAndCharpolys
public import P.Arithmetic.H.HeightControlledPolynomialDescent
import all P.Arithmetic.H.HeightControlledPolynomialDescent

@[expose] public section

noncomputable section

open NumberField Polynomial
open ArithmeticCore.V.Vojta
open scoped Polynomial.Bivariate

namespace ArithmeticCore.FrobeniusProjectiveFiltration

private theorem resultant_map_ne_zero {R : Type} [CommRing R] {k K : Type} [Field k] [Field K]
    [Algebra k K] (φ : R →+* k) {x y : K} {n : ℕ} {E : R[X][Y]} (hE : MonicOfDegree n E)
    (hxy : IsPlaneModel x y (E.map (mapRingHom φ))) (Q : R[X][Y])
    (hQ : aevalAeval x y (Q.map (mapRingHom φ)) ≠ 0) :
    (resultant E Q n Q.natDegree).map φ ≠ 0 := by
  have := hxy.finite_dimensional
  have hnorm := hxy.aeval_resultant_eq_norm (Q.map (mapRingHom φ)) natDegree_map_le
  rw [(hE.map _).natDegree_eq3, resultant_map_map, coe_mapRingHom] at hnorm
  intro h0
  rw [h0, map_zero, eq_comm, Algebra.norm_eq_zero_iff] at hnorm
  exact hQ hnorm

theorem RingSize2.exists_coordinate_denominator2 {R : Type} [CommRing R] (ν : RingSize2 R) {G : ℕ → ℕ} (hG : Good G) {i b n m : ℕ}
    (hn : 0 < n) (hm : 0 < m) {E Q : R[X][Y]} (hE : MonicOfDegree n E) {π : R[X]} (hπ : MonicOfDegree m π) {c ρ ρ' : R}
    (hρ : ρ * ρ' = 1) (hn' : n ≤ G^[i] b) (hm' : m ≤ G^[i] b) (hESize2 : ν.bivariatePolySize.size E ≤ G^[i] b)
    (hQ : ν.bivariatePolySize.size Q ≤ G^[i] b) (hπ' : ν.doubleCoverPoly.size π ≤ G^[i] b) (hc : ν.size c ≤ G^[i] b)
    (hRhoSize3 : ν.size ρ ≤ G^[i] b) (hRhoInvSize : ν.size ρ' ≤ G^[i] b) :
    ∃ (U : R[X][Y]) (D : R[X]), ν.bivariatePolySize.size U ≤ G^[i + 50] b ∧ ν.doubleCoverPoly.size D ≤ G^[i + 50] b ∧
      E ∣ U * Q - C (D.comp (C ρ' * (π - C c))) ∧
      ∀ (k K : Type) [Field k] [Field K] [Algebra k K] (φ : R →+* k) (x y : K),
        IsPlaneModel x y (E.map (mapRingHom φ)) → aevalAeval x y (Q.map (mapRingHom φ)) ≠ 0 → D.map φ ≠ 0 := by
  have hNatDegreeLe : Q.natDegree ≤ G^[i] b := ν.doubleCoverPoly.natDegree_le2 hG hQ
  obtain ⟨u, v, -, -, huv, -, hCoeffBound2⟩ :=
    ν.doubleCoverPoly.exists_bezout_size_le hG hESize2 hQ hn' hNatDegreeLe hE.2 le_rfl (Or.inl hn.ne')
  set r := resultant E Q n Q.natDegree
  have hr : ν.doubleCoverPoly.size r ≤ G^[i + 5] b := ν.doubleCoverPoly.resultant_size_le2 hG hESize2 hQ hn' hNatDegreeLe
  set shiftedPoly : R[X][X] := π.map C - C (C ρ * X + C c)
  have hDegLe : shiftedPoly.natDegree ≤ m :=
    (natDegree_sub_le_of_le (natDegree_map_le.trans hπ.2) (natDegree_C _).le).trans (max_le le_rfl (Nat.zero_le _))
  have hLinSizeLe : ν.doubleCoverPoly.size (C ρ * X + C c) ≤ G^[i + 3] b :=
    ν.doubleCoverPoly.val_add_le hG (ν.doubleCoverPoly.val_prod_le_add hG (hG.up (ν.polySize_C_le_iterate hG hRhoSize3) (by omega)) (ν.polySize_X_le_iterate hG))
      (hG.up (ν.polySize_C_le_iterate hG hc) (by omega))
  have hHeightSize : ν.bivariatePolySize.size shiftedPoly ≤ G^[i + 5] b :=
    hG.up (ν.bivariatePolySize.scheme_sub_le_sum_pair hG (hG.up (ν.bivariateSize_map_C_le hG hπ') (by omega)) (ν.doubleCoverPoly.polySize_C_le_iterate hG hLinSizeLe)) (by omega)
  have hMapSizeLe : ν.bivariatePolySize.size (r.map C) ≤ G^[i + 5] b := ν.bivariateSize_map_C_le hG hr
  have hrd : r.natDegree ≤ G^[i + 5] b := ν.natDegree_le2 hG hr
  have hMLe : m ≤ G^[i + 5] b := hG.up hm' (by omega)
  obtain ⟨a', b', -, -, hab, -, hb'⟩ :=
    ν.doubleCoverPoly.exists_bezout_size_le hG hHeightSize hMapSizeLe hMLe hrd hDegLe natDegree_map_le (Or.inl hm.ne')
  have hD : ν.doubleCoverPoly.size (resultant shiftedPoly (r.map C) m r.natDegree) ≤ G^[i + 10] b :=
    ν.doubleCoverPoly.resultant_size_le2 hG hHeightSize hMapSizeLe hMLe hrd
  set w : R[X] := C ρ' * (π - C c)
  have hw : ν.doubleCoverPoly.size w ≤ G^[i + 2] b :=
    ν.doubleCoverPoly.val_prod_le_add hG (hG.up (ν.polySize_C_le_iterate hG hRhoInvSize) (by omega)) (ν.doubleCoverPoly.scheme_sub_le_sum_pair hG hπ' (ν.polySize_C_le_iterate hG hc))
  set ψ : R[X][X] →+* R[X] := eval₂RingHom (compRingHom w) X
  have hPsiSizeLe : ν.doubleCoverPoly.size (ψ b') ≤ G^[i + 24] b := by
    have he : ψ b' = (b'.map (compRingHom w)).eval X := by
      rw [eval_map]
      rfl
    have hCompDegLe : (b'.map (compRingHom w)).natDegree ≤ G^[i + 19] b :=
      natDegree_map_le.trans (hG.up (ν.doubleCoverPoly.natDegree_le2 hG hb') (by omega))
    have hCompCoeffSize : ∀ j, ν.doubleCoverPoly.size ((b'.map (compRingHom w)).coeff j) ≤ G^[i + 19] b := by
      intro j
      rw [coeff_map, coe_compRingHom_apply]
      exact ν.bounded_comp hG (ν.doubleCoverPoly.size_coeff_le_iterate hG hb' j) (hG.up hw (by omega))
    rw [he]
    exact ν.doubleCoverPoly.size_eval_le_iterate hG (ν.doubleCoverPoly.polySize_le_of_degree_coeff_bound hG hCompDegLe hCompCoeffSize) (ν.polySize_X_le_iterate hG)
  have hPsiMapC : ∀ s : R[X], ψ (s.map C) = s := fun s => by
    have : (compRingHom w).comp C = C := RingHom.ext fun a => by simp
    simp only [ψ, coe_eval₂RingHom, eval₂_map, this, eval₂_C_X]
  have hPsiC2 : ∀ s : R[X], ψ (C s) = s.comp w := fun s => by
    simp [ψ]
  have hPsiZero : ψ shiftedPoly = 0 := by
    have hRhoInvMul : C ρ * C ρ' = (1 : R[X]) := by rw [← C_mul, hρ, C_1]
    simp only [shiftedPoly, map_sub, hPsiMapC, hPsiC2, add_comp, mul_comp, C_comp, X_comp, w]
    linear_combination (-(π - C c)) * hRhoInvMul
  have hcomp : (resultant shiftedPoly (r.map C) m r.natDegree).comp w = r * ψ b' := by
    have := congrArg ψ hab
    rw [map_add, map_mul, map_mul, hPsiZero, zero_mul, zero_add, hPsiMapC, hPsiC2] at this
    exact this.symm
  refine ⟨C (ψ b') * v, resultant shiftedPoly (r.map C) m r.natDegree,
    hG.up (ν.bivariatePolySize.val_prod_le_add hG (i := i + 24) (ν.doubleCoverPoly.polySize_C_le_iterate hG hPsiSizeLe) (hG.up hCoeffBound2 (by omega))) (by omega),
    hG.up hD (by omega), ⟨-(C (ψ b') * u), ?_⟩, ?_⟩
  · rw [hcomp, C_mul]
    linear_combination (C (ψ b')) * huv
  · intro k K _ _ _ φ x y hxy hQRoot
    have hr0 : r.map φ ≠ 0 := resultant_map_ne_zero φ hE hxy Q hQRoot
    have hc0 : φ ρ ≠ 0 := left_ne_zero_of_mul_eq_one (by rw [← map_mul, hρ, map_one])
    have e : (resultant shiftedPoly (r.map C) m r.natDegree).map φ =
        resultant ((π.map φ).map C - C (C (φ ρ) * X + C (φ c))) ((r.map φ).map C) m r.natDegree := by
      rw [← coe_mapRingHom, ← resultant_map_map]
      congr 1
      · simp [shiftedPoly, Polynomial.map_map, mapRingHom_comp_C]
      · simp [Polynomial.map_map, mapRingHom_comp_C]
    rw [e]
    exact heightControlledRing.resultant_sub_affine_ne_zero hm (hπ.map _) hr0 natDegree_map_le hc0

theorem heightControlledRing.exists_mulCoeffOne_companion {Ω : Type} {F : Ω → Type} [∀ o, Field (F o)]
    [∀ o, NumberField (F o)] {H : Ω → ℝ} (D : (heightControlledRing F H)[X]) (hD : ∀ o, D.map (heightControlledRing.value2 o) ≠ 0) :
    ∃ l : (heightControlledRing F H)[X], MulCoeffOne D.natDegree l D ∧ l.natDegree ≤ D.natDegree := by
  set s : Ω → ℕ := fun o => D.natDegree - (D.map (value2 o)).natDegree
  obtain ⟨l, hl', hl⟩ := exists_poly_of_bounded_degree_coeff_mem
    (fun o => X ^ s o * (C (D.map (value2 o)).leadingCoeff⁻¹ * (1 : (heightControlledRing F H)[X]).map (value2 o)))
    (D.natDegree + (1 : (heightControlledRing F H)[X]).natDegree)
    (fun o => (natDegree_shifted_scaled_map_le 1 o (s o) _).trans (Nat.add_le_add_right (Nat.sub_le _ _) _)) (shifted_normalized_coeff_mem 1 D s)
  refine ⟨l, values_jointly_detect_zero.coeffProduct_eq_one_map fun o => ?_, by simpa using hl'⟩
  unfold MulCoeffOne
  rw [hl, Polynomial.map_one, mul_one, mul_assoc]
  exact (monicOfDegree_normalized_shift (hD o) natDegree_map_le).1

end ArithmeticCore.FrobeniusProjectiveFiltration
