import AbcConjecture.NumberFields.Elimination.Statement

open MvPolynomial Finsupp
noncomputable section
namespace AbcNumberFields.Elimination
open AbcFoundations.WittJets.WittPolynomials

section
variable {d n : ℕ}

private theorem towerVar_injective (l : Fin d) : Function.Injective (towerVar (n := n) l) := by
  rintro ⟨⟨i, j⟩, hu⟩ ⟨⟨i', j'⟩, hv⟩ h
  have hj : j = j' := congrArg (fun v : Var (constDepth d n) => v.1.2) h
  have hi : i = i' := Subsingleton.elim _ _
  subst hi hj
  rfl

private theorem shift_injective (l : Fin d) (b : Mon (constDepth d n)) :
    Function.Injective fun I : Mon (constDepth 1 n) => b + mapDomain (towerVar l) I :=
  (add_right_injective b).comp (mapDomain_injective (towerVar_injective l))

private theorem mapDomain_towerVar_of_ne {l : Fin d} (I : Mon (constDepth 1 n)) {v : Var (constDepth d n)} (hv : v.1.1 ≠ l) :
    mapDomain (towerVar l) I v = 0 :=
  mapDomain_of_notMem_range _ _ fun ⟨_, hu⟩ => hv (hu ▸ rfl)

private theorem add_mapDomain_inj {l : Fin d} {e b : Mon (constDepth d n)} (he : ∀ v ∈ e.support, v.1.1 ≠ l)
    (hb : ∀ v ∈ b.support, v.1.1 ≠ l) {I J : Mon (constDepth 1 n)} :
    e + mapDomain (towerVar l) J = b + mapDomain (towerVar l) I ↔ e = b ∧ J = I := by
  refine ⟨fun h => ?_, fun ⟨h₁, h₂⟩ => h₁ ▸ h₂ ▸ rfl⟩
  have off : ∀ {a : Mon (constDepth d n)}, (∀ v ∈ a.support, v.1.1 ≠ l) → ∀ u, a (towerVar l u) = 0 :=
    fun {a} ha u => notMem_support_iff.1 fun hu => ha _ hu rfl
  have hJ : J = I := by
    ext u
    have := DFunLike.congr_fun h (towerVar l u)
    simpa [off he u, off hb u, mapDomain_apply_of_injective (towerVar_injective l)] using this
  subst hJ
  exact ⟨add_right_cancel h, rfl⟩

end

section
variable {d n : ℕ}

private theorem coeff_monomial_mul_rename {K : Type} [Field K] {l : Fin d} {e b : Mon (constDepth d n)}
    (he : ∀ v ∈ e.support, v.1.1 ≠ l) (hb : ∀ v ∈ b.support, v.1.1 ≠ l) (r : K) (R : O K (constDepth 1 n))
    (I : Mon (constDepth 1 n)) :
    (monomial e r * rename (towerVar l) R).coeff (b + mapDomain (towerVar l) I) =
      if e = b then r * R.coeff I else 0 := by
  conv_lhs => rw [R.as_sum]
  simp only [map_sum, rename_monomial, Finset.mul_sum, monomial_mul_monomial, coeff_sum, coeff_monomial,
    add_mapDomain_inj he hb]
  by_cases heb : e = b
  · simp only [heb, true_and, ite_true]
    rw [Finset.sum_ite_eq']
    split_ifs with hI
    · rfl
    · rw [MvPolynomial.notMem_support_iff.1 hI, mul_zero]
  · simp [heb]

private theorem eq_filter_add_mapDomain (l : Fin d) (a : Mon (constDepth d n)) :
    a = a.filter (fun v => v.1.1 ≠ l) +
      mapDomain (towerVar l) (comapDomain (towerVar l) a (towerVar_injective l).injOn) := by
  ext v
  rw [Finsupp.add_apply, filter_apply]
  by_cases hv : v.1.1 = l
  · let u : Var (constDepth 1 n) := ⟨(0, v.1.2), v.2⟩
    have hvu : towerVar l u = v := by
      obtain ⟨⟨i, j⟩, h⟩ := v
      dsimp only at hv
      subst hv
      rfl
    simp only [hv, ne_eq, not_true_eq_false, ↓reduceIte, zero_add]
    rw [← hvu, mapDomain_apply_of_injective (towerVar_injective l), comapDomain_apply]
  · simp only [hv, ne_eq, not_false_eq_true, ↓reduceIte]
    rw [mapDomain_towerVar_of_ne _ hv, add_zero]

end

section
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {d n : ℕ}

private theorem tr_X_of_ne {l : Fin d} (z : ℤ) {v : Var (constDepth d n)} (hv : v.1.1 ≠ l) :
    tr _ K (auxiliaryPoint p K (Pi.single l z)) (X v) = X v := by
  rw [tr, ev_X, Pi.add_apply, Pt.map_integerPoint, auxiliaryPoint, Pi.single_eq_of_ne hv, Int.cast_zero, zero_add, uni,
    WittVector.coeff_mk]
  split_ifs with h
  · rfl
  · exact absurd v.2 h

private theorem tr_monomial_of_ne {l : Fin d} (z : ℤ) {e : Mon (constDepth d n)} (he : ∀ v ∈ e.support, v.1.1 ≠ l)
    (r : K) : tr _ K (auxiliaryPoint p K (Pi.single l z)) (monomial e r) = monomial e r := by
  rw [monomial_eq, map_mul, ← algebraMap_eq, AlgHom.commutes, map_finsuppProd]
  congr 1
  exact Finsupp.prod_congr fun v hv => by rw [map_pow, tr_X_of_ne z (he v hv)]

private theorem tr_rename (l : Fin d) (z : ℤ) (R : O K (constDepth 1 n)) :
    tr _ K (auxiliaryPoint p K (Pi.single l z)) (rename (towerVar l) R) =
      rename (towerVar l) (tr _ K (auxiliaryPoint p K fun _ => z) R) := by
  have key : (tr (constDepth d n) K (auxiliaryPoint p K (Pi.single l z))).comp (rename (towerVar (n := n) l)) =
      (rename (towerVar (n := n) l)).comp (tr (constDepth 1 n) K (auxiliaryPoint p K fun _ => z)) := by
    refine algHom_ext fun u => ?_
    rw [AlgHom.comp_apply, AlgHom.comp_apply, rename_X, tr, tr, ev_X, ev_X]
    have hw : WittVector.map (rename (towerVar (n := n) l) : O K (constDepth 1 n) →ₐ[K] O K (constDepth d n)).toRingHom
        ((Pt.map (C : K →+* O K (constDepth 1 n)) (auxiliaryPoint p K fun _ => z) + uni p (constDepth 1 n) K : Pt p (Fin 1) _) u.1.1) =
        (Pt.map (C : K →+* O K (constDepth d n)) (auxiliaryPoint p K (Pi.single l z)) + uni p (constDepth d n) K : Pt p (Fin d) _) l := by
      rw [Pi.add_apply, Pi.add_apply, map_add, Pt.map_integerPoint, Pt.map_integerPoint, auxiliaryPoint, auxiliaryPoint, map_intCast, Pi.single_eq_same]
      congr 1
      refine WittVector.ext fun j => ?_
      rw [WittVector.map_coeff, uni, uni, WittVector.coeff_mk, WittVector.coeff_mk]
      split_ifs with h
      · exact rename_X (towerVar l) _
      · exact map_zero (rename (towerVar (n := n) l))
    exact (congrArg (fun w => WittVector.coeff w u.1.2) hw).symm.trans (WittVector.map_coeff _ _ _)
  exact DFunLike.congr_fun key R

end

theorem towerCoefficient : TowerCoefficient := by
  intro p _ K _ d n l b hb
  let c : O K (constDepth d n) →ₗ[K] O K (constDepth 1 n) :=
    (AddMonoidAlgebra.coeffLinearEquiv K).symm.toLinearMap ∘ₗ
      Finsupp.lcomapDomain (fun I : Mon (constDepth 1 n) => b + mapDomain (towerVar l) I) (shift_injective l b) ∘ₗ
        (AddMonoidAlgebra.coeffLinearEquiv K).toLinearMap
  refine ⟨c, fun Q I => rfl, fun Q z => ?_⟩
  have hc : ∀ (e : Mon (constDepth d n)), (∀ v ∈ e.support, v.1.1 ≠ l) → ∀ (r : K) (R : O K (constDepth 1 n)),
      c (monomial e r * rename (towerVar l) R) =
        if e = b then r • R else 0 := by
    intro e he r R
    refine MvPolynomial.ext _ _ fun I => ?_
    change (monomial e r * rename (towerVar l) R).coeff (b + mapDomain (towerVar l) I) = _
    rw [coeff_monomial_mul_rename he hb]
    split_ifs
    · rw [coeff_smul, smul_eq_mul]
    · rfl
  induction Q using MvPolynomial.induction_on' with
  | monomial a r =>
    have ha := eq_filter_add_mapDomain l a
    have hoff : ∀ v ∈ (a.filter fun v => v.1.1 ≠ l).support, v.1.1 ≠ l := by
      intro v hv
      rw [support_filter, Finset.mem_filter] at hv
      exact hv.2
    have hmon : monomial a r = monomial (a.filter fun v => v.1.1 ≠ l) r *
        rename (towerVar l) (monomial (comapDomain (towerVar l) a (towerVar_injective l).injOn) 1) := by
      rw [rename_monomial, monomial_mul_monomial, mul_one, ← ha]
    rw [hmon, map_mul, tr_monomial_of_ne z hoff, tr_rename, hc _ hoff, hc _ hoff]
    split_ifs
    · rw [map_smul]
    · rw [map_zero]
  | add Q R hQ hR => rw [map_add, map_add, hQ, hR, map_add, map_add]

end AbcNumberFields.Elimination
