/- Reading edition
Use the x-coordinate formula for the equivalence of point groups to identify their nonsingular
reduction subgroups. Deduce that the local index is unchanged by the variable change.
-/

module
public import P.Consequences.L.LocalTamagawaIndexCriteria

@[expose] public section

namespace ArithmeticResults

open WeierstrassCurve

variable {p : ℕ} [Fact p.Prime]

open Classical in
private lemma exists_point_equiv_with_x_formula (hPointEquiv : VariableChangePointEquivalence) (W : WeierstrassCurve ℤ_[p])
    (C : VariableChange ℤ_[p]) :
    ∃ e : ((C • W).baseChange ℚ_[p]).toAffine.Point ≃+ (W.baseChange ℚ_[p]).toAffine.Point,
      ∀ P, P ≠ 0 → (e P).xRep 0 = ((C.u : ℤ_[p]) : ℚ_[p]) ^ 2 * P.xRep 0 + C.r := by
  have hW : C.baseChange ℚ_[p] • W.baseChange ℚ_[p] = (C • W).baseChange ℚ_[p] :=
    map_variableChange W C _
  have h := hPointEquiv ℚ_[p] (W.baseChange ℚ_[p]) (C.baseChange ℚ_[p])
  rw [hW] at h
  exact h

open Classical in
private lemma nonsingular_iff_equiv_nonsingular (hTransfer68 : SingularReductionStableInX) (hPreservesRed : VariableChangePreservesReduction)
    (W : WeierstrassCurve ℤ_[p]) (C : VariableChange ℤ_[p])
    (e : ((C • W).baseChange ℚ_[p]).toAffine.Point ≃+ (W.baseChange ℚ_[p]).toAffine.Point)
    (he : ∀ P, P ≠ 0 → (e P).xRep 0 = ((C.u : ℤ_[p]) : ℚ_[p]) ^ 2 * P.xRep 0 + C.r)
    (P : ((C • W).baseChange ℚ_[p]).toAffine.Point) :
    P ∈ importedNonsingularPoints (C • W) ↔ e P ∈ importedNonsingularPoints W := by
  cases P with
  | zero =>
    refine iff_of_true (zero_mem_nonsingular_points _) ?_
    convert zero_mem_nonsingular_points W
    exact map_zero e
  | some x y h =>
    have hImageNe : e (.some x y h) ≠ 0 :=
      (map_ne_zero_iff e e.injective).2 (Affine.Point.some_ne_zero h)
    have hx := he _ (Affine.Point.some_ne_zero h)
    generalize e (.some x y h) = Q at hImageNe hx ⊢
    cases Q with
    | zero => exact absurd rfl hImageNe
    | some X Y h' =>
      simp only [Affine.Point.xRep_some, Matrix.cons_val_zero] at hx
      obtain ⟨hMem, hSingularReductionIff⟩ := hPreservesRed p W C x y X _ hx rfl
      rw [some_mem_iff_not_singular_reduction, some_mem_iff_not_singular_reduction, not_iff_not, hSingularReductionIff]
      have hXY := hMem.1 h.1
      exact ⟨fun hs => hTransfer68 p W X _ X Y hXY h'.1 hs (by simp),
        fun hs => hTransfer68 p W X Y X _ h'.1 hXY hs (by simp)⟩

theorem reduction_change_of_point_equiv : ReductionChangeImplication := by
  classical
  intro hBaseChangeSmul hTransfer68 hRefl2 p _ W C
  obtain ⟨e, he⟩ := exists_point_equiv_with_x_formula hBaseChangeSmul W C
  have himage : e '' importedNonsingularPoints (C • W) = importedNonsingularPoints W := by
    ext Q
    refine ⟨fun ⟨P, hP, hPQ⟩ => hPQ ▸ (nonsingular_iff_equiv_nonsingular hTransfer68 hRefl2 W C e he P).1 hP,
      fun hQ => ⟨e.symm Q, ?_, e.apply_symm_apply Q⟩⟩
    rw [nonsingular_iff_equiv_nonsingular hTransfer68 hRefl2 W C e he, e.apply_symm_apply]
    exact hQ
  rw [importedLocalIndex, importedLocalIndex, ← himage, ← AddSubgroup.index_map_equiv _ e, AddMonoidHom.map_closure]
  rfl

end ArithmeticResults
