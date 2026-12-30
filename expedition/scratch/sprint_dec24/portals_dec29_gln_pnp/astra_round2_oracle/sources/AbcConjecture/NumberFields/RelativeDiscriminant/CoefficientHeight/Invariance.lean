import AbcConjecture.NumberFields.RelativeDiscriminant.Descent
import AbcConjecture.NumberFields.Roth.SubspaceTheorem.GeometryOfNumbers.HeightBaseChange

namespace AbcNumberFields.Relative.CoeffHeight
open NumberField Module IntermediateField
open AbcVojtaHyperbolicity (ht)

theorem height_eq_projectiveHeight {K : Type} [Field K] [NumberField K] (x : K) : ht x = AbcNumberFields.RothSubspaceTheorem.Subspace.absLogProjectiveHeight ![x, 1] := by
  have h1 : (![x, 1] : Fin 2 → K) ≠ 0 := fun h => one_ne_zero (congrFun h 1)
  rw [ht, AbcNumberFields.RothSubspaceTheorem.Subspace.absLogProjectiveHeight, AbcNumberFields.RothSubspaceTheorem.Subspace.relativeMulHeight_eq_mulHeight h1, Height.logHeight₁_eq_log_mulHeight₁,
    Height.mulHeight₁_eq_mulHeight]

theorem ht_ringHom {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] (φ : K →+* L) (x : K) :
    ht (φ x) = ht x := by
  have hv : (fun i => φ ((![x, 1] : Fin 2 → K) i)) = ![φ x, 1] := by
    funext i
    fin_cases i <;> simp
  rw [height_eq_projectiveHeight, height_eq_projectiveHeight, ← hv, AbcNumberFields.RothSubspaceTheorem.Subspace.ringHom_comp K L φ 2 ![x, 1]]

theorem ht_eq_of_isRoot_minpoly {k F L : Type} [Field k] [NumberField k] [Field F] [NumberField F] [Algebra k F]
    [Field L] [NumberField L] [Algebra k L] (x : F) (r : L)
    (hr : ((minpoly k x).map (algebraMap k L)).IsRoot r) : ht r = ht x := by
  have hx : IsIntegral k x := Algebra.IsIntegral.isIntegral x
  have hmem : r ∈ (minpoly k x).aroots L := by
    rw [Polynomial.mem_roots (Polynomial.map_ne_zero (minpoly.ne_zero hx))]
    exact hr
  set φ := (algHomAdjoinIntegralEquiv k hx).symm ⟨r, hmem⟩
  have hφ : φ (AdjoinSimple.gen k x) = r := algHomAdjoinIntegralEquiv_symm_apply_gen k hx _
  have hval : (k⟮x⟯).val (AdjoinSimple.gen k x) = x := rfl
  rw [← hφ]
  refine (ht_ringHom (φ : k⟮x⟯ →+* L) (AdjoinSimple.gen k x)).trans ?_
  calc ht (AdjoinSimple.gen k x) = ht ((k⟮x⟯).val (AdjoinSimple.gen k x)) :=
        (ht_ringHom ((k⟮x⟯).val : k⟮x⟯ →+* F) _).symm
    _ = ht x := by rw [hval]

end AbcNumberFields.Relative.CoeffHeight
