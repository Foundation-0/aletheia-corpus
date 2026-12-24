/- Reading edition
Proves the integral jet bound for evaluated polynomial families at all valuations
containing the parameters, using imported valuation conditions and weighted bounds.
-/

import P.Varieties.R.ReductionAndImportedFoundations
import P.Varieties.D.DerivationsAndJacobianDeterminants
import P.Varieties.D.DerivationDeterminantNonvanishing
set_option autoImplicit false

namespace ProjectiveVarieties2.B
open MvPolynomial Set SmoothHypersurfaces2 JacobianTools

theorem integral_jet_bound_of_imports : ImportedFoundations → chartIntegralityStatement := by
  intro o N n d q m k A L J T I _ _ _ _ _ _ _ _ _ _ φ G t η y x D g hG on hφ hy top coordForm hWeightedBound O hValuationAlgIff hIsTypeOption l' S' ι κ hXInO
  have le : ∀ W : Set L, (∀ w ∈ W, w ∈ O) → ∀ w ∈ Algebra.adjoin k W, w ∈ O := fun W h =>
    Algebra.adjoin_le (S := { O.toSubring with algebraMap_mem' := hValuationAlgIff }) h
  obtain ⟨x', hx⟩ : ∃ x' : I → Fin N → L, ∀ i, x' i = (x i (l' i))⁻¹ • x i := ⟨_, fun _ => rfl⟩
  have hxNormalized : ∀ i j, x' i j = x i j / x i (l' i) := fun i j => by rw [hx, Pi.smul_apply, smul_eq_mul, div_eq_inv_mul]
  have hxNormMemO : ∀ i j, x' i j ∈ O := fun i j => hxNormalized i j ▸ (hXInO i).2.2.1 j
  have x1 : ∀ i, x' i (l' i) = 1 := fun i => (hxNormalized i _).trans (div_self (hXInO i).2.1)
  have hEvalZero : ∀ i j, eval₂ φ (x' i) (G j) = 0 := fun i j => by
    rw [hx, eval2_smul_of_isHomogeneous2 φ (hG j), (on i).2 _ (Ideal.subset_span ⟨j, rfl⟩), mul_zero]
  have hRatioEq : ∀ i j j', x i j / x i j' = x' i j / x' i j' := fun i j j' => by rw [hxNormalized, hxNormalized, div_div_div_cancel_right₀ (hXInO i).2.1]
  have hxFirst := fun i => (hXInO i).1
  have v2 := fun i => DerivationDeterminant.ne_zero_and_inv_mem_of_unit (hXInO i).2.2.2
  simp only [← hx] at v2
  simp only [← hxNormalized]
  obtain ⟨Δ, hΔ⟩ : ∃ Δ : L, Δ = (Matrix.of fun u v : I × Fin n => D (.inr u) (x' v.1 (S' v.1 v.2))).det := ⟨_, rfl⟩
  rw [← hΔ]
  have d1 : Δ ≠ 0 := hΔ.trans_ne (DerivationDeterminant.det_ne_zero_of_separating (fun u => D (.inr u)) (η := η) (z := fun v : I × Fin n => x' v.1 (S' v.1 v.2))
    (fun a b => (coordForm.dual (.inr a) (.inr b)).trans (by simp)) fun δ p s => by
      have a : ∀ i, δ (y i) = 0 := fun i => p _ (hy i).2
      have b : ∀ i j, δ (x' i j) = 0 := fun i => DerivationDeterminant.derivation_eq_zero_of_jacobian_ne_zero2 δ φ (fun c => derivation_eq_zero_on_adjoin4 _ (forall_mem_range.2 a) _ (hφ c)) (fun j => G (ι i j)) (κ i) (fun j => hEvalZero i _) (v2 i).1 fun j h => by
        by_cases hIdx7 : j = l' i
        · rw [hIdx7, x1, Derivation.map_one_eq_zero]
        · obtain ⟨r, rfl⟩ := not_not.1 fun u => h ((hxFirst i j).2 ⟨hIdx7, u⟩)
          exact s (i, r)
      refine DerivationDeterminant.hZero6 δ top ?_
      rintro _ (⟨i, rfl⟩ | ⟨i, j, j', rfl⟩)
      · exact a i
      · rw [hRatioEq, Derivation.leibniz_div, b, b, smul_zero, smul_zero, sub_zero, smul_zero])
  have dt : (Matrix.of fun r s => D r (Sum.elim t (fun u : I × Fin n => x' u.1 (S' u.1 u.2)) s)).det = Δ :=
    (DerivationDeterminant.det_eq_prod_of_identity_and_blocks _ fun r v => coordForm.dual r (.inl v)).trans hΔ.symm
  refine DerivationDeterminant.fin d1 ?_
  obtain ⟨D', M, m1, hDSpec, hMSpec⟩ := exists_dual_derivations_det_factor D _ (dt.trans_ne d1)
  simp only [dt] at hMSpec
  obtain ⟨W, hW⟩ : ∃ W : Set L, W = (range y ∪ range fun u : I × Fin N => x' u.1 u.2) ∪
    range fun i => (eval₂ φ (x' i) (jacobianMinor G (ι i) (κ i)))⁻¹ := ⟨_, rfl⟩
  have hRangeSubset : range y ⊆ W := hW ▸ subset_union_left.trans subset_union_left
  have hxMemW : ∀ i j, x' i j ∈ W := fun i j => hW ▸ Or.inl (Or.inr ⟨(i, j), rfl⟩)
  have hInvEvalMemW : ∀ i, (eval₂ φ (x' i) (jacobianMinor G (ι i) (κ i)))⁻¹ ∈ W := fun i => hW ▸ Or.inr ⟨i, rfl⟩
  have fr := rescaleUnit (k := k) (W := W) (top_unique (top.ge.trans (IntermediateField.adjoin_le_iff.2 (union_subset
    (hRangeSubset.trans (IntermediateField.subset_adjoin k W)) (by
      rintro _ ⟨i, j, j', rfl⟩
      rw [hRatioEq]
      exact div_mem (IntermediateField.subset_adjoin k W (hxMemW i j)) (IntermediateField.subset_adjoin k W (hxMemW i j')))))))
  have ite : ∀ (p : Prop) [Decidable p], (if p then 1 else 0 : L) ∈ Algebra.adjoin k W := fun p _ => by
    split_ifs
    exacts [one_mem _, zero_mem _]
  refine mem_valuationSubring_of_isIntegral (B := Algebra.adjoin k W) (le W ?_) (o.holomorphic k L _ (Subalgebra.fg_def.2 ⟨W, hW ▸ ((finite_range _).union (finite_range _)).union
    (finite_range _), rfl⟩) _ D' m _ (fun r => diagonal_equalizer_stable _ Algebra.subset_adjoin ?_) fun O' hOSpec => ?_)
  · rw [hW]
    rintro _ ((⟨i, rfl⟩ | ⟨u, rfl⟩) | ⟨i, rfl⟩)
    exacts [hIsTypeOption i, hxNormMemO _ _, (v2 i).2]
  · have hDyMemAdjoin : ∀ i, D' r (y i) ∈ Algebra.adjoin k W := fun i => by
      rw [m1]
      refine sum_mem fun c _ => ?_
      rcases c with u | u
      · have : M r (.inl u) = D' r (t u) := by
          have du : ∀ s, D s (t u) = if s = .inl u then 1 else 0 := fun s => coordForm.dual s (.inl u)
          simp only [m1, du, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]
        refine mul_mem ?_ (Algebra.adjoin_mono hRangeSubset ((hy i).1 u))
        rw [this.trans (hDSpec r (.inl u))]
        exact ite _
      · rw [(hy i).2, mul_zero]
        exact zero_mem _
    have hDMap := fun i => derivation_mem_of_jacobian_unit (D' r) (B := Algebra.adjoin k W) φ (fun c => Algebra.adjoin_mono hRangeSubset (hφ c))
      (fun c => diagonal_equalizer_stable _ (hRangeSubset.trans Algebra.subset_adjoin) (forall_mem_range.2 hDyMemAdjoin) _ (hφ c)) (fun j => Algebra.subset_adjoin (hxMemW i j))
      (fun j => G (ι i j)) (κ i) (fun j => hEvalZero i _) rfl (v2 i).1 (Algebra.subset_adjoin (hInvEvalMemW i)) fun j h => by
        by_cases hIdx7 : j = l' i
        · rw [hIdx7, x1, Derivation.map_one_eq_zero]
          exact zero_mem _
        · obtain ⟨s, rfl⟩ := not_not.1 fun u => h ((hxFirst i j).2 ⟨hIdx7, u⟩)
          rw [show D' r (x' i (S' i s)) = _ from hDSpec r (.inr (i, s))]
          exact ite _
    intro w hw
    rw [hW] at hw
    rcases hw with (⟨i, rfl⟩ | ⟨u, rfl⟩) | ⟨i, rfl⟩
    exacts [hDyMemAdjoin i, (hDMap _).1 _, (hDMap i).2]
  · obtain ⟨u, mu, v⟩ := hWeightedBound O' hOSpec
    refine ⟨u, mu, ?_⟩
    rw [DerivationHeights.Frame2.J.map_log_jacobian_det, hMSpec, map_mul, mul_pow, one_mul] at v
    rw [one_mul, map_div₀, map_pow, div_le_iff₀ (pow_pos (zero_lt_iff.2 ((map_ne_zero _).2 d1)) m), mul_comm]
    exact v

end ProjectiveVarieties2.B
