/- Reading edition
Combines tensor chart change laws, existence of local chart units and holomorphy at the
identity to deduce the integrality statement for projective varieties.
-/

import P.Varieties.D.DirectionsIncludedBundle
import P.Varieties.D.DerivationsAndJacobianDeterminants
set_option autoImplicit false

namespace ProjectiveVarieties2
open MvPolynomial Set SmoothHypersurfaces2 JacobianTools

theorem integral_of_chart_laws : DirectionsIncluded → UniformBoundInputs → TensorChartChangeLaw → LocalChartUnitExists → DerivationTagIntegrality → Integral := by
  intro _ _ cc truncPowerSpan holomorphic N n d a b e q m k A L J T I _ _ _ _ _ _ _ _ _ _ φ G γ l S t y x D g hG can on hφ hy top coordForm hWeightedBound O l' hValCond hOptionType hxInO
  have le : ∀ W : Set L, (∀ w ∈ W, w ∈ O) → ∀ w ∈ Algebra.adjoin k W, w ∈ O := fun W h =>
    Algebra.adjoin_le (S := { O.toSubring with algebraMap_mem' := hValCond }) h
  obtain ⟨x', hx⟩ : ∃ x' : I → Fin N → L, ∀ i, x' i = (x i (l' i))⁻¹ • x i := ⟨_, fun _ => rfl⟩
  have hxNormalized : ∀ i j, x' i j = x i j / x i (l' i) := fun i j => by rw [hx, Pi.smul_apply, smul_eq_mul, div_eq_inv_mul]
  have hXPrimeMem : ∀ i j, x' i j ∈ O := fun i j => hxNormalized i j ▸ (hxInO i).2 j
  have x1 : ∀ i, x' i (l' i) = 1 := fun i => (hxNormalized i _).trans (div_self (hxInO i).1)
  have hEvalZero : ∀ i j, eval₂ φ (x' i) (G j) = 0 := fun i j => by
    rw [hx, eval2_smul_of_isHomogeneous2 φ (hG j), (on i).1.2 _ (Ideal.subset_span ⟨j, rfl⟩), mul_zero]
  obtain ⟨φ', hφ'⟩ : ∃ φ' : A →+* O, O.subtype.comp φ' = φ :=
    ⟨φ.codRestrict O fun c => le _ (forall_mem_range.2 hOptionType) _ (hφ c), RingHom.ext fun _ => rfl⟩
  have ev : ∀ i f, ((eval₂ φ' (fun j => ⟨x' i j, hXPrimeMem i j⟩) f : O) : L) = eval₂ φ (x' i) f := fun i f =>
    (eval₂_comp_left O.subtype φ' _ f).trans (by rw [hφ']; rfl)
  choose S' ι κ u1 hSpanSpec2 hMemIff25 using fun i => truncPowerSpan N n a b e d A O J φ' G γ (l' i) (fun j => ⟨x' i j, hXPrimeMem i j⟩) hG can (Subtype.ext (x1 i))
    fun j => Subtype.ext ((ev i _).trans (hEvalZero i j))
  have v1 := fun i => ne_zero_and_inv_mem_of_unit (u1 i)
  have v2 := fun i => ne_zero_and_inv_mem_of_unit (hSpanSpec2 i)
  simp only [ev] at v1 v2
  have hDInrZero : ∀ u c, D (.inr u) (φ c) = 0 := fun u c => derivation_eq_zero_on_adjoin4 _ (forall_mem_range.2 fun i => (hy i).2 u) _ (hφ c)
  have ch := fun i => cc N n a b e d k A L J φ G γ l S (x i) (fun j => D (.inr (i, j))) hG can (on i).1 (on i).2 (fun j => hDInrZero _)
    fun j j' => (coordForm.dual _ (.inr (i, j'))).trans (by simp)
  have hCh := fun i => (ch i).2.2 (l' i) (S' i) (hxInO i).1
  simp only [← hx, ← hxNormalized] at hCh
  have hProdPowMem : (∏ i, eval₂ φ (x' i) (diagonalChartPolynomial γ (l' i) (S' i))) ^ m ∈ O := pow_mem (prod_mem fun i _ => ev i _ ▸ Subtype.prop _) m
  obtain ⟨Δ, hΔ⟩ : ∃ Δ : I → L, ∀ i, Δ i = (Matrix.of fun j j' => D (.inr (i, j)) (x' i (S' i j'))).det := ⟨_, fun _ => rfl⟩
  simp only [← hΔ] at hCh
  have d0 : ∀ i, Δ i ^ a ≠ 0 := fun i => right_ne_zero_of_mul ((hCh i).symm.trans_ne (mul_ne_zero (v1 i).1 (pow_ne_zero _ (hxInO i).1)))
  have e1 : ∀ i, eval₂ φ (x i) (diagonalChartPolynomial γ l S) / x i (l' i) ^ b = eval₂ φ (x' i) (diagonalChartPolynomial γ (l' i) (S' i)) / Δ i ^ a := fun i =>
    (div_eq_div_iff (pow_ne_zero _ (hxInO i).1) (d0 i)).2 (hCh i).symm
  have e2 : g ^ a * (∏ i, eval₂ φ (x i) (diagonalChartPolynomial γ l S) / x i (l' i) ^ b) ^ m =
      (g / (∏ i, Δ i) ^ m) ^ a * (∏ i, eval₂ φ (x' i) (diagonalChartPolynomial γ (l' i) (S' i))) ^ m := by
    simp only [e1]
    rw [Finset.prod_div_distrib, Finset.prod_pow, div_pow, div_pow, ← pow_mul, ← pow_mul, mul_comm a m]
    ring
  rw [e2]
  refine mul_mem ?_ hProdPowMem
  rcases a.eq_zero_or_pos with a0 | a0
  · have z : ∀ w : L, w ^ a = 1 := fun w => by rw [a0, pow_zero]
    rw [z]
    exact one_mem O
  refine pow_mem ?_ a
  have d1 : ∏ i, Δ i ≠ 0 := Finset.prod_ne_zero_iff.2 fun i _ z => d0 i (by rw [z, zero_pow a0.ne'])
  have dt : (Matrix.of fun r s => D r (Sum.elim t (fun u : I × Fin n => x' u.1 (S' u.1 u.2)) s)).det = ∏ i, Δ i := by
    refine (det_eq_prod_of_identity_and_blocks _ (fun r v => coordForm.dual r (.inl v)) fun i j i' j' ne => ?_).trans (Finset.prod_congr rfl fun i _ => (hΔ i).symm)
    have z := (ch i').2.1 (D (.inr (i, j))) (hDInrZero _) fun s => (coordForm.dual _ (.inr (i', s))).trans (by simp [ne])
    show D (.inr (i, j)) (x' i' (S' i' j')) = 0
    rw [hxNormalized, Derivation.leibniz_div, z, z, smul_zero, smul_zero, sub_zero, smul_zero]
  obtain ⟨D', M, m1, hDSpec, hMSpec⟩ := exists_dual_derivations_det_factor D _ (dt.trans_ne d1)
  simp only [dt] at hMSpec
  obtain ⟨W, hW⟩ : ∃ W : Set L, W = (range y ∪ range fun u : I × Fin N => x' u.1 u.2) ∪
    range fun i => (eval₂ φ (x' i) (jacobianMinor G (ι i) (κ i)))⁻¹ := ⟨_, rfl⟩
  have hRangeSubset : range y ⊆ W := hW ▸ subset_union_left.trans subset_union_left
  have hxMemW : ∀ i j, x' i j ∈ W := fun i j => hW ▸ Or.inl (Or.inr ⟨(i, j), rfl⟩)
  have hInvEvalMemW : ∀ i, (eval₂ φ (x' i) (jacobianMinor G (ι i) (κ i)))⁻¹ ∈ W := fun i => hW ▸ Or.inr ⟨i, rfl⟩
  have fr := rescaleUnit (k := k) (W := W) (top_unique (top.ge.trans (IntermediateField.adjoin_le_iff.2 (union_subset
    (hRangeSubset.trans (IntermediateField.subset_adjoin k W)) (range_subset_iff.2 fun u => by
      have := div_mem (IntermediateField.subset_adjoin k W (hxMemW u.1 u.2)) (IntermediateField.subset_adjoin k W (hxMemW u.1 l))
      rwa [hxNormalized, hxNormalized, div_div_div_cancel_right₀ (hxInO u.1).1, (on u.1).2, div_one] at this)))))
  have ite : ∀ (p : Prop) [Decidable p], (if p then 1 else 0 : L) ∈ Algebra.adjoin k W := fun p _ => by
    split_ifs
    exacts [one_mem _, zero_mem _]
  refine mem_valuationSubring_of_isIntegral (B := Algebra.adjoin k W) (le W ?_) (holomorphic k L _ (Subalgebra.fg_def.2 ⟨W, hW ▸ ((finite_range _).union (finite_range _)).union
    (finite_range _), rfl⟩) _ D' m _ (fun r => diagonal_equalizer_stable _ Algebra.subset_adjoin ?_) fun O' hOSpec => ?_)
  · rw [hW]
    rintro _ ((⟨i, rfl⟩ | ⟨u, rfl⟩) | ⟨i, rfl⟩)
    exacts [hOptionType i, hXPrimeMem _ _, (v2 i).2]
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
        by_cases hjEq6 : j = l' i
        · rw [hjEq6, x1, Derivation.map_one_eq_zero]
          exact zero_mem _
        · obtain ⟨s, rfl⟩ := not_not.1 fun u => h ((hMemIff25 i j).2 ⟨hjEq6, u⟩)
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

end ProjectiveVarieties2
