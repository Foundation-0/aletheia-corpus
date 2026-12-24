/- Reading edition
Combines simple root estimates, root separation and critical point approximation to
control an algebraic element’s logarithmic derivative using finitely many elements of the
base field.
-/

module
public import P.Vojta.V.ValuationExtensionAndJacobianBounds

@[expose] public section

noncomputable section
namespace ArithmeticCore.V.TensorValuationExtension
open Polynomial IntermediateField

theorem log_derivative_bound_zero {M : Type} [Field M] [CharZero M] (O : ValuationSubring M) (strict : Prop) (D : Derivation ℚ M M) :
    LogDerivBounded O strict D 0 := by
  constructor
  · simp
  · intro _ h
    simp at h

theorem derivative_eval_eq_prod_sub {M : Type} [Field M] (x : M) (R : Multiset M) :
    (derivative ((X - C x) * (R.map fun y => X - C y).prod)).eval x = (R.map fun y => x - y).prod := by
  simp [derivative_mul, eval_multiset_prod, Multiset.map_map]

theorem log_derivative_bound_separated_root (simple : valuationSubringPrinciple) (hSeparatedRootCoeffBound : valuationRootStatement) {M : Type} [Field M] [CharZero M]
    (O : ValuationSubring M) (strict : Prop) (D : Derivation ℚ M M) (x : M) (R : Multiset M) (hx : x ≠ 0)
    (hR : x ∉ R) (hWitness : ∀ y ∈ R, O.valuation x ≤ O.valuation (x - y))
    (hc : ∀ i j, LogDerivBounded O strict D (((X - C x) * (R.map fun y => X - C y).prod).coeff i /
      ((X - C x) * (R.map fun y => X - C y).prod).coeff j)) : LogDerivBounded O strict D x := by
  have hProdNe : (R.map fun y => x - y).prod ≠ 0 := by
    refine Multiset.prod_ne_zero fun h => ?_
    obtain ⟨y, hy, hxy⟩ := Multiset.mem_map.1 h
    refine hR ?_
    rw [sub_eq_zero.1 hxy]
    exact hy
  refine simple M O strict D _ x (by simp) ?_ (fun j => ?_) hc
  · rw [derivative_eval_eq_prod_sub]
    exact mul_ne_zero hx hProdNe
  · rw [derivative_eval_eq_prod_sub]
    exact hSeparatedRootCoeffBound M O x R hWitness j

theorem log_derivative_bound_of_close {M : Type} [Field M] [CharZero M] (O : ValuationSubring M) (strict : Prop) (D : Derivation ℚ M M)
    (x a : M) (hx : x ≠ 0) (hlt : O.valuation (x - a) < O.valuation x) (hxa : LogDerivBounded O strict D (x - a))
    (ha : LogDerivBounded O strict D a) : LogDerivBounded O strict D x := by
  have hva : O.valuation a = O.valuation x := by
    simpa using O.valuation.map_sub_eq_of_lt_left hlt
  by_cases h0 : x - a = 0
  · rwa [sub_eq_zero.1 h0]
  have hvx : O.valuation x ≠ 0 := O.valuation.ne_zero_iff.2 hx
  have ha0 : a ≠ 0 := fun h => hvx (by rw [← hva, h, map_zero])
  have e : D x / x = D (x - a) / (x - a) * ((x - a) / x) + D a / a * (a / x) := by
    rw [map_sub]
    field_simp
    ring
  have h1 : O.valuation (D (x - a) / (x - a) * ((x - a) / x)) < 1 := by
    rw [map_mul]
    refine lt_of_le_of_lt (mul_le_mul_left hxa.1 _) ?_
    rw [one_mul, map_div₀, div_lt_one₀ (zero_lt_iff.2 hvx)]
    exact hlt
  have h2 : O.valuation (D a / a * (a / x)) = O.valuation (D a / a) := by
    rw [map_mul, map_div₀ _ a x, hva, div_self hvx, mul_one]
  refine ⟨?_, fun hs h => ?_⟩
  · rw [e]
    exact O.valuation.map_add_le h1.le (h2.trans_le ha.1)
  · rw [e]
    exact O.valuation.map_add_lt h1 (h2.trans_lt (ha.2 hs (hva.trans h)))

theorem coeff_ratio_bound_of_mem_support {M : Type} [Field M] [CharZero M] (O : ValuationSubring M) (strict : Prop) (D : Derivation ℚ M M)
    (P : M[X]) (i j : ℕ) (h : i ∈ P.support → j ∈ P.support → LogDerivBounded O strict D (P.coeff i / P.coeff j)) :
    LogDerivBounded O strict D (P.coeff i / P.coeff j) := by
  by_cases hi : P.coeff i = 0
  · rw [hi, zero_div]
    exact log_derivative_bound_zero O strict D
  by_cases hj : P.coeff j = 0
  · rw [hj, div_zero]
    exact log_derivative_bound_zero O strict D
  exact h (mem_support_iff.2 hi) (mem_support_iff.2 hj)

theorem linear_prod_comp_add_const {M : Type} [Field M] (x a : M) (R : Multiset M) :
    ((X - C x) * (R.map fun y => X - C y).prod).comp (X + C a) =
      (X - C (x - a)) * ((R.map fun y => y - a).map fun y => X - C y).prod := by
  have h : ∀ b : M, (X - C b).comp (X + C a) = X - C (b - a) := fun b => by
    simp only [sub_comp, X_comp, C_comp, C_sub]
    ring
  rw [mul_comp, multiset_prod_comp, Multiset.map_map, Multiset.map_map]
  simp only [Function.comp_def, h]

theorem algebraic_control_from_root_bounds : AlgebraicControlFromRootBounds := by
  intro simple hSeparatedRootCoeffBound hNearestRootCriticalPoint M _ _ _ O hO K₀ x hx
  classical
  suffices H : ∀ N : ℕ, ∀ x : M, IsIntegral K₀ x → (minpoly K₀ x).natDegree = N →
      ∃ candidates : Finset M, (∀ g ∈ candidates, g ∈ K₀) ∧ ∀ strict D, (∀ g ∈ candidates, LogDerivBounded O strict D g) →
        LogDerivBounded O strict D x from H _ x hx.isIntegral rfl
  intro N
  induction N using Nat.strong_induction_on with
  | _ N ih =>
  intro x hxi hN
  by_cases hx0 : x = 0
  · exact ⟨∅, by simp, fun strict D _ => hx0 ▸ log_derivative_bound_zero O strict D⟩
  set F := (minpoly K₀ x).map (algebraMap K₀ M) with hF
  have hFMonic : F.Monic := (minpoly.monic hxi).map _
  have hXRoot : x ∈ F.roots :=
    (mem_roots hFMonic.ne_zero).2 (by rw [IsRoot, hF, eval_map_algebraMap, minpoly.aeval])
  obtain ⟨R, hRoots⟩ : ∃ R, F.roots = x ::ₘ R := ⟨_, (Multiset.cons_erase hXRoot).symm⟩
  have hxR : x ∉ R := by
    have h := nodup_roots ((minpoly.irreducible hxi).separable.map (f := algebraMap K₀ M))
    rw [← hF, hRoots] at h
    exact (Multiset.nodup_cons.1 h).1
  have hFSplit : F = (X - C x) * (R.map fun y => X - C y).prod := by
    have h := (IsAlgClosed.splits F).eq_prod_roots_of_monic hFMonic
    rwa [hRoots, Multiset.map_cons, Multiset.prod_cons] at h
  by_cases hValLe30 : ∀ y ∈ R, O.valuation x ≤ O.valuation (x - y)
  · refine ⟨(F.support ×ˢ F.support).image fun pair12 => F.coeff pair12.1 / F.coeff pair12.2, ?_, ?_⟩
    · intro g hg
      obtain ⟨pair12, -, rfl⟩ := Finset.mem_image.1 hg
      rw [hF, coeff_map, coeff_map]
      exact K₀.div_mem (Subtype.prop _) (Subtype.prop _)
    · intro strict D hD
      refine log_derivative_bound_separated_root simple hSeparatedRootCoeffBound O strict D x R hx0 hxR hValLe30 fun i j => ?_
      rw [← hFSplit]
      exact coeff_ratio_bound_of_mem_support O strict D F i j fun hi hj =>
        hD _ (Finset.mem_image.2 ⟨(i, j), Finset.mem_product.2 ⟨hi, hj⟩, rfl⟩)
  simp only [not_forall, not_le] at hValLe30
  obtain ⟨y₁, hy1Mem, hy₁⟩ := hValLe30
  obtain ⟨y₀, hy0Mem, hMinVal⟩ := R.toFinset.exists_min_image (fun y => O.valuation (x - y))
    ⟨y₁, Multiset.mem_toFinset.2 hy1Mem⟩
  rw [Multiset.mem_toFinset] at hy0Mem
  have hValLe : ∀ y ∈ R, O.valuation (x - y₀) ≤ O.valuation (x - y) :=
    fun y hy => hMinVal y (Multiset.mem_toFinset.2 hy)
  have hY0NeX : y₀ ≠ x := fun h => hxR (h ▸ hy0Mem)
  have hlt : O.valuation (x - y₀) < O.valuation x := (hValLe y₁ hy1Mem).trans_lt hy₁
  obtain ⟨a, ha, hva⟩ := hNearestRootCriticalPoint M O hO x y₀ R hy0Mem hY0NeX hValLe
  rw [← hFSplit, hF, derivative_map, eval_map_algebraMap] at ha
  have hf1 : (minpoly K₀ x).natDegree ≠ 0 := (minpoly.natDegree_pos hxi).ne'
  have hDerivNe : derivative (minpoly K₀ x) ≠ 0 := derivative_ne_zero.2 hf1
  have hai : IsIntegral K₀ a := isAlgebraic_iff_isIntegral.1 ⟨_, hDerivNe, ha⟩
  have hDegLt : (minpoly K₀ a).natDegree < N := by
    rw [← hN]
    exact (natDegree_le_of_dvd (minpoly.dvd K₀ a ha) hDerivNe).trans_lt (natDegree_derivative_lt hf1)
  obtain ⟨hIhAlg, hIhLe, hCoeffAdj⟩ := ih _ hDegLt a hai rfl
  have : FiniteDimensional K₀ (adjoin K₀ {a}) := adjoin.finiteDimensional hai
  have : Module.Free K₀ (adjoin K₀ {a}) := Module.Free.of_divisionRing _ _
  have hL : ∀ c ∈ adjoin K₀ {a}, ∃ Ξ : Finset M, (∀ g ∈ Ξ, g ∈ K₀) ∧
      ∀ strict D, (∀ g ∈ Ξ, LogDerivBounded O strict D g) → LogDerivBounded O strict D c := by
    intro c hc
    refine ih _ ?_ c ((isIntegral_iff (x := (⟨c, hc⟩ : adjoin K₀ {a}))).1 (IsIntegral.of_finite K₀ _)) rfl
    calc (minpoly K₀ c).natDegree = (minpoly K₀ (⟨c, hc⟩ : adjoin K₀ {a})).natDegree := by rw [minpoly_eq]
      _ ≤ Module.finrank K₀ (adjoin K₀ {a}) := minpoly.natDegree_le _
      _ < N := (adjoin.finrank hai).trans_lt hDegLt
  choose! polyOf hDivClosed hQuotRule using hL
  set G := (X - C (x - a)) * ((R.map fun y => y - a).map fun y => X - C y).prod with hG
  have hCoeffMem : ∀ i, G.coeff i ∈ adjoin K₀ {a} := by
    intro i
    have e : G = (((minpoly K₀ x).map (algebraMap K₀ (adjoin K₀ {a}))).comp
        (X + C (⟨a, mem_adjoin_simple_self K₀ a⟩ : adjoin K₀ {a}))).map (algebraMap (adjoin K₀ {a}) M) := by
      rw [hG, ← linear_prod_comp_add_const, ← hFSplit, hF, map_comp, Polynomial.map_map, ← IsScalarTower.algebraMap_eq]
      simp
    rw [e, coeff_map]
    exact Subtype.prop _
  have hSubNeZero : x - a ≠ 0 := by
    intro h
    rw [h, map_zero] at hva
    exact sub_ne_zero.2 hY0NeX.symm ((Valuation.zero_iff _).1 hva.symm)
  refine ⟨hIhAlg ∪ (G.support ×ˢ G.support).biUnion fun pair12 => polyOf (G.coeff pair12.1 / G.coeff pair12.2), ?_, ?_⟩
  · intro g hg
    rcases Finset.mem_union.1 hg with hg | hg
    · exact hIhLe g hg
    · obtain ⟨pair12, -, hg⟩ := Finset.mem_biUnion.1 hg
      exact hDivClosed _ ((adjoin K₀ {a}).div_mem (hCoeffMem _) (hCoeffMem _)) g hg
  intro strict D hD
  have hSub := hCoeffAdj strict D fun g hg => hD g (Finset.mem_union_left _ hg)
  refine log_derivative_bound_of_close O strict D x a hx0 (hva.trans_lt hlt) ?_ hSub
  refine log_derivative_bound_separated_root simple hSeparatedRootCoeffBound O strict D (x - a) (R.map fun y => y - a) hSubNeZero ?_ ?_ fun i j => ?_
  · intro h
    obtain ⟨y, hy, hya⟩ := Multiset.mem_map.1 h
    exact hxR (by rwa [sub_left_inj.1 hya] at hy)
  · intro y' hy'
    obtain ⟨y, hy, rfl⟩ := Multiset.mem_map.1 hy'
    rw [sub_sub_sub_cancel_right, hva]
    exact hValLe y hy
  · exact coeff_ratio_bound_of_mem_support O strict D G i j fun hi hj =>
      hQuotRule _ ((adjoin K₀ {a}).div_mem (hCoeffMem i) (hCoeffMem j)) strict D fun g hg =>
        hD g (Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨(i, j), Finset.mem_product.2 ⟨hi, hj⟩, hg⟩))

end ArithmeticCore.V.TensorValuationExtension
