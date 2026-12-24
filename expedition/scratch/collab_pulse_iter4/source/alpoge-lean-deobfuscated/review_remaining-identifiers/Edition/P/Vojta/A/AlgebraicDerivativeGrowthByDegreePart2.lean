/- Reading edition
Combines valuation estimates with bounds on roots and minimal polynomials to extend
normalized derivative growth bounds to algebraic elements by induction on degree.
-/

module
public import P.Vojta.H.HeightTransferAndDerivationBounds
public import P.Vojta.A.AlgebraicLogDerivativeControl
public import P.Vojta.P.PolynomialNormAndCoefficientBounds
public import P.Vojta.G.GrowthIterationAndJumpClosure

@[expose] public section

noncomputable section
namespace ArithmeticCore.V.Main7.HeightTransfer2
open Polynomial ArithmeticCore.V.Vojta ArithmeticCore.V.TensorValuationExtension

private theorem algOfSize_mono9 {τ K : Type} [CommRing K] {y : τ → K} {g g' : ℕ} {x : K} (h : g ≤ g')
    (hx : AlgOfSize2 g y x) : AlgOfSize2 g' y x := by
  obtain ⟨H, hH, hb, he⟩ := hx
  exact ⟨H, hH, PolynomialBoundProperties.polynomial_bound_mono h hb, he⟩

private theorem coeff_comp_X_add_C {M : Type} [Field M] (p : M[X]) (a : M) (j : ℕ) :
    (p.comp (X + C a)).coeff j =
      ∑ k ∈ Finset.range (p.natDegree + 1), (k.choose j : M) * p.coeff k * a ^ (k - j) := by
  rw [← taylor_apply, taylor_coeff, hasseDeriv_apply, Polynomial.sum_over_range]
  · simp [eval_finsetSum, mul_comm]
  · simp

private def taylorCoeffPolynomial (n j : ℕ) : MvPolynomial (Option ℕ) ℤ :=
  ∑ k ∈ Finset.range (n + 1), MvPolynomial.C (k.choose j : ℤ) * MvPolynomial.X (some k) * MvPolynomial.X none ^ (k - j)

private theorem bounded_shift_coeff_polynomial (n j : ℕ) : Bounded2 (3 * n + 2) (taylorCoeffPolynomial n j) := by
  have h : ∀ k ∈ Finset.range (n + 1), Bounded2 (2 * n + 1)
      (MvPolynomial.C (k.choose j : ℤ) * MvPolynomial.X (some k) * MvPolynomial.X none ^ (k - j) :
        MvPolynomial (Option ℕ) ℤ) := by
    intro k hk
    have hk' : k ≤ n := Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)
    have hc : Bounded2 n (MvPolynomial.C (k.choose j : ℤ) : MvPolynomial (Option ℕ) ℤ) :=
      PolynomialBoundProperties.bounded_c_of_nat_abs_le (by simpa using (Nat.choose_le_two_pow k j).trans (Nat.pow_le_pow_right two_pos hk'))
    have h1 := PolynomialBoundProperties.bounded_mul44 (PolynomialBoundProperties.bounded_mul44 hc (PolynomialBoundProperties.bounded_X (some k)))
      (PolynomialBoundProperties.bounded_pow (PolynomialBoundProperties.bounded_X (σ := Option ℕ) none) (k - j))
    exact PolynomialBoundProperties.polynomial_bound_mono (by omega) h1
  have := PolynomialBoundProperties.bounded_sum14 _ _ h
  exact PolynomialBoundProperties.polynomial_bound_mono (by simp; omega) this

private theorem aeval_shift_coeff_polynomial {M : Type} [Field M] [CharZero M] (p : M[X]) (a : M) (j : ℕ) :
    MvPolynomial.aeval (fun o : Option ℕ => o.elim a p.coeff) (taylorCoeffPolynomial p.natDegree j) = (p.comp (X + C a)).coeff j := by
  rw [coeff_comp_X_add_C, taylorCoeffPolynomial, map_sum]
  simp [mul_comm, mul_left_comm]

private theorem gradedFamily_mono {E : IndependentParameterField} {g g' : ℕ} {ι : Type} [Fintype ι] {w : ι → E.K} (h : g ≤ g') (hw : E.StructuralData g w) :
    E.StructuralData g' w :=
  ⟨hw.1.trans h, hw.2.1.trans h, fun l => algOfSize_mono9 h (hw.2.2 l)⟩

private theorem alg_of_size_div {G : ℕ → ℕ} (hG : Good G) (hA : Size2.ArithmeticSizeBounds G) {E : IndependentParameterField} {g : ℕ} {u v : E.K}
    (hu : AlgOfSize2 g E.y u) (hWitness : AlgOfSize2 g E.y v) : AlgOfSize2 (G (G g)) E.y (u / v) := by
  rw [div_eq_mul_inv]
  exact (hA E (G g) u v⁻¹ (algOfSize_mono9 (hG.lowerTail g).le hu) (hA E g v v hWitness hWitness).2.2.2.1).2.1

private theorem three_mul_add_two_le_growth {G : ℕ → ℕ} (hG : Good G) (x : ℕ) : 3 * x + 2 ≤ G x := by
  refine le_trans ?_ (hG.2 x)
  calc 3 * x + 2 ≤ (x + 2) ^ 2 := by nlinarith
    _ ≤ (x + 2) ^ (x + 2) := Nat.pow_le_pow_right (by omega) (by omega)

private theorem integral_degree_lt_of_mem_adjoin {M : Type} [Field M] [CharZero M] {K₀ : IntermediateField ℚ M} {a c : M} {N : ℕ}
    (hai : IsIntegral K₀ a) (hIndexWeightEq : (minpoly K₀ a).natDegree < N) (hc : c ∈ IntermediateField.adjoin K₀ {a}) :
    IsIntegral K₀ c ∧ (minpoly K₀ c).natDegree < N := by
  have : FiniteDimensional K₀ (IntermediateField.adjoin K₀ {a}) := IntermediateField.adjoin.finiteDimensional hai
  have : Module.Free K₀ (IntermediateField.adjoin K₀ {a}) := Module.Free.of_divisionRing _ _
  refine ⟨(IntermediateField.isIntegral_iff (x := (⟨c, hc⟩ : IntermediateField.adjoin K₀ {a}))).1 (IsIntegral.of_finite K₀ _), ?_⟩
  calc (minpoly K₀ c).natDegree = (minpoly K₀ (⟨c, hc⟩ : IntermediateField.adjoin K₀ {a})).natDegree := by
        rw [IntermediateField.minpoly_eq]
    _ ≤ Module.finrank K₀ (IntermediateField.adjoin K₀ {a}) := minpoly.natDegree_le _
    _ < N := (IntermediateField.adjoin.finrank hai).trans_lt hIndexWeightEq

private theorem derivative_bound_antitone_size {E : IndependentParameterField} {O : ValuationSubring E.K} {strict : Prop} {D : Derivation ℚ E.K E.K}
    {L : Set E.K} {b b' : ℕ} (h : b ≤ b') (hD : DerivativeGrowthOnSizedElements E O strict D L b') : DerivativeGrowthOnSizedElements E O strict D L b :=
  fun f hf hs => hD f hf (algOfSize_mono9 h hs)

private theorem derivative_growth_by_minpoly_degree (simple : valuationSubringPrinciple) (hSeparatedRootCoeffBound : valuationRootStatement) (hNearestRootCriticalPoint : ValuationSubringEstimate) {G : ℕ → ℕ}
    (hG : Good G) (additionLawsExistIff : Size2.BoxEstimates G) (hGrowthAux19 : AlgebraicRootSizeBound G) (hBelowFind : MinimalPolynomialSizeBound G) (E : IndependentParameterField) [IsAlgClosed E.K]
    (O : ValuationSubring E.K) (hO : ∀ q : ℚ, (q : E.K) ∈ O) {g : ℕ} {γ : Type} [Fintype γ] (c : γ → E.K)
    (hc : E.StructuralData g c) (strict : Prop) (D : Derivation ℚ E.K E.K) (n : ℕ) :
    ∀ b, g ≤ b → DerivativeGrowthOnSizedElements E O strict D (gen c) ((G^[5])^[n] b) → ∀ x, AlgOfSize2 b E.y x → IsIntegral (gen c) x →
      (minpoly (gen c) x).natDegree ≤ n → LogDerivBounded O strict D x := by
  classical
  induction n with
  | zero =>
    intro b _ _ x _ hxi hN
    have := minpoly.natDegree_pos hxi
    omega
  | succ n ih =>
  intro b hb hD x hxb hxi hN
  have hL : ∀ k ≤ 5, ∀ f ∈ gen c, AlgOfSize2 (G^[k] b) E.y f → LogDerivBounded O strict D f := by
    intro k hk
    refine derivative_bound_antitone_size ?_ hD
    rw [← Function.iterate_mul]
    exact hG.iterate_growth_le_tower (by nlinarith) le_rfl
  have hD' : DerivativeGrowthOnSizedElements E O strict D (gen c) ((G^[5])^[n] (G^[5] b)) := by
    rwa [← Function.iterate_succ_apply]
  have hGLe : g ≤ G^[5] b := hb.trans (hG.le_growth_iterate 5 b)
  obtain ⟨hDegLe, hcoeff⟩ := hBelowFind E b γ c x (gradedFamily_mono hb hc) hxb hxi.isAlgebraic
  by_cases hx0 : x = 0
  · exact hx0 ▸ log_derivative_bound_zero O strict D
  set K₀ := gen c with hK₀
  set F := (minpoly K₀ x).map (algebraMap K₀ E.K) with hF
  have hFc : ∀ k, AlgOfSize2 (G b) E.y (F.coeff k) := fun k => by
    rw [hF, coeff_map]
    exact hcoeff k
  have hCoeffMem : ∀ k, F.coeff k ∈ K₀ := fun k => by
    rw [hF, coeff_map]
    exact Subtype.prop _
  have hFMonic : F.Monic := (minpoly.monic hxi).map _
  have hFDeg : F.natDegree = (minpoly K₀ x).natDegree := natDegree_map _
  have hXRoot : x ∈ F.roots :=
    (mem_roots hFMonic.ne_zero).2 (by rw [IsRoot, hF, eval_map_algebraMap, minpoly.aeval])
  obtain ⟨R, hRootsEq⟩ : ∃ R, F.roots = x ::ₘ R := ⟨_, (Multiset.cons_erase hXRoot).symm⟩
  have hxR : x ∉ R := by
    have h := nodup_roots ((minpoly.irreducible hxi).separable.map (f := algebraMap K₀ E.K))
    rw [← hF, hRootsEq] at h
    exact (Multiset.nodup_cons.1 h).1
  have hFSplit : F = (X - C x) * (R.map fun y => X - C y).prod := by
    have h := (IsAlgClosed.splits F).eq_prod_roots_of_monic hFMonic
    rwa [hRootsEq, Multiset.map_cons, Multiset.prod_cons] at h
  by_cases hValLe30 : ∀ y ∈ R, O.valuation x ≤ O.valuation (x - y)
  · refine log_derivative_bound_separated_root simple hSeparatedRootCoeffBound O strict D x R hx0 hxR hValLe30 fun i j => ?_
    rw [← hFSplit]
    exact coeff_ratio_bound_of_mem_support O strict D F i j fun _ _ =>
      hL 3 (by norm_num) _ (K₀.div_mem (hCoeffMem i) (hCoeffMem j)) (alg_of_size_div hG additionLawsExistIff.1 (hFc i) (hFc j))
  simp only [not_forall, not_le] at hValLe30
  obtain ⟨y₁, hy1Mem, hy₁⟩ := hValLe30
  obtain ⟨y₀, hy0Mem, hMinVal⟩ := R.toFinset.exists_min_image (fun y => O.valuation (x - y))
    ⟨y₁, Multiset.mem_toFinset.2 hy1Mem⟩
  rw [Multiset.mem_toFinset] at hy0Mem
  have hValLe : ∀ y ∈ R, O.valuation (x - y₀) ≤ O.valuation (x - y) :=
    fun y hy => hMinVal y (Multiset.mem_toFinset.2 hy)
  have hY0NeX : y₀ ≠ x := fun h => hxR (h ▸ hy0Mem)
  have hlt : O.valuation (x - y₀) < O.valuation x := (hValLe y₁ hy1Mem).trans_lt hy₁
  obtain ⟨a, ha, hva⟩ := hNearestRootCriticalPoint E.K O hO x y₀ R hy0Mem hY0NeX hValLe
  rw [← hFSplit] at ha
  have hf1 : (minpoly K₀ x).natDegree ≠ 0 := (minpoly.natDegree_pos hxi).ne'
  have hDerivNe : derivative (minpoly K₀ x) ≠ 0 := derivative_ne_zero.2 hf1
  have hsa : AlgOfSize2 (G^[4] b) E.y a := by
    have hP0 : derivative F ≠ 0 := by
      rw [hF, derivative_map]
      exact (Polynomial.map_ne_zero_iff (algebraMap K₀ E.K).injective).2 hDerivNe
    have hPc : ∀ k, AlgOfSize2 (G^[3] b) E.y ((derivative F).coeff k) := by
      intro k
      rw [coeff_derivative]
      by_cases hk : F.coeff (k + 1) = 0
      · rw [hk, zero_mul]
        exact algOfSize_mono9 (hG.iterate_growth_le_tower (i := 1) (by norm_num) le_rfl) (hk ▸ hFc (k + 1))
      have hDegGe : k + 1 ≤ G b := (le_natDegree_of_ne_zero hk).trans (hFDeg ▸ hDegLe)
      have hm := (additionLawsExistIff.1 E (G b) _ _ (hFc 0) (hFc 0)).2.2.2.2.2 ((k : ℤ) + 1)
        (by have := Nat.lt_two_pow_self (n := G b); omega)
      push_cast at hm
      exact (additionLawsExistIff.1 E (G (G b)) _ _ (algOfSize_mono9 (hG.lowerTail _).le (hFc (k + 1))) hm).2.1
    refine hGrowthAux19 E (G^[3] b) _ a ?_ hP0 ?_ hPc ha
    · exact hc.1.trans (hb.trans (hG.le_growth_iterate 3 b))
    · calc (derivative F).natDegree ≤ F.natDegree := natDegree_derivative_le F |>.trans (Nat.sub_le _ _)
        _ ≤ G^[3] b := hFDeg ▸ hDegLe.trans (hG.iterate_growth_le_tower (i := 1) (by norm_num) le_rfl)
  rw [hF, derivative_map, eval_map_algebraMap] at ha
  have hai : IsIntegral K₀ a := isAlgebraic_iff_isIntegral.1 ⟨_, hDerivNe, ha⟩
  have hDegLt2 : (minpoly K₀ a).natDegree < (minpoly K₀ x).natDegree :=
    (natDegree_le_of_dvd (minpoly.dvd K₀ a ha) hDerivNe).trans_lt (natDegree_derivative_lt hf1)
  have hIH : LogDerivBounded O strict D a :=
    ih (G^[5] b) hGLe hD' a (algOfSize_mono9 (hG.iterate_growth_le_tower (by norm_num) le_rfl) hsa) hai (by omega)
  set shiftedPoly := F.comp (X + C a) with hGProperty
  have hFactorization3 : shiftedPoly = (X - C (x - a)) * ((R.map fun y => y - a).map fun y => X - C y).prod := by
    rw [hGProperty, hFSplit, linear_prod_comp_add_const]
  have hCoeffAdjoin : ∀ i, shiftedPoly.coeff i ∈ IntermediateField.adjoin K₀ {a} := by
    intro i
    have e : shiftedPoly = (((minpoly K₀ x).map (algebraMap K₀ (IntermediateField.adjoin K₀ {a}))).comp
        (X + C (⟨a, IntermediateField.mem_adjoin_simple_self K₀ a⟩ : IntermediateField.adjoin K₀ {a}))).map
          (algebraMap (IntermediateField.adjoin K₀ {a}) E.K) := by
      rw [hGProperty, hF, map_comp, Polynomial.map_map, ← IsScalarTower.algebraMap_eq]
      simp
    rw [e, coeff_map]
    exact Subtype.prop _
  have hsr : ∀ i j, shiftedPoly.coeff j ≠ 0 → AlgOfSize2 (G^[5] b) E.y (shiftedPoly.coeff i / shiftedPoly.coeff j) := by
    intro i j hj
    have hw : ∀ l, AlgOfSize2 (G^[4] b) E.y ((fun o : Option ℕ => o.elim a F.coeff) l) := by
      rintro (_ | k)
      · exact hsa
      · exact algOfSize_mono9 (hG.iterate_growth_le_tower (i := 1) (by norm_num) le_rfl) (hFc k)
    have hBoundAll : ∀ k, Bounded2 (G^[4] b) (taylorCoeffPolynomial F.natDegree k) := by
      intro k
      refine PolynomialBoundProperties.polynomial_bound_mono ?_ (bounded_shift_coeff_polynomial _ k)
      calc 3 * F.natDegree + 2 ≤ 3 * G b + 2 := by rw [hFDeg]; omega
        _ ≤ G (G b) := three_mul_add_two_le_growth hG _
        _ ≤ G^[4] b := hG.iterate_growth_le_tower (i := 2) (by norm_num) le_rfl
    refine (additionLawsExistIff.2.1 E (G^[4] b) (Option ℕ)).1 _ _ hw ⟨_, _, hBoundAll i, hBoundAll j, ?_, ?_⟩
    · rw [aeval_shift_coeff_polynomial]
      exact hj
    · rw [aeval_shift_coeff_polynomial, aeval_shift_coeff_polynomial, mul_div_cancel₀ _ hj]
  have hSubNeZero : x - a ≠ 0 := by
    intro h
    rw [h, map_zero] at hva
    exact sub_ne_zero.2 hY0NeX.symm ((Valuation.zero_iff _).1 hva.symm)
  refine log_derivative_bound_of_close O strict D x a hx0 (hva.trans_lt hlt) ?_ hIH
  refine log_derivative_bound_separated_root simple hSeparatedRootCoeffBound O strict D (x - a) (R.map fun y => y - a) hSubNeZero ?_ ?_ fun i j => ?_
  · intro h
    obtain ⟨y, hy, hya⟩ := Multiset.mem_map.1 h
    exact hxR (by rwa [sub_left_inj.1 hya] at hy)
  · intro y' hy'
    obtain ⟨y, hy, rfl⟩ := Multiset.mem_map.1 hy'
    rw [sub_sub_sub_cancel_right, hva]
    exact hValLe y hy
  · rw [← hFactorization3]
    refine coeff_ratio_bound_of_mem_support O strict D shiftedPoly i j fun _ hj => ?_
    have hmem := (IntermediateField.adjoin K₀ {a}).div_mem (hCoeffAdjoin i) (hCoeffAdjoin j)
    obtain ⟨hri, hIndexBound⟩ := integral_degree_lt_of_mem_adjoin hai hDegLt2 hmem
    exact ih (G^[5] b) hGLe hD' _ (hsr i j (mem_support_iff.1 hj)) hri (by omega)

theorem algebraic_derivative_growth_reduction : AlgebraicDerivativeGrowthReduction := by
  intro simple hSeparatedRootCoeffBound hNearestRootCriticalPoint G G' hGroupData additionLawsExistIff hGrowthAux19 hBelowFind E _ O g γ _ c hO hc strict D hD x hx hxs
  have hG : Good G := hGroupData.1
  have hxi : IsIntegral (gen c) x := hx.isIntegral
  have hN := (hBelowFind E g γ c x hc hxs hx).1
  refine derivative_growth_by_minpoly_degree simple hSeparatedRootCoeffBound hNearestRootCriticalPoint hG additionLawsExistIff hGrowthAux19 hBelowFind E O hO c hc strict D (G g) g le_rfl
    (derivative_bound_antitone_size ?_ hD) x hxs hxi hN
  rw [← Function.iterate_mul]
  calc G^[5 * G g] g ≤ jump2 G g := by
        refine hG.iterate_le_jump ?_
        refine hG.up (hG.val_prod_le_add (i := 2) (le_trans (by norm_num) (hG.thousand_le_iterate g))
          (hG.iterate_growth_le_tower (i := 1) (by norm_num) le_rfl)) (by norm_num)
    _ ≤ G' g := by simpa using hGroupData.2 g

end ArithmeticCore.V.Main7.HeightTransfer2
