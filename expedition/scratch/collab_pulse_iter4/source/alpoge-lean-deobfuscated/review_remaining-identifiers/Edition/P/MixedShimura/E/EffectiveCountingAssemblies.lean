/- Reading edition
Combines an effective Siegel lemma, Lie and Jacobi structural statements, projection
bounds and positivity input to derive curve counting, lattice spanning, uniform entry
bounds and Gram-type estimates.
-/

import P.Siegel.L.LieCoreAndCongruenceStatements
import P.AdditionalResults.E.EffectiveMatrixAndLieAlgebraBounds
import P.MixedShimura.B.BoundedIntegerMatrixCounting
import P.MixedShimura.I.IntegerMatrixEntryBounds
import P.MixedShimura.K.KroneckerPackingEquivalence
import P.MixedShimura.S.SpanDivisibilityAndOrbitDivisibility
import P.MixedShimura.T.TowerBoundedIntermediateStatements
import P.MixedShimura.E.EffectiveExponentBounds
set_option autoImplicit false
noncomputable section
section
namespace MixedShimura2.IntegralBounds
open Matrix MixedShimura2.Special2.MainReduction3
theorem analytic_curve_counting_of_siegel (hC : MixedShimura2.EffectiveSiegelLemmaStatement) : AnalyticCurveCounting := by
  intro m n _ _ R₀ hR₀ hd₀
  classical
  obtain ⟨e₁, k₁, he₁⟩ := hC (m × n) R₀ hR₀ (by rwa [Fintype.card_prod])
  set d := Fintype.card m * Fintype.card n with hd
  refine ⟨e₁ + 2 * d * d + 1, (by
    have exists_injective_family_of_distinct_fibers := fun j => GrowthBounds.Le.pairSub (j := j) (GrowthBounds.up (k := 10) k₁)
    have b1 := fun j => GrowthBounds.Le.pairSub (j := j) (GrowthBounds.le_E_of_le 10 hd₀)
    refine GrowthBounds.up (GrowthBounds.le_E_succ_of_Le (k := 10) hR₀ ?_)
    repeat' first
      | with_reducible exact exists_injective_family_of_distinct_fibers _
      | with_reducible exact b1 _
      | with_reducible apply GrowthBounds.Le.add
      | with_reducible apply GrowthBounds.Le.mul
      | with_reducible apply GrowthBounds.Le.pow
      | with_reducible apply GrowthBounds.Le.factorial3
      | with_reducible apply GrowthBounds.Le.max
      | with_reducible apply GrowthBounds.AbsLe.nat_ceil_le
      | with_reducible apply GrowthBounds.AbsLe.splitting_map
      | with_reducible apply GrowthBounds.AbsLe.add
      | with_reducible apply GrowthBounds.AbsLe.mul
      | with_reducible apply GrowthBounds.AbsLe.pow
      | with_reducible apply GrowthBounds.AbsLe.max
      | (apply GrowthBounds.Le.of_nat2; decide)
      | (apply GrowthBounds.AbsLe.of_nat2; norm_num; done)), fun N => ⟨?_, ?_⟩⟩
  · refine ⟨(Fintype.piFinset fun _ : Fin d => boundedIntMatrices (m := m) (n := n) N).image
      (fun f => Submodule.span ℚ (Set.range fun k => (f k).map (Int.cast : ℤ → ℚ))), ?_, ?_⟩
    · calc _ ≤ (Fintype.piFinset fun _ : Fin d => boundedIntMatrices (m := m) (n := n) N).card := Finset.card_image_le
        _ = (boundedIntMatrices (m := m) (n := n) N).card ^ d := by simp [Fintype.card_piFinset]
        _ ≤ ((N + 2) ^ (2 * d)) ^ d := by gcongr; exact card_boundedIntMatrices_le N
        _ = (N + 2) ^ (2 * d * d) := by rw [← pow_mul]
        _ ≤ (N + 2) ^ (e₁ + 2 * d * d + 1) := Nat.pow_le_pow_right (by omega) (by omega)
    · intro U hU
      let F := (boundedIntMatrices (m := m) (n := n) N).filter (fun B => B.map (Int.cast : ℤ → ℚ) ∈ U)
      let v : F → Matrix m n ℚ := fun B => B.1.map (Int.cast : ℤ → ℚ)
      have hUEqSpan : U = Submodule.span ℚ (Set.range v) := by
        apply le_antisymm
        · refine hU.trans (Submodule.span_mono ?_)
          rintro A ⟨hA, B, hB, rfl⟩
          exact ⟨⟨B, Finset.mem_filter.2 ⟨mem_boundedIntMatrices.2 hB, hA⟩⟩, rfl⟩
        · rw [Submodule.span_le]; rintro _ ⟨B, rfl⟩; exact (Finset.mem_filter.1 B.2).2
      obtain ⟨b, hbv, hbs, hLinearIndependent⟩ := exists_linearIndependent ℚ (Set.range v)
      have hBFinite : b.Finite := (Set.finite_range v).subset hbv
      letI : Fintype b := hBFinite.fintype
      let bs := b.toFinset
      have hfr : Module.finrank ℚ (Matrix m n ℚ) = d := by
        first
          | simp [hd, Module.finrank_matrix]
          | simp [hd, Module.finrank_pi, Module.finrank_fintype_fun_eq_card]
      have hcard : bs.card ≤ d := by
        rw [← hfr]
        first
          | exact (finrank_span_set_eq_card hLinearIndependent).symm.le.trans (Submodule.finrank_le _)
          | exact (finrank_span_set_eq_card (s := b) hLinearIndependent).symm.le.trans (Submodule.finrank_le _)
      let l := bs.toList
      have hl : l.length = bs.card := Finset.length_toList bs
      let lift : Matrix m n ℚ → Matrix m n ℤ := fun A => if h : ∃ B : F, v B = A then (Classical.choose h).1 else 0
      have hLiftMem : ∀ A, lift A ∈ boundedIntMatrices (m := m) (n := n) N := by
        intro A; simp only [lift]; split_ifs with h
        · exact (Finset.mem_filter.1 (Classical.choose h).2).1
        · exact mem_boundedIntMatrices.2 (by simp)
      have hLiftMapEq : ∀ A ∈ b, (lift A).map (Int.cast : ℤ → ℚ) = A := by
        intro A hA
        have h : ∃ B : F, v B = A := hbv hA
        simp only [lift, dif_pos h]; exact Classical.choose_spec h
      let f : Fin d → Matrix m n ℤ := fun k => if h : k.val < l.length then lift (l[k.val]'h) else 0
      have hFMem : ∀ k, f k ∈ boundedIntMatrices (m := m) (n := n) N := by
        intro k; simp only [f]; split_ifs
        · exact hLiftMem _
        · exact mem_boundedIntMatrices.2 (by simp)
      have hrange : ∀ k, (f k).map (Int.cast : ℤ → ℚ) = 0 ∨ (f k).map (Int.cast : ℤ → ℚ) ∈ b := by
        intro k; simp only [f]; split_ifs with h
        · right
          have hm : l[k.val]'h ∈ b := by
            have : l[k.val]'h ∈ bs := (Finset.mem_toList).1 (List.getElem_mem h)
            exact Set.mem_toFinset.1 this
          rw [hLiftMapEq _ hm]; exact hm
        · left; simp
      have hsurj : ∀ A ∈ b, ∃ k, (f k).map (Int.cast : ℤ → ℚ) = A := by
        intro A hA
        have hAMemList : A ∈ l := Finset.mem_toList.2 (Set.mem_toFinset.2 hA)
        obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hAMemList
        refine ⟨⟨i, by omega⟩, ?_⟩
        simp only [f, dif_pos hi]
        exact hLiftMapEq _ hA
      refine Finset.mem_image.2 ⟨f, Fintype.mem_piFinset.2 hFMem, ?_⟩
      apply le_antisymm
      · rw [Submodule.span_le]; rintro _ ⟨k, rfl⟩
        show (f k).map (Int.cast : ℤ → ℚ) ∈ U
        rcases hrange k with h0 | hb
        · rw [h0]; exact U.zero_mem
        · rw [hUEqSpan, ← hbs]; exact Submodule.subset_span hb
      · rw [hUEqSpan, ← hbs]; apply Submodule.span_mono
        intro A hA; obtain ⟨k, hk⟩ := hsurj A hA; exact ⟨k, hk⟩
  · intro U x hU hx
    let ι := {B : Matrix m n ℤ // B ∈ boundedIntMatrices (m := m) (n := n) N ∧ B.map (Int.cast : ℤ → ℚ) ∈ U}
    let A : ι → m × n → ℤ := fun B k => B.1 k.1 k.2
    obtain ⟨hZeroCase, -⟩ := he₁ ι N A (fun _ => 0) (fun i => ⟨by simp, fun k => (mem_boundedIntMatrices.1 i.2.1) k.1 k.2⟩)
    have hq : U.mkQ x ≠ 0 := by
      rw [Submodule.mkQ_apply, Ne, Submodule.Quotient.mk_eq_zero]; exact hx
    obtain ⟨φ, hφ⟩ : ∃ φ : Module.Dual ℚ (Matrix m n ℚ ⧸ U), φ (U.mkQ x) ≠ 0 := by
      by_contra h; push_neg at h; exact hq ((Module.forall_dual_apply_eq_zero_iff ℚ _).1 h)
    let f : Module.Dual ℚ (Matrix m n ℚ) := φ.comp U.mkQ
    have hfU : ∀ y ∈ U, f y = 0 := by
      intro y hy
      simp only [f, LinearMap.comp_apply, Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero U).2 hy, map_zero]
    let coeffVector : m × n → ℚ := fun k => f (single k.1 k.2 1)
    have hyk : ∀ i, ∑ k, (A i k : ℚ) * coeffVector k = 0 := by
      intro i
      have h := dual_eq_sum_single2 f (i.1.map (Int.cast : ℤ → ℚ))
      simp only [Matrix.map_apply] at h
      rw [Fintype.sum_prod_type]
      simp only [A, coeffVector]
      rw [← h]; exact hfU _ i.2.2
    have hKernelCondition := hZeroCase coeffVector hyk
    by_contra hno
    push_neg at hno
    have hVectorSpan : ∀ y ∈ Submodule.span ℚ {y | ∃ z : m × n → ℤ, (∀ k, |z k| ≤ ((N : ℤ) + 2) ^ e₁) ∧
        (∀ i, ∑ k, A i k * z k = 0) ∧ y = fun k => (z k : ℚ)}, ∑ k, y k * x k.1 k.2 = 0 := by
      intro y hy
      induction hy using Submodule.span_induction with
      | mem y hy =>
        obtain ⟨z, hzb, hZCondition, rfl⟩ := hy
        let l : Matrix m n ℤ := fun a b => z (a, b)
        have hMatrixBound : Siegel2.uniformHeightOrSubspace.Control (((N : ℝ) + 2) ^ (e₁ + 2 * d * d + 1)) l := by
          intro a b
          have h1 : (|z (a, b)| : ℝ) ≤ ((N : ℝ) + 2) ^ e₁ := by exact_mod_cast hzb (a, b)
          have h2 : ((N : ℝ) + 2) ^ e₁ ≤ ((N : ℝ) + 2) ^ (e₁ + 2 * d * d + 1) :=
            pow_le_pow_right₀ (by linarith [(Nat.cast_nonneg N : (0 : ℝ) ≤ N)]) (by omega)
          simp only [l, Int.norm_eq_abs]; push_cast; linarith
        have hMatrixSpan : ∀ y ∈ Submodule.span ℚ {A ∈ U | ∃ B : Matrix m n ℤ, (∀ i j, |B i j| ≤ N) ∧
            B.map (Int.cast : ℤ → ℚ) = A}, prob l y = 0 := by
          intro y hy
          induction hy using Submodule.span_induction with
          | mem y hy =>
            obtain ⟨hyU, B, hB, rfl⟩ := hy
            have h0 := hZCondition ⟨B, mem_boundedIntMatrices.2 hB, hyU⟩
            simp only [A] at h0
            have : prob l (B.map (Int.cast : ℤ → ℚ)) = ((∑ k, B k.1 k.2 * z k : ℤ) : ℚ) := by
              simp [prob, l, Fintype.sum_prod_type, mul_comm]
            rw [this, h0]; simp
          | zero => simp [prob]
          | add y₁ y₂ _ _ h₁ h₂ => rw [baseChange_add2, h₁, h₂, add_zero]
          | smul c y _ h => rw [pairing_smul_right7, h, mul_zero]
        have hpx : prob l x = 0 := by
          by_contra hNonzero
          obtain ⟨y, hy, hy'⟩ := hno l hMatrixBound hNonzero
          exact hy' (hMatrixSpan y (hU hy))
        have hsum : ∑ k, (z k : ℚ) * x k.1 k.2 = prob l x := by simp [prob, l, Fintype.sum_prod_type]
        show ∑ k, (z k : ℚ) * x k.1 k.2 = 0
        rw [hsum]; exact hpx
      | zero => simp
      | add y₁ y₂ _ _ h₁ h₂ =>
        rw [show ∑ k, (y₁ + y₂) k * x k.1 k.2 = ∑ k, y₁ k * x k.1 k.2 + ∑ k, y₂ k * x k.1 k.2 by
          simp [add_mul, Finset.sum_add_distrib], h₁, h₂, add_zero]
      | smul c y _ h =>
        rw [show ∑ k, (c • y) k * x k.1 k.2 = c * ∑ k, y k * x k.1 k.2 by
          simp [Finset.mul_sum, mul_assoc], h, mul_zero]
    have h1 := hVectorSpan coeffVector hKernelCondition
    have hfx : f x = ∑ k, coeffVector k * x k.1 k.2 := by
      rw [dual_eq_sum_single2 f x, Fintype.sum_prod_type]; simp only [coeffVector]; simp [mul_comm]
    apply hφ
    change f x = 0
    rw [hfx]; exact h1
end MixedShimura2.IntegralBounds
end
section
namespace MixedShimura2.IntegralBounds
open Matrix MixedShimura2 Siegel2
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}
theorem lattice_span_of_lie_and_jacobi (h1 : MixedShimura2.LieBlockAlgebraStatement) (h2 : MixedShimura2.JacobiGroupLiftStatement) : MixedShimura2.Special2.MainReduction3.EffectiveLatticeSpanStatement := by
  intro g r R₀ hF₀
  have hRatSpec := (h1 g r).1 ℚ
  have hMkSpec := (h1 g r).2.2.2
  obtain ⟨-, hAddSpec, hZeroSpec⟩ := (h2 g r).1 ℚ
  have hToSubmoduleZero : toSubmodule2 (0 : ℚ) (0 : MatrixFamily g ℚ) (0 : IsPowerProductForm g r ℚ) 0 = 0 := by
    have := (hRatSpec 0 0 1 0 0 0 0 0 0).1; simpa using this
  have hSmulToSubmodule : ∀ (t c : ℚ) (a : MatrixFamily g ℚ) (v : IsPowerProductForm g r ℚ) (S : ReducedFourVertexData r ℚ), t • toSubmodule2 c a v S = toSubmodule2 (t * c) (t • a) (t • v) (t • S) := by
    intro t c a v S
    have := (hRatSpec 0 c t 0 a 0 v 0 S).1; rw [hToSubmoduleZero, zero_add] at this; simpa using this
  have hAddToSubmodule : ∀ (c c' : ℚ) (a a' : MatrixFamily g ℚ) (v v' : IsPowerProductForm g r ℚ) (S S' : ReducedFourVertexData r ℚ), toSubmodule2 c a v S + toSubmodule2 c' a' v' S' = toSubmodule2 (c + c') (a + a') (v + v') (S + S') := by
    intro c c' a a' v v' S S'
    have := (hRatSpec c c' 1 a a' v v' S S').1; simpa using this
  set C := 2 * (g + r) + 2 with hC
  refine ⟨(C + 1) * 8, (by
    have exists_injective_family_of_distinct_fibers := fun j => GrowthBounds.Le.pairSub (j := j) (GrowthBounds.le_E_of_le 0 hF₀.s)
    refine GrowthBounds.up (GrowthBounds.le_E_succ_of_Le (k := 0) hF₀.hundred_le_lam ?_)
    rw [hC]
    repeat' first
      | with_reducible exact exists_injective_family_of_distinct_fibers _
      | with_reducible apply GrowthBounds.Le.add
      | with_reducible apply GrowthBounds.Le.mul
      | with_reducible apply GrowthBounds.Le.pow
      | with_reducible apply GrowthBounds.Le.factorial3
      | with_reducible apply GrowthBounds.Le.max
      | with_reducible apply GrowthBounds.AbsLe.nat_ceil_le
      | with_reducible apply GrowthBounds.AbsLe.splitting_map
      | with_reducible apply GrowthBounds.AbsLe.add
      | with_reducible apply GrowthBounds.AbsLe.mul
      | with_reducible apply GrowthBounds.AbsLe.pow
      | with_reducible apply GrowthBounds.AbsLe.max
      | (apply GrowthBounds.Le.of_nat2; decide)
      | (apply GrowthBounds.AbsLe.of_nat2; norm_num; done)), ?_, ?_⟩
  ·
    intro N q V₀ S₀ 𝔥 vectorSpace L 𝔮 hG
    obtain ⟨hqPos3, hqLeN, -, hVEntryBound, hSEntryBound, hSpec, hMemIff15, hCompat48, hBLe, hL⟩ := hG
    set Y : ℤ := (C : ℤ) * ((N : ℤ) + 2) with hY
    have hNPos7 : (0 : ℤ) ≤ N := Nat.cast_nonneg N
    have hTwoLeC5 : (2 : ℤ) ≤ C := by simp [hC]; omega
    have hYNonneg : 0 ≤ Y := by positivity
    have hOneLeY : 1 ≤ Y := by nlinarith
    have hTwoLeY : 2 ≤ Y := by nlinarith
    have hNLeY : (N : ℤ) ≤ Y := by nlinarith
    have hCastQLeN : (q : ℤ) ≤ N := by exact_mod_cast hqLeN
    have hCastQPos : (0 : ℤ) < q := by exact_mod_cast hqPos3
    have hTwiceNLeY : 2 * (N : ℤ) ≤ Y := by nlinarith
    have hTwiceGAddOneLeY : (2 * g + 1 : ℤ) ≤ Y := by simp only [hY, hC]; push_cast; nlinarith
    have hcard : (Fintype.card (SymplecticIndex g) : ℤ) ≤ Y := by
      simp only [SymplecticIndex, Fintype.card_sum, Fintype.card_fin]; simp only [hY, hC]; push_cast; nlinarith
    have hJBound : entriesBoundedBy2 (Y ^ 0) (J (Fin g) ℤ) := by rw [pow_zero]; exact entriesBoundedBy_J
    have hVZeroBound : entriesBoundedBy2 (Y ^ 1) V₀ := fun i j => by rw [pow_one]; exact (hVEntryBound i j).trans hNLeY
    have hSZeroBound : entriesBoundedBy2 (Y ^ 1) S₀ := fun i j => by rw [pow_one]; exact (hSEntryBound i j).trans hNLeY
    have hRatQNeZero : (q : ℚ) ≠ 0 := by exact_mod_cast hqPos3.ne'
    set b : IsPowerProductForm g r ℚ := MixedShimura2.Special2.MainReduction3.rationalMatrixQuotient q V₀ with hb
    set c : ReducedFourVertexData r ℚ := MixedShimura2.Special2.MainReduction3.rationalMatrixQuotient q S₀ with hc
    have hCastVEqSmul : V₀.map (Int.cast : ℤ → ℚ) = (q : ℚ) • b := by
      rw [hb, MixedShimura2.Special2.MainReduction3.rationalMatrixQuotient, smul_smul, mul_inv_cancel₀ hRatQNeZero, one_smul]
    have hSc : S₀.map (Int.cast : ℤ → ℚ) = (q : ℚ) • c := by
      rw [hc, MixedShimura2.Special2.MainReduction3.rationalMatrixQuotient, smul_smul, mul_inv_cancel₀ hRatQNeZero, one_smul]
    obtain ⟨-, hLiftMul, hconj⟩ := hZeroSpec 1 (one_mem _) b c
    have hLiftMulNeg : jacobiBlockMatrix 1 b c * jacobiBlockMatrix 1 (-b) (-c) = 1 := by
      rw [hLiftMul]; simp [scaledBoxBudget, hAddSpec]
    have hNegLiftMul : jacobiBlockMatrix 1 (-b) (-c) * jacobiBlockMatrix 1 b c = 1 := by
      obtain ⟨-, hNegLiftMulSpec, -⟩ := hZeroSpec 1 (one_mem _) (-b) (-c)
      rw [hNegLiftMulSpec]; simp [scaledBoxBudget, hAddSpec]
    have hinv : (jacobiBlockMatrix 1 b c)⁻¹ = jacobiBlockMatrix 1 (-b) (-c) := Matrix.inv_eq_right_inv hLiftMulNeg
    have hφ : ∀ (t : ℚ) (a : MatrixFamily g ℚ) (v : IsPowerProductForm g r ℚ) (S : ReducedFourVertexData r ℚ), IsInfinitesimallySymplectic a → jacobiBlockMatrix 1 b c * toSubmodule2 t a v S * (jacobiBlockMatrix 1 b c)⁻¹ =
        toSubmodule2 t a (v - a * b + t • b) (S + scaledBoxBudget b v - (2 : ℚ)⁻¹ • scaledBoxBudget b (a * b) + (2 * t) • c) := by
      intro t a v S ha
      rw [hconj t a v S ha, Matrix.mul_assoc, hinv, hLiftMulNeg, Matrix.mul_one]
      simp
    have hMkMembership := (hMkSpec true 𝔥 vectorSpace L hSpec).1
    have hToSubmoduleMem : ∀ (t : ℚ) (a : MatrixFamily g ℚ) (v : IsPowerProductForm g r ℚ) (S : ReducedFourVertexData r ℚ), a ∈ 𝔥 → v ∈ vectorSpace → S ∈ L →
        jacobiBlockMatrix 1 b c * toSubmodule2 t a v S * (jacobiBlockMatrix 1 b c)⁻¹ ∈ 𝔮.toSubmodule := by
      intro t a v S ha hWitness hS
      exact (hMemIff15 _).1 ((hMkMembership _).2 ⟨t, by simp, a, ha, v, hWitness, S, hS, rfl⟩)
    have hSmallPowerBound : ∀ {k : ℕ} (M : MatrixFamily (g + r) ℤ), k ≤ 8 → entriesBoundedBy2 (Y ^ k) M →
        ∀ i j, |M i j| ≤ (((N + 2) ^ ((C + 1) * 8) : ℕ) : ℤ) :=
      fun M hk h i j => (h i j).trans (card_pow_le_bound g r N hk)
    have hConjAdd : ∀ P Q : MatrixFamily (g + r) ℚ, jacobiBlockMatrix 1 b c * (P + Q) * (jacobiBlockMatrix 1 b c)⁻¹ =
        jacobiBlockMatrix 1 b c * P * (jacobiBlockMatrix 1 b c)⁻¹ + jacobiBlockMatrix 1 b c * Q * (jacobiBlockMatrix 1 b c)⁻¹ := by
      intro P Q; simp [Matrix.mul_add, Matrix.add_mul]
    have conj_smul : ∀ (t : ℚ) (P : MatrixFamily (g + r) ℚ), jacobiBlockMatrix 1 b c * (t • P) * (jacobiBlockMatrix 1 b c)⁻¹ =
        t • (jacobiBlockMatrix 1 b c * P * (jacobiBlockMatrix 1 b c)⁻¹) := by
      intro t P; simp [Matrix.mul_smul, Matrix.smul_mul]
    have hConjZero : jacobiBlockMatrix 1 b c * (0 : MatrixFamily (g + r) ℚ) * (jacobiBlockMatrix 1 b c)⁻¹ = 0 := by simp
    intro A hA
    have hConjCancel : jacobiBlockMatrix 1 b c * (jacobiBlockMatrix 1 (-b) (-c) * A * jacobiBlockMatrix 1 b c) * (jacobiBlockMatrix 1 b c)⁻¹ = A := by
      rw [hinv]; simp only [← Matrix.mul_assoc]; rw [hLiftMulNeg, Matrix.one_mul, Matrix.mul_assoc, hLiftMulNeg, Matrix.mul_one]
    have hInvConjMem : jacobiBlockMatrix 1 (-b) (-c) * A * jacobiBlockMatrix 1 b c ∈ mk true 𝔥 vectorSpace L := (hMemIff15 _).2 (by rw [hConjCancel]; exact hA)
    obtain ⟨t, -, a, ha, v, hWitness, S, hS, hXe⟩ := (hMkMembership _).1 hInvConjMem
    have hToSubmoduleDecomp : toSubmodule2 t a v S = t • toSubmodule2 1 0 0 0 + toSubmodule2 0 a 0 0 + toSubmodule2 0 0 v 0 + toSubmodule2 0 0 0 S := by
      rw [hSmulToSubmodule, hAddToSubmodule, hAddToSubmodule, hAddToSubmodule]; simp
    rw [← hConjCancel, hXe, hToSubmoduleDecomp, hConjAdd, hConjAdd, hConjAdd, conj_smul]
    refine Submodule.add_mem _ (Submodule.add_mem _ (Submodule.add_mem _ (Submodule.smul_mem _ _ ?_) ?_) ?_) ?_
    ·
      refine mem_span_bounded_integer (q : ℚ) hRatQNeZero (hToSubmoduleMem 1 0 0 0 𝔥.zero_mem vectorSpace.zero_mem L.zero_mem) (intLieBlockMatrix q 0 V₀ ((2 : ℤ) • S₀)) ?_ ?_
      · have hTwiceSBound : entriesBoundedBy2 (Y ^ 2) ((2 : ℤ) • S₀) := entriesBoundedBy_smul_pow hYNonneg 2 (by rw [pow_one]; norm_num; linarith) hSZeroBound
        refine hSmallPowerBound _ (show 3 ≤ 8 by norm_num) (intLieBlockMatrix_bounded hYNonneg hTwiceGAddOneLeY ?_ (entriesBoundedBy_zero2 (pow_nonneg hYNonneg 2)) (entriesBoundedBy_pow_mono hOneLeY hVZeroBound (by norm_num)) hTwiceSBound)
        rw [abs_of_pos hCastQPos]; nlinarith
      · rw [intLieBlockMatrix_map, hφ 1 0 0 0 infinitesimallySymplectic_zero, hSmulToSubmodule, hCastVEqSmul, intCast_map_smul, hSc]
        congr 1 <;> simp [scaledBoxBudget] <;> module
    ·
      refine linear_map_mem_of_span _ (fun a => jacobiBlockMatrix 1 b c * toSubmodule2 0 a 0 0 * (jacobiBlockMatrix 1 b c)⁻¹) _ ?_ ?_ ?_ ?_ a (hCompat48 ha)
      · beta_reduce; rw [hToSubmoduleZero]; exact hConjZero
      · intro x y; beta_reduce; rw [← hConjAdd, hAddToSubmodule]; simp
      · intro s x; beta_reduce; rw [← conj_smul, hSmulToSubmodule]; simp
      rintro a₀ ⟨ha₀, A₀, hA₀, rfl⟩
      have hAZeroBound : entriesBoundedBy2 (Y ^ 1) A₀ := fun i j => by rw [pow_one]; exact (hA₀ i j).trans hNLeY
      refine mem_span_bounded_integer (2 * (q : ℚ) ^ 2) (by positivity) (hToSubmoduleMem 0 _ 0 0 ha₀ vectorSpace.zero_mem L.zero_mem)
        (intLieBlockMatrix 0 ((2 * (q : ℤ) ^ 2) • A₀) (-((2 * (q : ℤ)) • (A₀ * V₀))) (-intAntisymmPairing V₀ (A₀ * V₀))) ?_ ?_
      · have hAVBound : entriesBoundedBy2 (Y ^ 3) (A₀ * V₀) := entriesBoundedBy_mul_pow hYNonneg hcard hAZeroBound hVZeroBound
        have hBounded21 : entriesBoundedBy2 (Y ^ 7) ((2 * (q : ℤ) ^ 2) • A₀) := entriesBoundedBy_pow_mono hOneLeY (entriesBoundedBy_smul_pow hYNonneg _ (by
          rw [abs_of_pos (by positivity)]; nlinarith) hAZeroBound : entriesBoundedBy2 (Y ^ (2 + 1)) _) (by norm_num)
        have h2' : entriesBoundedBy2 (Y ^ 7) (-((2 * (q : ℤ)) • (A₀ * V₀))) := entriesBoundedBy_neg (entriesBoundedBy_pow_mono hOneLeY (entriesBoundedBy_smul_pow hYNonneg _ (by
          rw [pow_one, abs_of_pos (by positivity)]; nlinarith) hAVBound : entriesBoundedBy2 (Y ^ (1 + 3)) _) (by norm_num))
        have hNotMemPow : entriesBoundedBy2 (Y ^ 6) ((A₀ * V₀)ᵀ * J (Fin g) ℤ * V₀) :=
          entriesBoundedBy_mul_pow hYNonneg hcard (entriesBoundedBy_mul_pow hYNonneg hcard (entriesBoundedBy_transpose hAVBound) hJBound) hVZeroBound
        have hProductBound15 : entriesBoundedBy2 (Y ^ 6) (V₀ᵀ * J (Fin g) ℤ * (A₀ * V₀)) :=
          entriesBoundedBy_mul_pow hYNonneg hcard (entriesBoundedBy_mul_pow hYNonneg hcard (entriesBoundedBy_transpose hVZeroBound) hJBound) hAVBound
        have hNegPairingBound : entriesBoundedBy2 (Y ^ 7) (-intAntisymmPairing V₀ (A₀ * V₀)) := entriesBoundedBy_neg (entriesBoundedBy_sub_pow hTwoLeY hNotMemPow hProductBound15)
        exact hSmallPowerBound _ (show 8 ≤ 8 by norm_num) (intLieBlockMatrix_bounded hYNonneg hTwiceGAddOneLeY (by simp; positivity) hBounded21 h2' hNegPairingBound)
      · rw [intLieBlockMatrix_map, hφ 0 _ 0 0 (hSpec.1 _ ha₀), hSmulToSubmodule, intCast_map_smul, intCast_map_neg, intCast_map_smul, intCast_map_mul3, intCast_map_neg,
          intAntisymmPairing_map, intCast_map_mul3, hCastVEqSmul]
        congr 1
        · simp
        · push_cast; rfl
        · erw [Matrix.mul_smul]; push_cast; module
        · erw [Matrix.mul_smul]; rw [antisymmPairing_smul, antisymmPairing_zero_right]; push_cast; module
    ·
      refine linear_map_mem_of_span _ (fun v => jacobiBlockMatrix 1 b c * toSubmodule2 0 0 v 0 * (jacobiBlockMatrix 1 b c)⁻¹) _ ?_ ?_ ?_ ?_ v (hBLe hWitness)
      · beta_reduce; rw [hToSubmoduleZero]; exact hConjZero
      · intro x y; beta_reduce; rw [← hConjAdd, hAddToSubmodule]; simp
      · intro s x; beta_reduce; rw [← conj_smul, hSmulToSubmodule]; simp
      rintro v₁ ⟨hv₁, V₁, hV₁, rfl⟩
      have hVOneBound : entriesBoundedBy2 (Y ^ 1) V₁ := fun i j => by rw [pow_one]; exact (hV₁ i j).trans hNLeY
      refine mem_span_bounded_integer (q : ℚ) hRatQNeZero (hToSubmoduleMem 0 0 _ 0 𝔥.zero_mem hv₁ L.zero_mem) (intLieBlockMatrix 0 0 ((q : ℤ) • V₁) (intAntisymmPairing V₀ V₁)) ?_ ?_
      · have hBounded21 : entriesBoundedBy2 (Y ^ 5) ((q : ℤ) • V₁) := entriesBoundedBy_pow_mono hOneLeY (entriesBoundedBy_smul_pow hYNonneg _ (by
          rw [pow_one, abs_of_pos hCastQPos]; linarith) hVOneBound : entriesBoundedBy2 (Y ^ (1 + 1)) _) (by norm_num)
        have hNotMemPow : entriesBoundedBy2 (Y ^ 4) (V₁ᵀ * J (Fin g) ℤ * V₀) := entriesBoundedBy_mul_pow hYNonneg hcard (entriesBoundedBy_mul_pow hYNonneg hcard (entriesBoundedBy_transpose hVOneBound) hJBound) hVZeroBound
        have hProductBound15 : entriesBoundedBy2 (Y ^ 4) (V₀ᵀ * J (Fin g) ℤ * V₁) := entriesBoundedBy_mul_pow hYNonneg hcard (entriesBoundedBy_mul_pow hYNonneg hcard (entriesBoundedBy_transpose hVZeroBound) hJBound) hVOneBound
        exact hSmallPowerBound _ (show 6 ≤ 8 by norm_num) (intLieBlockMatrix_bounded hYNonneg hTwiceGAddOneLeY (by simp; positivity) (entriesBoundedBy_zero2 (pow_nonneg hYNonneg 5)) hBounded21
          (entriesBoundedBy_sub_pow hTwoLeY hNotMemPow hProductBound15))
      · rw [intLieBlockMatrix_map, hφ 0 0 _ 0 infinitesimallySymplectic_zero, hSmulToSubmodule, intCast_map_smul, intAntisymmPairing_map, hCastVEqSmul]
        congr 1
        · simp
        · simp
        · simp
        · rw [← one_smul ℚ (V₁.map (Int.cast : ℤ → ℚ)), antisymmPairing_smul]; simp [scaledBoxBudget]
    ·
      refine linear_map_mem_of_span _ (fun S => jacobiBlockMatrix 1 b c * toSubmodule2 0 0 0 S * (jacobiBlockMatrix 1 b c)⁻¹) _ ?_ ?_ ?_ ?_ S (hL hS)
      · beta_reduce; rw [hToSubmoduleZero]; exact hConjZero
      · intro x y; beta_reduce; rw [← hConjAdd, hAddToSubmodule]; simp
      · intro s x; beta_reduce; rw [← conj_smul, hSmulToSubmodule]; simp
      rintro S₁ ⟨hS₁, S₂, hS₂, rfl⟩
      have hSTwoBound : entriesBoundedBy2 (Y ^ 1) S₂ := fun i j => by rw [pow_one]; exact (hS₂ i j).trans hNLeY
      refine mem_span_bounded_integer 1 one_ne_zero (hToSubmoduleMem 0 0 0 _ 𝔥.zero_mem vectorSpace.zero_mem hS₁) (intLieBlockMatrix 0 0 0 S₂) ?_ ?_
      · exact hSmallPowerBound _ (show 2 ≤ 8 by norm_num) (intLieBlockMatrix_bounded hYNonneg hTwiceGAddOneLeY (by rw [abs_zero]; exact pow_nonneg hYNonneg _) (entriesBoundedBy_zero2 (pow_nonneg hYNonneg 1))
          (entriesBoundedBy_zero2 (pow_nonneg hYNonneg 1)) hSTwoBound)
      · rw [intLieBlockMatrix_map, hφ 0 0 0 _ infinitesimallySymplectic_zero, one_smul]; simp [scaledBoxBudget]
  ·
    intro N γ 𝔮 targetSpace hγ hGammaInvBound2 hMemIff15 hS'
    set Y : ℤ := (C : ℤ) * ((N : ℤ) + 2) with hY
    have hNPos7 : (0 : ℤ) ≤ N := Nat.cast_nonneg N
    have hTwoLeC5 : (2 : ℤ) ≤ C := by simp [hC]; omega
    have hYNonneg : 0 ≤ Y := by positivity
    have hNLeY : (N : ℤ) ≤ Y := by nlinarith
    have hcard : (Fintype.card (SymplecticIndex (g + r)) : ℤ) ≤ Y := by
      simp only [SymplecticIndex, Fintype.card_sum, Fintype.card_fin]; push_cast; simp only [hC] at hY ⊢; push_cast at hY ⊢; nlinarith
    have hGammaYBound : entriesBoundedBy2 (Y ^ 1) γ.1 := fun i j => by
      have := hγ i j; rw [Int.norm_eq_abs] at this
      have : |γ.1 i j| ≤ (N : ℤ) := by exact_mod_cast this
      rw [pow_one]; exact this.trans hNLeY
    have hGammaInvYBound : entriesBoundedBy2 (Y ^ 1) γ⁻¹.1 := fun i j => by
      have := hGammaInvBound2 i j; rw [Int.norm_eq_abs] at this
      have : |γ⁻¹.1 i j| ≤ (N : ℤ) := by exact_mod_cast this
      rw [pow_one]; exact this.trans hNLeY
    have hInvValMulVal : γ⁻¹.1 * γ.1 = 1 := congrArg Subtype.val (inv_mul_cancel γ)
    have hCastInvMulGamma : intToRat γ⁻¹.1 * intToRat γ.1 = 1 := by
      rw [show intToRat γ⁻¹.1 * intToRat γ.1 = (γ⁻¹.1 * γ.1).map (Int.cast : ℤ → ℚ) from (intCast_map_mul3 _ _).symm, hInvValMulVal]
      ext i j; rw [Matrix.map_apply, Matrix.one_apply, Matrix.one_apply]; split_ifs <;> simp
    have hZ' : γ.1 * γ⁻¹.1 = 1 := congrArg Subtype.val (mul_inv_cancel γ)
    have hCastGammaMulInv : intToRat γ.1 * intToRat γ⁻¹.1 = 1 := by
      rw [show intToRat γ.1 * intToRat γ⁻¹.1 = (γ.1 * γ⁻¹.1).map (Int.cast : ℤ → ℚ) from (intCast_map_mul3 _ _).symm, hZ']
      ext i j; rw [Matrix.map_apply, Matrix.one_apply, Matrix.one_apply]; split_ifs <;> simp
    have hinv : (intToRat γ.1)⁻¹ = intToRat γ⁻¹.1 := Matrix.inv_eq_left_inv hCastInvMulGamma
    intro A hA
    have hA' : intToRat γ.1 * A * (intToRat γ.1)⁻¹ ∈ targetSpace.toSubmodule := (hMemIff15 A).1 hA
    have hGammaConjCancel : intToRat γ⁻¹.1 * (intToRat γ.1 * A * (intToRat γ.1)⁻¹) * intToRat γ.1 = A := by
      rw [hinv]; simp only [← Matrix.mul_assoc]; rw [hCastInvMulGamma, Matrix.one_mul, Matrix.mul_assoc, hCastInvMulGamma, Matrix.mul_one]
    rw [← hGammaConjCancel]
    refine linear_map_mem_of_span _ (fun X => intToRat γ⁻¹.1 * X * intToRat γ.1) _
      (by simp) (fun x y => by simp [Matrix.mul_add, Matrix.add_mul])
      (fun t x => by simp [Matrix.mul_smul, Matrix.smul_mul]) ?_ _ (hS' hA')
    · rintro X ⟨hX, B, hB, rfl⟩
      have hBYBound : entriesBoundedBy2 (Y ^ 1) B := fun i j => by rw [pow_one]; exact (hB i j).trans hNLeY
      refine mem_span_bounded_integer 1 one_ne_zero ?_ (γ⁻¹.1 * B * γ.1) ?_ ?_
      · show _ ∈ 𝔮
        refine (hMemIff15 _).2 ?_
        rw [hinv]; simp only [← Matrix.mul_assoc]; rw [hCastGammaMulInv, Matrix.one_mul, Matrix.mul_assoc, hCastGammaMulInv, Matrix.mul_one]
        exact hX
      · intro i j
        have hb := entriesBoundedBy_mul_pow hYNonneg hcard (entriesBoundedBy_mul_pow hYNonneg hcard hGammaInvYBound hBYBound) hGammaYBound i j
        exact hb.trans (card_pow_le_bound g r N (by norm_num))
      · rw [one_smul, intCast_map_mul3, intCast_map_mul3]; rfl
end MixedShimura2.IntegralBounds
end
section
namespace MixedShimura2.Special2
open Matrix Siegel2
open Siegel2.uniformHeightOrSubspace (Control)
open MixedShimura2.Special2.MainReduction3 (blockMatrixAction BoundedProjectorStatement CommutationCriterion)
open MixedShimura2.Special2.G (cast2 rat_cast_mem_base_change span_induction_cast mem_of_cast_mem_span cast_mul5 cast_injective4 cast_J)
open scoped Kronecker
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}
theorem uniform_entry_bound_of_projection (l1 : coefficientNorm2) (e1 : ThetaMatrixArithmetic.EffectiveInvariantProjectionBound) : MainReduction3.BoundedEquivariantProjection := by
  intro g r R₀ hF₀
  obtain ⟨c, k₁, e1⟩ := e1 (SymplecticIndex g × Fin r) R₀ hF₀.hundred_le_lam (by
    rw [Fintype.card_prod, Fintype.card_sum, Fintype.card_fin, Fintype.card_fin]; exact hF₀.c (by omega) (by omega))
  refine ⟨2 * c, (by
    have exists_injective_family_of_distinct_fibers := fun j => GrowthBounds.Le.pairSub (j := j) (GrowthBounds.up (k := 1) k₁)
    refine GrowthBounds.up (GrowthBounds.le_E_succ_of_Le (k := 1) hF₀.hundred_le_lam ?_)
    repeat' first
      | with_reducible exact exists_injective_family_of_distinct_fibers _
      | with_reducible apply GrowthBounds.Le.add
      | with_reducible apply GrowthBounds.Le.mul
      | with_reducible apply GrowthBounds.Le.pow
      | with_reducible apply GrowthBounds.Le.factorial3
      | with_reducible apply GrowthBounds.Le.max
      | with_reducible apply GrowthBounds.AbsLe.nat_ceil_le
      | with_reducible apply GrowthBounds.AbsLe.splitting_map
      | with_reducible apply GrowthBounds.AbsLe.add
      | with_reducible apply GrowthBounds.AbsLe.mul
      | with_reducible apply GrowthBounds.AbsLe.pow
      | with_reducible apply GrowthBounds.AbsLe.max
      | (apply GrowthBounds.Le.of_nat2; decide)
      | (apply GrowthBounds.AbsLe.of_nat2; norm_num; done)), fun 𝔥 B τ X hX hCompat48 hb hB => ?_⟩
  obtain ⟨a1, a2, a3, -⟩ := (l1 g).1 τ hCompat48.1
  have hKroneckerJSquared : ∀ (R : Type) [CommRing R], J (Fin g) R ⊗ₖ (1 : Matrix (Fin r) (Fin r) R) * J (Fin g) R ⊗ₖ 1 = -1 :=
    fun R _ => by rw [kronecker_one_mul_kronecker_one, J_squared, neg_kronecker_one, one_kronecker_one]
  have hCastKroneckerJ : (J (Fin g) ℤ ⊗ₖ (1 : Matrix (Fin r) (Fin r) ℤ)).map (Int.cast : ℤ → ℝ) = J (Fin g) ℝ ⊗ₖ 1 :=
    (map_kronecker_one2 (Int.castRingHom ℝ) _).trans (congrArg (· ⊗ₖ 1) (map_J _ (Int.castRingHom ℝ)))
  have hMatrixPairing : ∀ (A : Matrix (SymplecticIndex g × Fin r) (SymplecticIndex g × Fin r) ℝ) x y,
      ThetaMatrixArithmetic.logDeriv2 (J (Fin g) ℤ ⊗ₖ 1) (A *ᵥ x) y = x ⬝ᵥ (Aᵀ * J (Fin g) ℝ ⊗ₖ 1) *ᵥ y := fun A x y => by
    rw [ThetaMatrixArithmetic.logDeriv2, hCastKroneckerJ, ← mulVec_mulVec, dotProduct_mulVec x, vecMul_transpose]
  have hTransposeKroneckerMulJ : (hcLe2 τ ⊗ₖ (1 : Matrix (Fin r) (Fin r) ℝ))ᵀ * J (Fin g) ℝ ⊗ₖ 1 = extendModuli τ ⊗ₖ 1 := by
    rw [kronecker_one_transpose, kronecker_one_mul_kronecker_one, eq_neg_of_add_eq_zero_left a2]; rfl
  have hKroneckerPosDef := a3.kronecker (PosDef.one (n := Fin r) (R := ℝ))
  have keep : ∀ Y ∈ project2 𝔥, ∀ y ∈ baseChangeSubmodule ℝ B, Y * y ∈ baseChangeSubmodule ℝ B := fun Y hY y hy =>
    Siegel2.IsKeyConsistent.map_mem_of_mem_span4 (⟨⟨(· * y), fun _ _ => Matrix.add_mul _ _ _⟩, fun _ _ => Matrix.smul_mul _ _ _⟩ : MatrixFamily g ℝ →ₗ[ℝ] _) hY (by
      rintro _ ⟨A, hA, rfl⟩
      exact span_induction_cast ⟨⟨(cast2 ℝ A * ·), fun _ _ => Matrix.mul_add _ _ _⟩, fun _ _ => Matrix.mul_smul _ _ _⟩ _
        (fun b hb => (cast_mul5 (K := ℝ) A b).subst (motive := (· ∈ baseChangeSubmodule ℝ B)) (rat_cast_mem_base_change (hB A hA b hb))) y hy)
  have hComapInvariant : ∀ Y ∈ project2 𝔥, ∀ x ∈ (baseChangeSubmodule ℝ B).comap (matrixOfProdLinearEquiv g r ℝ).toLinearMap,
      (Y ⊗ₖ (1 : Matrix (Fin r) (Fin r) ℝ)) *ᵥ x ∈ (baseChangeSubmodule ℝ B).comap (matrixOfProdLinearEquiv g r ℝ).toLinearMap := fun Y hY x hx => by
    show matrixOfProdLinearEquiv g r ℝ _ ∈ baseChangeSubmodule ℝ B
    rw [packEquiv_kronecker_mulVec]; exact keep Y hY _ hx
  obtain ⟨P, p1, p2, hPAction, -, hPSpec⟩ := e1 (J (Fin g) ℤ ⊗ₖ 1) (hcLe2 τ ⊗ₖ 1) ((baseChangeSubmodule ℝ B).comap (matrixOfProdLinearEquiv g r ℝ).toLinearMap) X
    ⟨by rw [kronecker_one_transpose, J_transpose, neg_kronecker_one], isUnit_det_of_left_inverse (B := -(J (Fin g) ℤ ⊗ₖ 1)) (by rw [neg_mul, hKroneckerJSquared, neg_neg]),
      by rw [kronecker_one_mul_kronecker_one, a1, neg_kronecker_one, one_kronecker_one], fun x y => by
        rw [hMatrixPairing, hMatrixPairing, hTransposeKroneckerMulJ, dotProduct_mulVec, ← mulVec_transpose, (isHermitian_iff_isSymm.1 hKroneckerPosDef.1).eq, dotProduct_comm],
      fun x hx => by rw [ThetaMatrixArithmetic.normSq2, hMatrixPairing, hTransposeKroneckerMulJ]; simpa using hKroneckerPosDef.dotProduct_mulVec_pos hx⟩
    ⟨hKroneckerJSquared ℤ, by rintro ⟨p | p, j⟩ ⟨q | q, k⟩ <;> simp [J, Matrix.one_apply] <;> split_ifs <;> simp⟩
    (fun a b => by
      simp only [kroneckerMap_apply, Matrix.one_apply]
      split_ifs
      · rw [mul_one]; exact hb _ _
      · rw [mul_zero, abs_zero]; linarith)
    (fun x hx => span_induction_cast (matrixOfProdLinearEquiv g r ℝ).symm.toLinearMap _ (fun b hb => by
      obtain ⟨F, hF, z, hz⟩ := CongruenceAndGaloisLifting.exists_denom_bound fun p : SymplecticIndex g × Fin r => b p.1 p.2
      have e : ThetaMatrixArithmetic.augmentedCoords z = (F : ℝ) • (matrixOfProdLinearEquiv g r ℝ).symm (cast2 ℝ b) := funext fun p => by
        show (z p : ℝ) = F * (b p.1 p.2 : ℝ)
        exact_mod_cast (hz p).symm
      refine (Submodule.smul_mem_iff _ (Nat.cast_ne_zero.2 hF.ne' : (F : ℝ) ≠ 0)).1 (Submodule.subset_span ⟨?_, z, e.symm⟩)
      exact Submodule.smul_mem _ _ (rat_cast_mem_base_change (K := ℝ) hb)) _ hx) (hComapInvariant _ hCompat48.2.2)
  have cast : ∀ x : MixedShimura2.IsPowerProductForm g r ℚ, cast2 ℝ (blockMatrixAction (fun j k => of fun p q => P (p, j) (q, k)) x) =
      matrixOfProdLinearEquiv g r ℝ (ThetaMatrixArithmetic.realMatrix P *ᵥ (matrixOfProdLinearEquiv g r ℝ).symm (cast2 ℝ x)) := fun x => by
    rw [show x = matrixOfProdLinearEquiv g r ℚ ((matrixOfProdLinearEquiv g r ℚ).symm x) from rfl, packEquiv_mulVec_blocks]
    ext p j
    exact RingHom.map_mulVec (Rat.castHom ℝ) P _ (p, j)
  refine ⟨fun j k => of fun p q => P (p, j) (q, k), fun x => mem_of_cast_mem_span (K := ℝ) (by rw [cast]; exact p1 _),
    fun x hx => cast_injective4 (K := ℝ) ?_, fun j k => ⟨fun p q => ?_, fun A hA => ?_⟩⟩
  · rw [cast, p2 _ (rat_cast_mem_base_change (K := ℝ) hx)]; rfl
  · rw [← Rat.norm_cast_real, pow_mul]
    exact (hPSpec _ _).trans (pow_le_pow_left₀ (by linarith) (by nlinarith) c)
  have s1 : (ThetaMatrixArithmetic.realMatrix P)ᵀ * J (Fin g) ℝ ⊗ₖ 1 = J (Fin g) ℝ ⊗ₖ 1 * ThetaMatrixArithmetic.realMatrix P := ext_iff_mulVec.2 fun y =>
    dotProduct_eq _ _ fun x => by
      rw [dotProduct_comm, ← hMatrixPairing, hPAction, ThetaMatrixArithmetic.logDeriv2, hCastKroneckerJ, mulVec_mulVec, dotProduct_comm]
  have s2 : (cast2 ℝ A ⊗ₖ (1 : Matrix (Fin r) (Fin r) ℝ))ᵀ * J (Fin g) ℝ ⊗ₖ 1 = -(J (Fin g) ℝ ⊗ₖ 1 * cast2 ℝ A ⊗ₖ 1) := by
    have := congrArg (cast2 ℝ) (eq_neg_of_add_eq_zero_left (hCompat48.2.1 A hA))
    rw [← neg_mul, cast_mul5, cast_mul5, ← J_transpose, cast2, cast2, cast2, transpose_map, transpose_map] at this
    rw [kronecker_one_transpose, kronecker_one_mul_kronecker_one, kronecker_one_mul_kronecker_one, ← neg_kronecker_one, ← neg_mul, ← J_transpose, ← cast_J (K := ℝ)]
    exact congrArg (· ⊗ₖ 1) this
  have hPFixesProduct : ThetaMatrixArithmetic.realMatrix P * (cast2 ℝ A ⊗ₖ 1 * ThetaMatrixArithmetic.realMatrix P) = cast2 ℝ A ⊗ₖ 1 * ThetaMatrixArithmetic.realMatrix P := ext_iff_mulVec.2 fun x => by
    rw [← mulVec_mulVec, ← mulVec_mulVec]
    exact p2 _ (hComapInvariant _ (Submodule.subset_span ⟨A, hA, rfl⟩) _ (p1 x))
  have hTransposeEq := congrArg transpose hPFixesProduct
  have hRealJSquared := hKroneckerJSquared ℝ
  simp only [transpose_mul] at hTransposeEq
  have hCommuteP : cast2 ℝ A ⊗ₖ 1 * ThetaMatrixArithmetic.realMatrix P = ThetaMatrixArithmetic.realMatrix P * cast2 ℝ A ⊗ₖ (1 : Matrix (Fin r) (Fin r) ℝ) := by
    generalize cast2 ℝ A ⊗ₖ (1 : Matrix (Fin r) (Fin r) ℝ) = a at *
    generalize J (Fin g) ℝ ⊗ₖ (1 : Matrix (Fin r) (Fin r) ℝ) = E at *
    generalize ThetaMatrixArithmetic.realMatrix P = p at *
    have t1 : E * (p * (a * p)) = E * (p * a) := by
      linear_combination (norm := noncomm_ring) -(hTransposeEq * E) + pᵀ * aᵀ * s1 + pᵀ * s2 * p - s1 * (a * p) - pᵀ * s2 + s1 * a
    rw [hPFixesProduct] at t1
    linear_combination (norm := noncomm_ring) -(E * t1) + hRealJSquared * (a * p) - hRealJSquared * (p * a)
  refine cast_injective4 (K := ℝ) ?_
  rw [cast_mul5, cast_mul5]
  ext p q
  simpa [Matrix.mul_apply, Fintype.sum_prod_type (α₁ := SymplecticIndex g), Matrix.one_apply, ThetaMatrixArithmetic.realMatrix, -Fintype.sum_sum_type] using
    congrFun (congrFun hCommuteP (p, j)) (q, k)
end MixedShimura2.Special2
end
section
namespace MixedShimura2.Special2
open Siegel2 Siegel2.uniformHeightOrSubspace
theorem gram_bound_of_one_point_positivity (pos : GlobalPositivityFromOnePoint) (gram : IntegerLatticeCramerBounds) : PrimeAvoidingLevelStatement := by
  classical
  intro p _ R₀ hR₀ hd₀
  obtain ⟨c₀, k₁, hc₀⟩ := gram p R₀ hR₀ hd₀
  refine ⟨(Fintype.card p + 1) * Fintype.card p + 1 + c₀ + Fintype.card p, (by
    have exists_injective_family_of_distinct_fibers := fun j => GrowthBounds.Le.pairSub (j := j) (GrowthBounds.up (k := 1) k₁)
    have b1 := fun j => GrowthBounds.Le.pairSub (j := j) (GrowthBounds.le_E_of_le 1 hd₀)
    refine GrowthBounds.up (GrowthBounds.le_E_succ_of_Le (k := 1) hR₀ ?_)
    repeat' first
      | with_reducible exact exists_injective_family_of_distinct_fibers _
      | with_reducible exact b1 _
      | with_reducible apply GrowthBounds.Le.add
      | with_reducible apply GrowthBounds.Le.mul
      | with_reducible apply GrowthBounds.Le.pow
      | with_reducible apply GrowthBounds.Le.factorial3
      | with_reducible apply GrowthBounds.Le.max
      | with_reducible apply GrowthBounds.AbsLe.nat_ceil_le
      | with_reducible apply GrowthBounds.AbsLe.splitting_map
      | with_reducible apply GrowthBounds.AbsLe.add
      | with_reducible apply GrowthBounds.AbsLe.mul
      | with_reducible apply GrowthBounds.AbsLe.pow
      | with_reducible apply GrowthBounds.AbsLe.max
      | (apply GrowthBounds.Le.of_nat2; decide)
      | (apply GrowthBounds.AbsLe.of_nat2; norm_num; done)), fun G _ y A K B hA hy hB hb => ?_⟩
  obtain ⟨w, hw, hs⟩ := pos G p _ A K hA hy
  set ℓ := ((K + 1) ^ Fintype.card p + 1) ^ Fintype.card p with hℓ
  have hB1 : (1 : ℝ) ≤ B := by linarith
  have hB' : 2 ≤ B ^ (ℓ + 1) := hB.trans (le_self_pow₀ hB1 (Nat.succ_ne_zero _))
  have h1 := fun s : Finset (Fin K) => (hc₀ _ hB').2 ((fun j => y (w j)) '' s) (by
    rintro _ ⟨j, _, rfl⟩ a
    exact hb _ _ (hw j) a)
  choose Δ h0 hle hΔ using h1
  refine ⟨∏ s ∈ Finset.univ.powersetCard (Fintype.card p), Δ s, Finset.prod_pos fun s _ => h0 s, ?_, ?_⟩
  · rw [Nat.cast_prod]
    refine le_trans (b := ∏ _s ∈ (Finset.univ : Finset (Fin K)).powersetCard (Fintype.card p), (B ^ (ℓ + 1)) ^ c₀)
      (by gcongr with s; exact hle s) ?_
    rw [Finset.prod_const, ← pow_mul, ← pow_mul, ← mul_assoc]
    refine pow_le_pow_right₀ hB1 (le_trans (Nat.mul_le_mul_left _ ?_) (nested_power_bound K _ c₀))
    rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
    exact Nat.choose_le_pow _ _
  intro l hl hN φ
  refine or_iff_not_imp_left.2 fun hφ => ?_
  have ex : ∃ j : ℕ, ¬ ∀ γ, (l : ℤ) ^ (j + 1) ∣ φ (y γ) := by
    obtain ⟨γ, hγ⟩ := not_forall.1 hφ
    refine ⟨(φ (y γ)).natAbs, fun h => hγ (Int.eq_zero_of_dvd_of_natAbs_lt_natAbs (h γ) ?_)⟩
    rw [Int.natAbs_pow, Int.natAbs_natCast]
    exact (Nat.lt_succ_self _).trans (Nat.lt_pow_self hl.one_lt)
  obtain ⟨j, hNotAllNextPowDvd, hPowDvdAll⟩ : ∃ j : ℕ, (¬ ∀ γ, (l : ℤ) ^ (j + 1) ∣ φ (y γ)) ∧ ∀ γ, (l : ℤ) ^ j ∣ φ (y γ) := by
    refine ⟨Nat.find ex, Nat.find_spec ex, ?_⟩
    rcases h : Nat.find ex with _ | j
    · simp
    · exact not_not.1 (Nat.find_min ex (m := j) (by omega))
  refine ⟨j, w, fun γ => le_trans ?_ (Nat.le_add_left _ _)⟩
  by_contra hγ
  rw [Set.ncard_eq_toFinset_card'] at hγ
  obtain ⟨s, hsub, hcard⟩ := Finset.exists_subset_card_eq (not_le.1 hγ).le
  have hPowDvdCancelDelta : ∀ (k : ℕ) (x : ℤ), (l : ℤ) ^ k ∣ Δ s * x → (l : ℤ) ^ k ∣ x := fun k x =>
    (Nat.prime_iff_prime_int.1 hl).pow_dvd_of_dvd_mul_left k fun h => hN ((Int.natCast_dvd_natCast.1 h).trans
      (Finset.dvd_prod_of_mem _ (Finset.mem_powersetCard.2 ⟨Finset.subset_univ _, hcard⟩)))
  have sp : ∀ ε, countable_algebraicClosure_rat (y ε) ∈ Submodule.span ℚ (countable_algebraicClosure_rat '' ((fun j => y (w j)) '' s)) := fun ε => by
    rw [Set.image_image]; exact hs s hcard.ge _
  obtain ⟨M, hM⟩ := hy γ
  let ψ : (p → ℤ) →+ ℤ := φ.comp (AddMonoidHom.id _ + 4 • M)
  have hψ : ∀ ε, ψ (y ε) = φ (y (γ * ε)) := fun ε => by
    rw [hM]
    rfl
  refine hNotAllNextPowDvd fun δ => hPowDvdCancelDelta _ _ ?_
  have h4 := dvd_of_mem_int_span ψ (m := (l : ℤ) ^ (j + 1)) ?_ (hΔ s _ (sp (γ⁻¹ * δ)))
  · rwa [map_zsmul, hψ, mul_inv_cancel_left, smul_eq_mul] at h4
  rintro _ ⟨i, hi, rfl⟩
  obtain ⟨γ', t, a1, a2⟩ := Set.mem_toFinset.1 (hsub hi)
  choose z hz using a1
  have e1 : y (γ * w i) = t • y γ' + (l : ℤ) • z := funext fun a => by
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; linarith [hz a]
  have e2 : countable_algebraicClosure_rat z = (l : ℚ)⁻¹ • (countable_algebraicClosure_rat (y (γ * w i)) - (t : ℚ) • countable_algebraicClosure_rat (y γ')) := funext fun a => by
    have : (l : ℚ) ≠ 0 := Nat.cast_ne_zero.2 hl.ne_zero
    simp only [countable_algebraicClosure_rat, e1, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    push_cast
    field_simp
    ring
  have a3 := dvd_of_mem_int_span φ (m := (l : ℤ) ^ j) (by rintro _ ⟨i, -, rfl⟩; exact hPowDvdAll _)
    (hΔ s z (e2 ▸ Submodule.smul_mem _ _ (sub_mem (sp _) (Submodule.smul_mem _ _ (sp _)))))
  rw [map_zsmul, smul_eq_mul] at a3
  rw [hψ, e1, map_add, map_zsmul, map_zsmul, smul_eq_mul, smul_eq_mul, pow_succ']
  exact dvd_add (pow_succ' (l : ℤ) j ▸ a2.mul_left t) (mul_dvd_mul_left _ (hPowDvdCancelDelta _ _ a3))
end MixedShimura2.Special2
end
