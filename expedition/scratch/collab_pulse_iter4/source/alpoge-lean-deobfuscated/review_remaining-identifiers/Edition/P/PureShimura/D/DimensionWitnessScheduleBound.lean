/- Reading edition
Derives a dimension witness constant from component constants and an explicit polynomial
inequality, then bounds it at Ackermann level eighteen.
-/

import P.PureShimura.L.LambdaPowerScheduleConstants
import P.PureShimura.E.EffectiveConstantBoundsAssembly
import P.PureShimura.I.IntegralityOverConeRings

set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace PureShimura2.ModelValuationsAndHeights.upperThreshold
open Matrix MvPolynomial PureShimura2.W.Closure4 PureShimura2.ModelValuationsAndHeights.K
open W (IsBoundedAlgebraic HasBoundedRepresentative IntegralBoundedRelation IsNondegenerate2 HolomorphicGrowth)
theorem witness_of_bounded_exponents {level10 : ℕ} (hContainsSL : PureShimuraBounds2.ScaleAtLeast65536 level10) {g a b : ℕ} (_ : g ≤ level10) (_ : a ≤ level10) (_ : b ≤ level10) : PureShimuraBounds2.Schedule.PolynomialGrowth2 (PureShimuraBounds2.A 12 level10) fun x => (1 + x) * (4 * ((2 * x ^ 2 + 2 * x) ^ a + x + x ^ g) + x) ^ b +
    (x * (x ^ g + x) ^ b + 2 * x ^ 2) := by
  have hConstantFour : ∀ j, PureShimuraBounds2.Schedule.PolynomialGrowth2 (PureShimuraBounds2.A j level10) fun _ => 4 := fun j => PureShimuraBounds2.Schedule.growth_const2 hContainsSL (a := 4) (PureShimuraBounds2.Setup6.constantLift hContainsSL (by decide))
  repeat' first | (with_reducible first | apply PureShimuraBounds2.Schedule.growth_add2 hContainsSL | apply PureShimuraBounds2.Schedule.pm hContainsSL | apply PureShimuraBounds2.Schedule.scale2 hContainsSL | exact PureShimuraBounds2.Schedule.growth_id hContainsSL | exact hConstantFour _ | exact PureShimuraBounds2.Schedule.weight_polynomial_matrix_bound hContainsSL | exact PureShimuraBounds2.Schedule.two_pow_mono hContainsSL | exact PureShimuraBounds2.Schedule.hStep16 hContainsSL | apply PureShimuraBounds2.Schedule.growth_const2 hContainsSL | apply PureShimuraBounds2.Setup6.toPoint2 hContainsSL | apply PureShimuraBounds2.Setup6.ad hContainsSL | apply PureShimuraBounds2.Setup6.segmentProfile hContainsSL | apply PureShimuraBounds2.Setup6.scale2 hContainsSL | (apply PureShimuraBounds2.Setup6.standardProductBasis; assumption) | assumption) | exact PureShimuraBounds2.Setup6.constantLift hContainsSL (by decide)
theorem dimension_witness_const_of_bound (monoElt : ModelChartReductionBridge) {n c₁ c₃ c : ℕ} (li : PureShimuraBounds2.Schedule.rowSchedule (fun h : W.LinearRelationBound => h n) c₁) {c₂ : ℕ → ℕ} (progression2 : ∀ e, PureShimuraBounds2.Schedule.rowSchedule (fun h : W.BoundedSeminormKernelGenerators => h e) (c₂ e))
    (cl : ∀ e ≤ n, c₂ e ≤ c₃) (hc : ∀ x : ℝ, 2 ≤ x → (1 + x) * (4 * ((2 * x ^ 2 + 2 * x) ^ c₁ + x + x ^ (1 + n ^ 2 + 2 * n)) + x) ^ c₃ +
      (x * (x ^ (1 + n ^ 2 + 2 * n) + x) ^ c₃ + 2 * x ^ 2) ≤ x ^ c) : PureShimuraBounds2.Schedule.rowSchedule (fun h : W.uniformDimensionWitnessBound => h n) c := by
  replace li := fun D => li D
  refine fun D r M w z Δ hDown hDelta E k k' m m' r' a b u S B hBNonneg hK6 hkPrimePos hSumLeDelta hParamBound fa fb hLinearIndep sp it ⟨I, ib⟩ hBNonvanishing hS => ?_
  obtain ⟨β, hβ⟩ := (monoElt D).1
  obtain ⟨cd, ch⟩ := ex monoElt hβ
  have M0 := E.pos.2.1
  have hBaseMemX : D.y₀ ∈ D.X := mem_connectedComponentIn D.mem
  have en : W.domainComplexDimension D ≤ n := ((Fintype.card_fin _).symm.trans_le (hβ.1.fintype_card_le_finrank.trans_eq (Module.finrank_fin_fun ℂ))).trans hDown
  replace cl := cl _ en
  have hDimProductBound : ∀ j ≤ (Δ + 2) ^ 2, Δ * M ^ D.n ^ 2 * j ^ W.domainComplexDimension D ≤ (Δ + 2) ^ (1 + n ^ 2 + 2 * n) := fun j l => by
    rw [pow_add, pow_add, pow_one, pow_mul]
    exact Nat.mul_le_mul (Nat.mul_le_mul (by omega) ((Nat.pow_le_pow_left (by omega) _).trans (Nat.pow_le_pow_right (by omega)
      (Nat.pow_le_pow_left hDown 2)))) ((Nat.pow_le_pow_left l _).trans (Nat.pow_le_pow_right (by positivity) en))
  generalize 1 + n ^ 2 + 2 * n = g at hc hDimProductBound
  have d0 : (0 : ℝ) ≤ Δ := Δ.cast_nonneg
  have h0 : (Δ + 2) * ((Δ + 2) ^ g + (Δ + 2)) ^ c₃ + 2 * (Δ + 2) ^ 2 ≤ (Δ + 2) ^ c := by
    exact_mod_cast (le_add_of_nonneg_left (by positivity)).trans (hc (Δ + 2) (by linarith))
  have h1 := (le_add_of_nonneg_right (by positivity)).trans (hc (Δ + B + 2) (by linarith))
  have hDeltaAddTwoLe : (Δ + 2 : ℝ) ≤ Δ + B + 2 := by linarith
  have hBLeSum : B ≤ Δ + B + 2 := by linarith
  generalize Δ + B + 2 = T at h1 hDeltaAddTwoLe hBLeSum ⊢
  have hTNonneg : 0 ≤ T := hBNonneg.trans hBLeSum
  have hCastPowLeTPow : (((Δ + 2) ^ g : ℕ) : ℝ) ≤ T ^ g := by push_cast; gcongr
  have hKProductSuccLe : k * k' + 1 ≤ (Δ + 2) ^ 2 := by have := Nat.mul_le_mul (show k ≤ Δ by omega) (show k' ≤ Δ by omega); nlinarith
  have hColumnsHomogeneous : ∀ l, D.IsAutomorphicForm M (k * k') (u · l) := fun l => (sp _).2 ⟨Pi.single l 1, by simp⟩
  have hRankLeTPow : (r' : ℝ) ≤ T ^ g := (Nat.cast_le.2 ((E.dim M _ r' (fun l y => u y l) M0 hColumnsHomogeneous hLinearIndep).trans (hDimProductBound _ hKProductSuccLe))).trans hCastPowLeTPow
  have p1 : 0 ≤ (2 * T ^ 2 + 2 * T) ^ c₁ := by positivity
  have p2 : 0 ≤ T ^ g := by positivity
  have line : ∀ k₁ k₂ m (a : _ → Fin m → ℂ), k₂ * k₁ = k * k' → k₂ + m ≤ Δ → (∀ i, D.IsAutomorphicForm M k₁ (a · i)) → (∀ y ∈ D.X, a y ≠ 0) →
      (∀ y ∈ S, HasBoundedRepresentative B (a y)) → ∃ (l : ℂ) (α : Fin m → Fin r' → ℂ), l ≠ 0 ∧ (∀ j i, IsBoundedAlgebraic ((2 * T ^ 2 + 2 * T) ^ c₁) (α j i)) ∧
        ∀ y ∈ D.X, ∀ j, l * a y j ^ k₂ = α j ⬝ᵥ u y := fun k₁ k₂ m a e l fa a0 hp => by
    have n : ∀ y ∈ D.X, (fun j => a y j ^ k₂) ≠ 0 := fun y v z => a0 y v (funext fun j => (pow_eq_zero_iff'.1 (congrFun z j)).1)
    have l : (k₂ + m : ℝ) ≤ Δ := by exact_mod_cast l
    have m0 : (0 : ℝ) ≤ m := m.cast_nonneg
    have m1 : (0 : ℝ) ≤ k₂ := k₂.cast_nonneg
    obtain ⟨c, α, c0, h, q⟩ := li D r M w z Δ hDown hDelta E _ r' m u (fun y j => a y j ^ k₂) (fun y j => a y j ^ k₂) (k * k') S (T * T) (by positivity)
      ⟨hParamBound.1, fun j v => hParamBound.2 j (by omega)⟩ hColumnsHomogeneous hLinearIndep (fun j => ⟨e ▸ homogeneous_pow3 (fa j) k₂, (sp _).1 (e ▸ homogeneous_pow3 (fa j) k₂)⟩)
      (fun y v => ⟨n y v, 1, (one_smul _ _).symm⟩) ⟨_, hBaseMemX, n _ hBaseMemX⟩ fun y v => ⟨(hS y v).2.2.imp_right (.imp fun _ h => h.imp_right fun h i =>
        W.CramerKernelSpan.mono (h i) (by nlinarith)), fun z => ⟨z, (hp y v).2.elim fun s h => ⟨s ^ k₂, pow_ne_zero _ h.1, fun i =>
          W.CramerKernelSpan.mono (mul_pow s _ _ ▸ W.CramerKernelSpan.pow (h.2 i) k₂) (mul_le_mul (by linarith) hBLeSum hBNonneg hTNonneg)⟩⟩⟩
    have : ((k * k' : ℕ) : ℝ) ≤ T ^ 2 := (Nat.cast_le.2 (Nat.le_of_succ_le hKProductSuccLe)).trans (by push_cast; gcongr)
    exact ⟨c, α, c0, fun j i => W.CramerKernelSpan.mono (h j i) (pow_le_pow_left₀ (by positivity) (by linarith [pow_two T]) _), q⟩
  obtain ⟨l, γ, hLNeZero, hγ, eγ⟩ := line k' k m' b rfl (by omega) fb hBNonvanishing fun y v => (hS y v).2.1
  obtain ⟨l', α, hOtherLNeZero, hα, eα⟩ := line k k' m a (mul_comm _ _) (by omega) fa (fun y v z => hBNonvanishing y v (funext fun j => (pow_eq_zero_iff'.1
    (eq_zero_of_integral_base_zero (integral_of_scaled_linear_combination (fun i => (it i).1) hLNeZero fun y v => eγ y v j) hkPrimePos v z)).1)) fun y v => (hS y v).1
  obtain ⟨ρ, hRhoPowEq⟩ := IsAlgClosed.exists_pow_nat_eq (l' / l) hkPrimePos
  have eα : ∀ y ∈ D.X, ∀ j, l * (ρ • a y) j ^ k' = α j ⬝ᵥ u y := fun y v j => by
    rw [← eα y v, Pi.smul_apply, smul_eq_mul, mul_pow, hRhoPowEq]; field_simp
  have ia := fun i => integral_smul_base (it i).1 (ρ := ρ) fun z => div_ne_zero hOtherLNeZero hLNeZero (by rw [← hRhoPowEq, z, zero_pow hkPrimePos.ne'])
  have fa : ∀ i, D.IsAutomorphicForm M k fun y => (ρ • a y) i := fun i => homogeneous_const_mul ρ (fa i)
  generalize (2 * T ^ 2 + 2 * T) ^ c₁ = V at p1 h1 hα hγ
  have hHomogeneousEstimate : ∀ k k' m (f : _ → ℂ) (b : _ → Fin m → ℂ) α (γ : Fin m → Fin r' → ℂ), 0 < k → 0 < k' → k + k' + m ≤ Δ → D.IsAutomorphicForm M (k' * k) f →
      (∀ j, D.IsAutomorphicForm M k' (b · j)) → (∀ i, W.Int D.X Set.univ k (u · i) b) → (∃ I : Fin (W.domainComplexDimension D + 1) → _, IsNondegenerate2 D.X fun y => b y ∘ I) →
      (∀ i, IsBoundedAlgebraic V (α i)) → (∀ j i, IsBoundedAlgebraic V (γ j i)) → (∀ y ∈ D.X, l * f y = α ⬝ᵥ u y) → (∀ y ∈ D.X, ∀ j, l * b y j ^ k = γ j ⬝ᵥ u y) →
      ∃ d, d ≠ 0 ∧ IsBoundedAlgebraic ((4 * (V + T + T ^ g) + T) ^ c₃) d ∧ IntegralBoundedRelation D.X ((4 * (V + T + T ^ g) + T) ^ c₃) k (fun y => d * f y) b :=
    fun k k' m f b α γ hK6 hkPrimePos hSumLeDelta hFHomogeneous fb it ib hα hγ eα eγ => by
    obtain ⟨d, hDCond, h, h'⟩ := progression2 _ _ _ D.X f b k ((Δ + 2) ^ g) (r' + (V + B)) (by positivity) (ch.scaleChain E M0 hkPrimePos (by
      rintro (_ | o); exacts [hFHomogeneous, (mul_one k').symm ▸ fb o]) hParamBound (le_trans (Nat.mul_le_mul (by omega) ((Nat.pow_le_pow_left (by omega) _).trans
        (Nat.pow_le_pow_right (by omega) cl))) (le_self_add.trans h0)) (fun y v => by
      obtain ⟨s, s0, hs⟩ := (hS y v).2.2.2
      obtain ⟨t, hTPowEq⟩ := IsAlgClosed.exists_pow_nat_eq (s * l) hK6
      have q : ∀ x α, (∀ i, IsBoundedAlgebraic V (α i)) → l * x = α ⬝ᵥ u y → IsBoundedAlgebraic (r' + (V + B)) (t ^ k * x) := fun x α h e => by
        rw [hTPowEq, mul_assoc, e, ← smul_eq_mul, ← dotProduct_smul]; exact RationalPeriodMap.isBoundedAlgebraic_dotProduct h hs
      refine ⟨t, fun z => mul_ne_zero s0 hLNeZero (by rw [← hTPowEq, z, zero_pow hK6.ne']), ?_⟩
      rintro (_ | o)
      exacts [q _ _ hα (eα y (hParamBound.1 v)), RationalPeriodMap.exists_root_of_pow_eq hK6 (by positivity) (by simpa [mul_pow] using q _ _ (hγ o) (eγ y (hParamBound.1 v) o))])
      (hDimProductBound _ (by nlinarith))) ib (integral_of_scaled_linear_combination it hLNeZero eα)
    have hSumLeDelta : (k + k' + m : ℝ) ≤ Δ := by exact_mod_cast hSumLeDelta
    have le := (pow_le_pow_left₀ (by positivity) (show (((Δ + 2) ^ g : ℕ) : ℝ) + k + Fintype.card (Fin m) + (r' + (V + B)) + 2 ≤
      4 * (V + T + T ^ g) + T by rw [Fintype.card_fin]; linarith [k'.cast_nonneg (α := ℝ)]) (c₂ (W.domainComplexDimension D))).trans (pow_le_pow_right₀ (by linarith) cl)
    exact ⟨d, hDCond, W.CramerKernelSpan.mono h le, boundedIntegral_mono h' le⟩
  choose d n1 h2 h3 using fun i => hHomogeneousEstimate k k' m' _ b _ γ hK6 hkPrimePos (by omega) (homogeneous_pow3 (fa i) k') fb (fun i => (it i).2) ⟨I, ib⟩ (hα i) hγ
    (fun y v => eα y v i) eγ
  have hSumHomogeneous : ∀ o, D.IsAutomorphicForm M (k * Sum.elim (1 : Fin m → ℕ) (fun _ => k') o) fun y => Sum.elim (ρ • a y) (fun j => (b y ∘ I) j ^ k) o := by
    rintro (o | o); exacts [(mul_one k).symm ▸ fa o, homogeneous_pow3 (fb _) k]
  choose d' neg_one_zpow_mul_self3 h4 h5 using fun j => hHomogeneousEstimate k' k m _ (fun y => ρ • a y) _ α hkPrimePos hK6 (by omega) (homogeneous_pow3 (fb j) k) fa ia (indicator2 hK6 hkPrimePos ⟨_, hBaseMemX⟩
    (fun j j' P P' p p' e => ch.eq_zero_of_eventually_zero_convex (homogeneous_eval_weighted hSumHomogeneous p).1.1 (homogeneous_eval_weighted hSumHomogeneous p').1.1 fun y v => (map_mul _ _ _).symm.trans (e y v)) ib
      fun j => integral_of_scaled_linear_combination ia hLNeZero fun y v => eγ y v (I j)) (hγ j) hα (fun y v => eγ y v j) eα
  have hBoundPowNonneg : 0 ≤ (4 * (V + T + T ^ g) + T) ^ c₃ := by positivity
  have hSumLeDelta : (m + m' : ℝ) ≤ Δ := by exact_mod_cast (by omega : m + m' ≤ Δ)
  have sc := fun κ [Fintype κ] k a f => @isBoundedAlgebraic_prod_and_integralBoundedRelation _ κ D.X k a f _ _ _ (Sum.elim d d') _ T hBoundPowNonneg (by simp; linarith) (by rintro (o | o); exacts [h2 o, h4 o])
  rw [add_mul, one_mul] at h1
  exact ⟨_, ρ, Finset.prod_ne_zero_iff.2 (by rintro (o | o) -; exacts [n1 o, neg_one_zpow_mul_self3 o]), W.CramerKernelSpan.mono (sc _ 0 b 0).1 (by linarith),
    fun i => boundedIntegral_mono ((sc _ _ _ _).2 (.inl i) (h3 i)) h1, fun j => boundedIntegral_mono ((sc _ _ _ _).2 (.inr j) (h5 j)) h1⟩
theorem exists_dimension_witness_const {level10 : ℕ} (hContainsSL : PureShimuraBounds2.ScaleAtLeast65536 level10) (monoElt : ModelChartReductionBridge) {n : ℕ} (h : n ≤ level10) : ∃ c ≤ PureShimuraBounds2.A 18 level10, PureShimuraBounds2.Schedule.rowSchedule (fun h : W.uniformDimensionWitnessBound => h n) c := by
  obtain ⟨c₁, a, li⟩ := integrality_const_level_five hContainsSL monoElt h
  have g : 1 + n ^ 2 + 2 * n ≤ PureShimuraBounds2.A 5 level10 := by clear a li; repeat' first | (with_reducible first | apply PureShimuraBounds2.Schedule.growth_add2 hContainsSL | apply PureShimuraBounds2.Schedule.pm hContainsSL | apply PureShimuraBounds2.Schedule.scale2 hContainsSL | exact PureShimuraBounds2.Schedule.growth_id hContainsSL | exact PureShimuraBounds2.Schedule.weight_polynomial_matrix_bound hContainsSL | exact PureShimuraBounds2.Schedule.two_pow_mono hContainsSL | exact PureShimuraBounds2.Schedule.hStep16 hContainsSL | apply PureShimuraBounds2.Schedule.growth_const2 hContainsSL | apply PureShimuraBounds2.Setup6.toPoint2 hContainsSL | apply PureShimuraBounds2.Setup6.ad hContainsSL | apply PureShimuraBounds2.Setup6.segmentProfile hContainsSL | apply PureShimuraBounds2.Setup6.scale2 hContainsSL | (apply PureShimuraBounds2.Setup6.standardProductBasis; assumption) | assumption) | exact PureShimuraBounds2.Setup6.constantLift hContainsSL (by decide)
  exact (PureShimuraBounds2.Schedule.exists_le_ack_add (j := 13) (k := 5) (PureShimuraBounds2.Schedule.hRBound7 (PureShimuraBounds2.Setup6.hundred_le_lam hContainsSL) (witness_of_bounded_exponents (PureShimuraBounds2.Setup6.hundred_le_lam hContainsSL) g a le_rfl))).imp fun c p => ⟨p.1, dimension_witness_const_of_bound monoElt li W.Closure4.relation_constant_witness
    (fun e l => by have := l.trans h; clear p g a li; repeat' first | (with_reducible first | apply PureShimuraBounds2.Schedule.growth_add2 hContainsSL | apply PureShimuraBounds2.Schedule.pm hContainsSL | apply PureShimuraBounds2.Schedule.scale2 hContainsSL | exact PureShimuraBounds2.Schedule.growth_id hContainsSL | exact PureShimuraBounds2.Schedule.weight_polynomial_matrix_bound hContainsSL | exact PureShimuraBounds2.Schedule.two_pow_mono hContainsSL | exact PureShimuraBounds2.Schedule.hStep16 hContainsSL | apply PureShimuraBounds2.Schedule.growth_const2 hContainsSL | apply PureShimuraBounds2.Setup6.toPoint2 hContainsSL | apply PureShimuraBounds2.Setup6.ad hContainsSL | apply PureShimuraBounds2.Setup6.segmentProfile hContainsSL | apply PureShimuraBounds2.Setup6.scale2 hContainsSL | (apply PureShimuraBounds2.Setup6.standardProductBasis; assumption) | assumption) | exact PureShimuraBounds2.Setup6.constantLift hContainsSL (by decide)) p.2⟩
end PureShimura2.ModelValuationsAndHeights.upperThreshold
