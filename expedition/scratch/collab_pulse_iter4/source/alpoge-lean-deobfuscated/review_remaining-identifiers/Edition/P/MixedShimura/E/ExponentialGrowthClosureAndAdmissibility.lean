/- Reading edition
Shows functions bounded by powers of exponentials on a half-strip have exponential growth,
that growth passes to products dominated pointwise, and assembles theta ratio closure and
admissible algebra implications.
-/

import Mathlib
import P.MixedShimura.T.ThetaRatioBoundsAndChartCovers
import P.MixedShimura.A.AlgebraicFieldsAndLogDerivatives
set_option autoImplicit false
set_option linter.deprecated false
noncomputable section
namespace MixedShimura2.AnalyticUniformization
open Matrix Complex Filter Topology Metric Siegel2 Siegel2.AnalyticUniformization
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

section
open MvPolynomial
theorem theta_ratio_closure : ThetaRatioClosureStatement := by
  intro A κ _ points θ 𝒰 c₀ hc
  have hπ : (∏ k ∈ 𝒰, (X k : MvPolynomial κ ℂ)).IsHomogeneous 𝒰.card := by
    simpa using IsHomogeneous.prod 𝒰 (fun i => (X i : MvPolynomial κ ℂ)) (fun _ => 1) fun i _ => isHomogeneous_X ℂ i
  set D : MvPolynomial κ ℂ := X c₀ * ∏ k ∈ 𝒰, X k with hD
  have hDHom : D.IsHomogeneous (1 + 𝒰.card) := (isHomogeneous_X ℂ c₀).mul hπ
  have hNonzero : ∀ T ∈ nonvanishingLocus points θ 𝒰, θ T c₀ ≠ 0 := fun T h => Finset.prod_ne_zero_iff.1 h.2 _ hc
  have hEvalD : ∀ T, eval (θ T) D = θ T c₀ * ∏ k ∈ 𝒰, θ T k := fun T => by simp [hD]
  have hHomRep : ∀ j, ∃ Q : MvPolynomial κ ℂ, Q.IsHomogeneous (1 + 𝒰.card) ∧
      ∀ T ∈ nonvanishingLocus points θ 𝒰, eval (θ T) Q = eval (θ T) D * ratioCoords2 θ c₀ 𝒰 T j := by
    rintro (_ | k)
    · refine ⟨X c₀ ^ (1 + 𝒰.card), isHomogeneous_X_pow _ _, fun T h => ?_⟩
      rw [hEvalD, mul_assoc, show ratioCoords2 θ c₀ 𝒰 T none = θ T c₀ ^ 𝒰.card / ∏ k ∈ 𝒰, θ T k from rfl,
        mul_div_cancel₀ _ h.2, map_pow, eval_X, pow_add, pow_one]
    · refine ⟨X k * ∏ k ∈ 𝒰, X k, (isHomogeneous_X ℂ k).mul hπ, fun T h => ?_⟩
      rw [hEvalD, mul_right_comm, show ratioCoords2 θ c₀ 𝒰 T (some k) = θ T k / θ T c₀ from rfl, mul_div_cancel₀ _ (hNonzero T h)]
      simp
  have hHomPow : ∀ f : MvPolynomial (Option κ) ℂ, ∃ (n : ℕ) (Q : MvPolynomial κ ℂ), Q.IsHomogeneous ((1 + 𝒰.card) * n) ∧
      ∀ T ∈ nonvanishingLocus points θ 𝒰, eval (θ T) Q = eval (θ T) D ^ n * eval (ratioCoords2 θ c₀ 𝒰 T) f := fun f => by
    induction f using MvPolynomial.induction_on with
    | C a => exact ⟨0, C a, isHomogeneous_C _ _, fun T _ => by simp⟩
    | add p q hp hq =>
      obtain ⟨n, P, h1, h2⟩ := hp
      obtain ⟨n', Q, h3, h4⟩ := hq
      refine ⟨n + n', P * D ^ n' + D ^ n * Q, by
        rw [mul_add]; exact (h1.mul (hDHom.pow n')).add ((hDHom.pow n).mul h3), fun T h => ?_⟩
      simp only [map_add, map_mul, map_pow, h2 T h, h4 T h]
      ring
    | mul_X p j hp =>
      obtain ⟨n, P, h1, h2⟩ := hp
      obtain ⟨Q, h3, h4⟩ := hHomRep j
      refine ⟨n + 1, P * Q, by rw [mul_add, mul_one]; exact h1.mul h3, fun T h => ?_⟩
      simp only [map_mul, h2 T h, h4 T h, eval_X]
      ring
  have hPolyRep : ∀ f : MvPolynomial (Option κ) ℂ, ∃ Φ ∈ F.coordForm θ, ∀ T ∈ points,
      (Φ T ≠ 0 ↔ T ∈ nonvanishingLocus points θ 𝒰 ∧ eval (ratioCoords2 θ c₀ 𝒰 T) f ≠ 0) := fun f => by
    obtain ⟨n, Q, h1, h2⟩ := hHomPow f
    refine ⟨fun T => eval (θ T) (D * Q), ⟨_, _, hDHom.mul h1, fun _ => trivial, rfl⟩, fun T hT => ⟨fun h => ?_, fun h => ?_⟩⟩
    · simp only [map_mul (eval (θ T)) D, mul_ne_zero_iff] at h
      have hO : T ∈ nonvanishingLocus points θ 𝒰 := ⟨hT, right_ne_zero_of_mul (hEvalD T ▸ h.1)⟩
      exact ⟨hO, right_ne_zero_of_mul (h2 T hO ▸ h.2)⟩
    · have h3 : eval (θ T) D ≠ 0 := hEvalD T ▸ mul_ne_zero (hNonzero T h.1) h.1.2
      simp only [map_mul (eval (θ T)) D, h2 T h.1]
      exact mul_ne_zero h3 (mul_ne_zero (pow_ne_zero _ h3) h.2)
  refine ⟨hPolyRep, fun family W hW ⟨hWSub, hWVar⟩ => ?_⟩
  have dehomogenizePermuted : ∀ k (P : MvPolynomial κ ℂ), P.IsHomogeneous k → ∀ T ∈ nonvanishingLocus points θ 𝒰,
      (eval (ratioCoords2 θ c₀ 𝒰 T) (rename some P) = 0 ↔ eval (θ T) P = 0) := fun k P hP T h => by
    rw [eval_rename, show ratioCoords2 θ c₀ 𝒰 T ∘ some = (θ T c₀)⁻¹ • θ T from funext fun k => div_eq_inv_mul _ _, toFiltration_smul2 hP,
      mul_eq_zero_iff_left (pow_ne_zero _ (inv_ne_zero (hNonzero T h)))]
  have hmem : ∀ f, f ∈ vanishingIdeal ℂ (ratioCoords2 θ c₀ 𝒰 '' (W ∩ nonvanishingLocus points θ 𝒰)) ↔
      ∀ T ∈ W ∩ nonvanishingLocus points θ 𝒰, eval (ratioCoords2 θ c₀ 𝒰 T) f = 0 := fun f =>
    ⟨fun h T hT => h _ ⟨T, hT, rfl⟩, by rintro h _ ⟨T, hT, rfl⟩; exact h T hT⟩
  obtain ⟨𝒯, hTFin, hWEq⟩ := hW.1
  have hWSubset : ∀ T ∈ W, T ∈ points := fun T h => (hWEq ▸ h : T ∈ {τ ∈ points | ∀ f ∈ 𝒯, f τ = 0}).1
  refine ⟨vanishingIdeal ℂ (ratioCoords2 θ c₀ 𝒰 '' (W ∩ nonvanishingLocus points θ 𝒰)), ⟨fun h => ?_, fun {f f'} h => ?_⟩, fun z hz => ?_,
    fun T hT => ⟨fun h => ?_, fun h f hf => (hmem f).1 hf T ⟨h, hT⟩⟩⟩
  · simpa using (hmem 1).1 (h ▸ Submodule.mem_top) hWSub hWVar
  · obtain ⟨Φ, h1, h2⟩ := hPolyRep f
    obtain ⟨Φ', h3, h4⟩ := hPolyRep f'
    refine (hW.2.2 _ _ ⟨{Φ}, Set.singleton_subset_iff.2 h1, rfl⟩ ⟨{Φ'}, Set.singleton_subset_iff.2 h3, rfl⟩
      fun T hT => ?_).imp (fun h5 => (hmem f).2 fun T hT => by_contra fun hNot =>
        (h2 T hT.2.1).2 ⟨hT.2, hNot⟩ ((h5 hT.1).2 Φ rfl)) fun h5 => (hmem f').2 fun T hT => by_contra fun hNot =>
        (h4 T hT.2.1).2 ⟨hT.2, hNot⟩ ((h5 hT.1).2 Φ' rfl)
    by_cases h5 : Φ T = 0
    · exact Or.inl ⟨hWSubset T hT, fun _ h => h ▸ h5⟩
    · refine Or.inr ⟨hWSubset T hT, fun _ h' => h' ▸ by_contra fun hNot => ?_⟩
      obtain ⟨h7, hNeZero⟩ := (h2 T (hWSubset T hT)).1 h5
      exact mul_ne_zero hNeZero ((h4 T (hWSubset T hT)).1 hNot).2 (map_mul (eval _) f f' ▸ (hmem _).1 h T ⟨hT, h7⟩)
  · have hz' : ∀ f, (∀ T ∈ nonvanishingLocus points θ 𝒰, eval (ratioCoords2 θ c₀ 𝒰 T) f = 0) → eval z f = 0 := fun f h =>
      hz f ((hmem f).2 fun T hT => h T hT.2)
    have hzc0 : z (some c₀) = 1 := by
      have := hz' (X (some c₀) - 1) fun T h => by simp [ratioCoords2, F.embed2, hNonzero T h]
      rwa [(eval z).map_sub, eval_X, (eval z).map_one, sub_eq_zero] at this
    have hzProd : z none * ∏ k ∈ 𝒰, z (some k) = 1 := by
      have := hz' (X none * ∏ k ∈ 𝒰, X (some k) - 1) fun T h => by
        have h1 := hNonzero T h
        have h2 := h.2
        simp only [map_sub, map_mul, map_prod, map_one, eval_X, ratioCoords2, Option.elim, F.embed2, Finset.prod_div_distrib,
          Finset.prod_const]
        field_simp
        ring
      rw [(eval z).map_sub, (eval z).map_mul, eval_prod, (eval z).map_one, sub_eq_zero] at this
      simpa only [eval_X] using this
    obtain ⟨T, hT, s, -, h⟩ := family (z ∘ some) (right_ne_zero_of_mul_eq_one hzProd) fun k P hP h0 => by
      rw [← eval_rename]
      exact hz' _ fun T hT => (dehomogenizePermuted k P hP T hT).2 (h0 T hT.1)
    have h1 : ∀ k, z (some k) = s * θ T k := congrFun h
    simp only [h1, Finset.prod_mul_distrib, Finset.prod_const] at hzc0 hzProd
    have h2 : ∏ k ∈ 𝒰, θ T k ≠ 0 := right_ne_zero_of_mul (right_ne_zero_of_mul_eq_one hzProd)
    have h3 : s ^ 𝒰.card * θ T c₀ ^ 𝒰.card = 1 := by rw [← mul_pow, hzc0, one_pow]
    refine ⟨T, ⟨hT, h2⟩, funext ?_⟩
    rintro (_ | k)
    · refine (div_eq_iff h2).2 ?_
      linear_combination (-θ T c₀ ^ 𝒰.card) * hzProd + (z none * ∏ k ∈ 𝒰, θ T k) * h3
    · refine (div_eq_iff (right_ne_zero_of_mul_eq_one hzc0)).2 ?_
      rw [h1]
      linear_combination (-θ T k) * hzc0
  · rw [hWEq]
    refine ⟨hT.1, fun Φ hΦ => ?_⟩
    obtain ⟨k, P, hP, -, rfl⟩ := hTFin hΦ
    exact (dehomogenizePermuted k P hP T hT).1 (h _ ((hmem _).2 fun T' hT' => (dehomogenizePermuted k P hP T' hT'.2).2
      ((hWEq ▸ hT'.1 : T' ∈ {τ ∈ points | ∀ f ∈ 𝒯, f τ = 0}).2 _ hΦ)))
end

open Module in
theorem exists_subfamily_separating {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ]
    [DecidableEq κ] (φ : ι → Dual ℂ (κ → ℂ)) (h : ∀ z : κ → ℂ, (∀ i, φ i z = 0) → z = 0) :
    ∃ f : κ → ι, ∀ z : κ → ℂ, (∀ p, φ (f p) z = 0) → z = 0 := by
  let T : (κ → ℂ) →ₗ[ℂ] ι → ℂ := LinearMap.pi φ
  have hT : Function.Injective T := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    exact fun z hz => h z fun i => congrFun hz i
  have hSpanTop : Submodule.span ℂ (Set.range φ) = ⊤ := by
    refine Submodule.eq_top_iff'.mpr fun ψ => ?_
    obtain ⟨χ, rfl⟩ := LinearMap.dualMap_surjective_of_injective hT ψ
    have hχ : T.dualMap χ = ∑ i, χ (fun j => if i = j then 1 else 0) • φ i := by
      refine LinearMap.ext fun z => ?_
      simp [LinearMap.dualMap_apply, LinearMap.pi_apply_eq_sum_univ χ (T z), T, mul_comm]
    rw [hχ]
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  obtain ⟨μ, a, -, hs, hli⟩ := exists_linearIndependent' ℂ φ
  let B : Basis μ ℂ (Dual ℂ (κ → ℂ)) := Basis.mk hli (by rw [hs, hSpanTop])
  let e : μ ≃ κ := B.indexEquiv (Pi.basisFun ℂ κ).dualBasis
  refine ⟨fun p => a (e.symm p), fun z hz => ?_⟩
  have hB : ∀ k, Dual.eval ℂ (κ → ℂ) z (B k) = 0 := fun k => by
    simpa [B] using hz (e k)
  have h0 : Dual.eval ℂ (κ → ℂ) z = 0 := B.ext fun k => by simpa using hB k
  exact (forall_dual_apply_eq_zero_iff ℂ z).mp fun ψ => by
    simpa using LinearMap.congr_fun h0 ψ


theorem exp_poly_of_power_bound {F : ℂ → ℂ} (C C' : ℝ) (n : ℕ) (hC' : 0 ≤ C')
    (h : ∀ u : ℂ, |u.re| ≤ 1 → 1 ≤ u.im → ‖F u‖ ≤ C * (C' * Real.exp (C' * u.im)) ^ n) : ExpGrowthBounded F := by
  refine ⟨|C| * C' ^ n + n * C', fun u h1 h2 => (h u h1 h2).trans ?_⟩
  rw [mul_pow, ← Real.exp_nat_mul, ← mul_assoc, ← mul_assoc]
  exact mul_le_mul ((mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity)).trans
    (le_add_of_nonneg_right (by positivity))) (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_left (by positivity)) (by linarith))) (Real.exp_pos _).le (by positivity)

theorem exp_poly_of_le_mul {F F' H : ℂ → ℂ} (h : ExpGrowthBounded F) (h' : ExpGrowthBounded F') (hH : ∀ u ∈ upperHalf, ‖H u‖ ≤ ‖F u‖ * ‖F' u‖) : ExpGrowthBounded H := by
  obtain ⟨C, h⟩ := h
  obtain ⟨C', h'⟩ := h'
  have k : ∀ (A : ℝ) (u : ℂ), A ≤ |C| + |C'| → 1 ≤ u.im →
      A * Real.exp (A * u.im) ≤ (|C| + |C'|) * Real.exp ((|C| + |C'|) * u.im) := fun A u h1 h2 =>
    mul_le_mul h1 (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right h1 (by linarith))) (Real.exp_pos _).le (by positivity)
  refine exp_poly_of_power_bound 1 (|C| + |C'|) 2 (by positivity) fun u h1 h2 => (hH u (lt_of_lt_of_le one_pos h2)).trans ?_
  rw [one_mul, sq]
  exact mul_le_mul ((h u h1 h2).trans (k C u (by linarith [le_abs_self C, abs_nonneg C']) h2))
    ((h' u h1 h2).trans (k C' u (by linarith [le_abs_self C', abs_nonneg C]) h2)) (norm_nonneg _) (by positivity)

theorem admissible_algebra_implication : AdmissibleAlgebraImplication := by
  intro _ hAux entrywiseLin exists_layer_bound hNormDelta hCoordData g r M c 𝒯 hG 𝒰 hPowLe c₀ hc₀ U ⟨hΓ, hOmegaPos, hx⟩ hU
  classical
  obtain ⟨hab, hcSpec, 𝓗, hH, hSelection, hDerivative, hProd, -⟩ := entrywiseLin g r
  set θ : Point3 (g + r) → ℂ := fun v => ∏ k ∈ 𝒰, co M (sym v) k with hθ
  have hmem : ∀ v, v ∈ U.Ω ↔ v ∈ HasEqualityFactorization g r ∧ θ v ≠ 0 := fun v => by rw [hOmegaPos]; rfl
  have hThetaMem : θ ∈ 𝓗 := finset_prod_mem _ fun k => hProd M k
  have hThetaPow : ∀ k, θ ^ k ∈ 𝓗 := fun k => 𝓗.pow_mem hThetaMem k
  let 𝓜 : Subalgebra ℂ (Point3 (g + r) → ℂ) :=
    { carrier := {φ | ∃ (k : ℕ) (F : Point3 (g + r) → ℂ), F ∈ 𝓗 ∧ ∀ v ∈ U.Ω, φ v * θ v ^ k = F v}
      mul_mem' := by
        rintro φ ψ ⟨k, F, hF, h⟩ ⟨k', F', hF', h'⟩
        refine ⟨k + k', F * F', 𝓗.mul_mem hF hF', fun v hWitness => ?_⟩
        simp only [Pi.mul_apply, ← h v hWitness, ← h' v hWitness]
        ring
      add_mem' := by
        rintro φ ψ ⟨k, F, hF, h⟩ ⟨k', F', hF', h'⟩
        refine ⟨k + k', F * θ ^ k' + F' * θ ^ k, 𝓗.add_mem (𝓗.mul_mem hF (hThetaPow _)) (𝓗.mul_mem hF' (hThetaPow _)),
          fun v hWitness => ?_⟩
        simp only [Pi.mul_apply, Pi.add_apply, Pi.pow_apply, ← h v hWitness, ← h' v hWitness]
        ring
      algebraMap_mem' := fun c => ⟨0, _, 𝓗.algebraMap_mem c, fun v _ => by simp⟩ }
  have hHAnalytic : ∀ F ∈ 𝓗, ∀ v ∈ U.Ω, AnalyticAt ℂ F v := fun F hF v hWitness => ((hH F).1 hF).1 v ((hmem v).1 hWitness).1
  have han : ∀ φ ∈ 𝓜, AnalyticOnNhd ℂ φ U.Ω := by
    rintro φ ⟨k, F, hF, h⟩ v hWitness
    refine ((hHAnalytic F hF v hWitness).div (hHAnalytic _ (hThetaPow k) v hWitness) (pow_ne_zero k ((hmem v).1 hWitness).2)).congr ?_
    filter_upwards [U.isOpen.mem_nhds hWitness] with y hy
    rw [Pi.div_apply, ← h y hy, Pi.pow_apply, mul_div_cancel_right₀ _ (pow_ne_zero k ((hmem y).1 hy).2)]
  have hNonzero : ∀ v ∈ U.Ω, ∀ k ∈ 𝒰, co M (sym v) k ≠ 0 := fun v hWitness => Finset.prod_ne_zero_iff.1 ((hmem v).1 hWitness).2
  have hsub : ∀ F ∈ 𝓗, F ∈ 𝓜 := fun F hF => ⟨0, F, hF, fun v _ => by simp⟩
  have hinv : ∀ k ∈ 𝒰, (fun v => (co M (sym v) k)⁻¹) ∈ 𝓜 := fun k hk =>
    ⟨1, _, finset_prod_mem (𝒰.erase k) fun j => hProd M j, fun v hWitness => by
      simp only [pow_one, hθ, ← Finset.mul_prod_erase _ _ hk, inv_mul_cancel_left₀ (hNonzero v hWitness k hk)]⟩
  have t1 : ∀ F ∈ 𝓗, ShiftChainCondition U F := fun F hF β hβ => by
    obtain ⟨-, C, n, h⟩ := (hH F).1 hF
    obtain ⟨C', h1, h2⟩ := hNormDelta g r _ U hU β hβ
    exact exp_poly_of_power_bound C C' n (by linarith) fun u a b => h _ (hU.mem _ (hβ.2.1 (lt_of_lt_of_le one_pos b))) _
      (one_le_mul_of_one_le_of_one_le h1 (Real.one_le_exp (by positivity))) (h2 u a b)
  have t2 : ∀ k ∈ 𝒰, ShiftChainCondition U fun v => (co M (sym v) k)⁻¹ := fun k hk β hβ => by
    obtain ⟨C, n, h⟩ := exists_layer_bound g M 𝒯 hG.grading_rep
    obtain ⟨C', h1, h2⟩ := hNormDelta g r _ U hU β hβ
    refine exp_poly_of_le_mul (shift_condition_of_poly_bound (φ := fun v => (((2 + ‖U.x v‖) ^ (𝒰.card + 1) : ℝ) : ℂ)) 1 (𝒰.card + 1) zero_le_one
      (fun v _ => by rw [Complex.norm_real, Real.norm_of_nonneg (by positivity), one_mul]) β hβ)
      (exp_poly_of_power_bound (F := fun u => ((‖thetaConstantAtLevel M (tau2 (sym (β u)))‖⁻¹ : ℝ) : ℂ)) C C' n (by linarith) fun u a b => ?_) fun u hu => ?_
    · have hm := hU.mem _ (hβ.2.1 (lt_of_lt_of_le one_pos b))
      have h0 : sym (upperTriangularCoords (tau2 (sym (β u)))) = tau2 (sym (β u)) := sym_unsym_of_transpose_eq hm.2.1
      have := h (upperTriangularCoords (tau2 (sym (β u)))) (by show sym _ ∈ siegelProof g; rw [h0]; exact hm.2) _
        (one_le_mul_of_one_le_of_one_le h1 (Real.one_le_exp (by positivity))) (h2 u a b).1
      rwa [Complex.norm_real, Real.norm_of_nonneg (by positivity), ← h0]
    · have hWitness := hβ.2.1 hu
      obtain ⟨j, hj⟩ := hPowLe.2 none
      have h3 : 0 < ‖thetaConstantAtLevel M (tau2 (sym (β u)))‖ := norm_pos_iff.2 fun h0 => hNonzero _ hWitness _ hj (by rw [co_none, h0]; rfl)
      have h4 : ‖thetaConstantAtLevel M (tau2 (sym (β u)))‖ ≤ ‖co M (sym (β u))‖ :=
        (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun j => co_none M _ j ▸ norm_le_pi_norm _ _
      have h5 := (theta_norm_le_ratio_bound (X := siegelBlockMatrices g r) (θ := co M) (T := sym (β u)) hc₀ ((hmem _).1 hWitness)).2 k hk
      rw [Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity),
        norm_inv, ← div_eq_mul_inv, le_div_iff₀ h3, inv_mul_le_iff₀ (norm_pos_iff.2 (hNonzero _ hWitness k hk)), mul_comm, hx]
      exact h4.trans h5
  have hMulClosed : ∀ φ ψ, ShiftChainCondition U φ → ShiftChainCondition U ψ → ShiftChainCondition U (φ * ψ) := fun φ ψ h h' β hβ =>
    exp_poly_of_le_mul (h β hβ) (h' β hβ) fun u _ => norm_mul_le _ _
  have hProdCond : ShiftChainCondition U (∏ k ∈ 𝒰, fun v => (co M (sym v) k)⁻¹) := Finset.prod_induction _ _ hMulClosed (t1 1 𝓗.one_mem) t2
  have hShiftAll : ∀ φ ∈ 𝓜, ShiftChainCondition U φ := by
    rintro φ ⟨k, F, hF, h⟩ β hβ
    have h1 : ShiftChainCondition U ((∏ k ∈ 𝒰, fun v => (co M (sym v) k)⁻¹) ^ k) := by
      clear h
      induction k with
      | zero => exact t1 1 𝓗.one_mem
      | succ k ih => rw [pow_succ]; exact hMulClosed _ _ ih hProdCond
    refine exp_poly_of_le_mul (t1 F hF β hβ) (h1 β hβ) fun u hu => le_of_eq ?_
    rw [← norm_mul, ← h _ (hβ.2.1 hu), Pi.pow_apply, Finset.prod_apply, Finset.prod_inv_distrib, inv_pow,
      mul_inv_cancel_right₀ (pow_ne_zero _ ((hmem _).1 (hβ.2.1 hu)).2)]
  refine ⟨𝓜, fun F hF => hsub F ((hH F).2 hF), hinv, fun φ hφ => ⟨hShiftAll φ hφ, ?_⟩, fun P f hP ⟨v1, hv1, hch⟩ =>
    ⟨han, ?_, fun p => ⟨hsub _ (hSelection p), hx ▸ 𝓜.mul_mem (hsub _ (hProd M (f p))) (hinv _ hc₀)⟩,
      fun φ hφ hi => (hCoordData _ _ U P _ hP hU.conn).2 v1 hv1 hch φ (han φ hφ) hi (hShiftAll φ hφ), (hCoordData _ _ U P _ hP hU.conn).1⟩⟩
  · obtain ⟨k, F, hF, h⟩ := hφ
    convert hAux _ _ (θ * F) hab hcSpec ((hH _).1 (𝓗.mul_mem hThetaMem hF)).1 using 1
    ext v
    refine ⟨fun hWitness => ⟨((hmem v).1 hWitness.1).1, mul_ne_zero ((hmem v).1 hWitness.1).2
      (h v hWitness.1 ▸ mul_ne_zero hWitness.2 (pow_ne_zero _ ((hmem v).1 hWitness.1).2))⟩, fun hWitness => ?_⟩
    have h1 := (hmem v).2 ⟨hWitness.1, left_ne_zero_of_mul hWitness.2⟩
    exact ⟨h1, left_ne_zero_of_mul (h v h1 ▸ right_ne_zero_of_mul hWitness.2)⟩
  · intro φ hφ z
    obtain ⟨k, F, hF, h⟩ := id hφ
    refine ⟨k + k, _, 𝓗.sub_mem (𝓗.mul_mem (hDerivative F hF z) (hThetaPow k)) (𝓗.mul_mem hF (hDerivative _ (hThetaPow k) z)), fun v hWitness => ?_⟩
    have h1 : F =ᶠ[𝓝 v] φ * θ ^ k := Filter.mem_of_superset (U.isOpen.mem_nhds hWitness) fun y hy => (h y hy).symm
    simp only [Pi.sub_apply, Pi.mul_apply]
    rw [h1.fderiv_eq, fderiv_mul (han φ hφ v hWitness).differentiableAt (hHAnalytic _ (hThetaPow k) v hWitness).differentiableAt, ← h v hWitness]
    simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, smul_eq_mul, Pi.pow_apply]
    ring

end MixedShimura2.AnalyticUniformization
