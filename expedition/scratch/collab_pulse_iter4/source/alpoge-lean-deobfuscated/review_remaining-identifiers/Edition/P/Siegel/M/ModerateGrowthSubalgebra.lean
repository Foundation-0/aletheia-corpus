/- Reading edition
Defines the complex subalgebra of functions on the Siegel domain bounded polynomially in a
size parameter, shows moderate-growth functions and determinant norms lie in it, and
assembles theta-form bounds.
-/

import Mathlib
import P.Siegel.S.SymmetricCoordinatesAndMatrixCalculus
set_option autoImplicit false
set_option linter.deprecated false
noncomputable section
namespace Siegel2.AnalyticUniformization
open Matrix Complex Filter Topology Metric
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

variable {g : ℕ}

theorem SizeAtMost2.mono {v : Point3 g} (hWitness : v ∈ heightSubmodule g) {X X' : ℝ} (h : SizeAtMost2 v X) (hX : X ≤ X') : SizeAtMost2 v X' :=
  ⟨fun p => (h.1 p).trans hX, fun m => (h.2 m).trans (mul_le_mul_of_nonneg_right hX
    (by simpa using hWitness.2.posSemidef.dotProduct_mulVec_nonneg m))⟩

def moderateGrowthSubalgebra (g : ℕ) : Subalgebra ℂ (Point3 g → ℂ) where
  carrier := {F | ∃ (C : ℝ) (n : ℕ), 0 ≤ C ∧ ∀ v ∈ heightSubmodule g, ∀ X : ℝ, 1 ≤ X → SizeAtMost2 v X → ‖F v‖ ≤ C * X ^ n}
  mul_mem' := by
    rintro F F' ⟨C, n, hC, h⟩ ⟨C', n', hC', h'⟩
    refine ⟨C * C', n + n', mul_nonneg hC hC', fun v hWitness X hX hs => ?_⟩
    rw [Pi.mul_apply, norm_mul, pow_add, mul_mul_mul_comm]
    exact mul_le_mul (h v hWitness X hX hs) (h' v hWitness X hX hs) (norm_nonneg _) (by positivity)
  add_mem' := by
    rintro F F' ⟨C, n, hC, h⟩ ⟨C', n', hC', h'⟩
    refine ⟨C + C', n + n', add_nonneg hC hC', fun v hWitness X hX hs => (norm_add_le _ _).trans ?_⟩
    rw [add_mul]
    exact add_le_add
      ((h v hWitness X hX hs).trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hX (by omega)) hC))
      ((h' v hWitness X hX hs).trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hX (by omega)) hC'))
  algebraMap_mem' := fun c => ⟨‖c‖, 0, norm_nonneg _, fun v _ X _ _ => by simp⟩

theorem IsModerateGrowth.moderateGrowthSubalgebra {F : Point3 g → ℂ} (h : IsModerateGrowth F) : F ∈ moderateGrowthSubalgebra g := by
  obtain ⟨-, C, n, h⟩ := h
  exact ⟨|C|, n, abs_nonneg _, fun v hWitness X hX hs =>
    (h v hWitness X hX hs).trans (mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity))⟩

theorem norm_det_den_mem_moderateGrowth (γ : SubFamily g) : (fun v : Point3 g => ((‖(den γ.1 (sym v)).det‖ : ℝ) : ℂ)) ∈ moderateGrowthSubalgebra g := by
  have hs : EntrywiseMem (moderateGrowthSubalgebra g) (sym (g := g)) := fun i j =>
    ⟨1, 1, zero_le_one, fun v _ X _ hs => by simpa [sym_apply_eq_coord] using hs.1 _⟩
  obtain ⟨C, n, hC, h⟩ := EntrywiseMem.det (𝓜 := moderateGrowthSubalgebra g) (f := fun v => den γ.1 (sym v)) fun i j =>
    (moderateGrowthSubalgebra g).add_mem (((EntrywiseMem.const _).mul hs) i j) (const_mem4 _)
  exact ⟨C, n, hC, fun v hWitness X hX hs => by simpa using h v hWitness X hX hs⟩

theorem exists_bound_pow_mul_exp_neg (N : ℕ) {δ : ℝ} (hδ : 0 < δ) : ∃ C : ℝ, ∀ t : ℝ, 0 ≤ t →
    (1 + t) ^ N * Real.exp (-(δ * t)) ≤ C := by
  refine ⟨N.factorial * Real.exp δ / δ ^ N, fun t ht => ?_⟩
  have h := Real.pow_div_factorial_le_exp (δ * (1 + t)) (by positivity) N
  rw [div_le_iff₀ (by positivity), mul_pow, mul_add, mul_one, Real.exp_add] at h
  rw [le_div_iff₀ (by positivity), Real.exp_neg]
  have h2 := Real.exp_pos (δ * t)
  calc (1 + t) ^ N * (Real.exp (δ * t))⁻¹ * δ ^ N = δ ^ N * (1 + t) ^ N * (Real.exp (δ * t))⁻¹ := by ring
    _ ≤ Real.exp δ * Real.exp (δ * t) * N.factorial * (Real.exp (δ * t))⁻¹ := by gcongr
    _ = _ := by field_simp

theorem latticeBound_mono {c c' : ℝ} (h0 : 0 < c') (hc : c' ≤ c) {τ : CoordinateFamily g} (h : IsReduced3 c τ) : IsReduced3 c' τ :=
  ⟨h.1, fun i => hc.trans (h.2.1 i),
    fun i j => (mul_le_mul_of_nonneg_right hc (abs_nonneg _)).trans (h.2.2.1 i j),
    fun m => (mul_le_mul_of_nonneg_right hc (Finset.sum_nonneg fun i _ =>
      mul_nonneg ((h0.le.trans hc).trans (h.2.1 i)) (sq_nonneg _))).trans (h.2.2.2.1 m), h.2.2.2.2⟩

theorem ratIndicator_mul_bound_by_theta_norm (hSum8 : hLambdaBounds) (action_identities_hold : ActionCocycleIdentities) (hLayeredIndex : SizeBoundsUnderAction) {M : ℕ} {c : ℝ} {𝒯 : Finset (Finset (LayeredIndex g M))} (hM : 0 < M)
    (hc : 0 < c) (hB : Base g M c 𝒯) {T : Finset (LayeredIndex g M)} (hT : T ∈ 𝒯) (k : ℕ) {F : Point3 g → ℂ} (hF : IsModerateGrowth F)
    (γ : SubFamily g) : ∃ C : ℝ, 0 ≤ C ∧ ∀ v ∈ heightSubmodule g, IsReduced3 c (sym (act5 γ v)) →
      ‖ratIndicator M T (sym v) * F v‖ ≤ C * ‖thetaConstantAtLevel M (sym v)‖ ^ (k + 4 ^ g) := by
  obtain ⟨C1, h1⟩ := (hLayeredIndex g).2 c hc
  obtain ⟨invConstant, h2⟩ := (hLayeredIndex g).1 γ⁻¹
  obtain ⟨growthConstant, n, hGrowthConstantSpec, h3⟩ := (moderateGrowthSubalgebra g).mul_mem ((moderateGrowthSubalgebra g).pow_mem ((moderateGrowthSubalgebra g).add_mem (moderateGrowthSubalgebra g).one_mem (norm_det_den_mem_moderateGrowth γ)) k)
    hF.moderateGrowthSubalgebra
  obtain ⟨decayConstant, δ, hδ, h4⟩ := hB.decay
  obtain ⟨expBoundConstant, h5⟩ := exists_bound_pow_mul_exp_neg (6 * n) hδ
  obtain ⟨π, ζ, hζ, hπ, hs⟩ := hB.mono γ
  refine ⟨|decayConstant| * (growthConstant * ((|invConstant| + 1) * (|C1| + 1) ^ 6) ^ n) * |expBoundConstant| / δ ^ (k + 4 ^ g), by positivity, fun v hWitness hr => ?_⟩
  obtain ⟨hd, hv', -, hact⟩ := (hSum8 g).2.2.2 γ v hWitness
  obtain ⟨s, hs1, hSEq⟩ := hs _ hWitness
  rw [← ((action_identities_hold g v).2 γ hd).2.1] at hSEq
  set t := imaginaryTrace (sym (act5 γ v)) with ht
  have hTNonneg : 0 ≤ t := Finset.sum_nonneg fun i _ => hc.le.trans (hr.2.1 i)
  have hX : 1 ≤ (|C1| + 1) * (1 + t) := one_le_mul_of_one_le_of_one_le (by simp) (by linarith)
  have hActionBound : SizeAtMost2 (act5 γ v) ((|C1| + 1) * (1 + t)) := by
    have := h1 _ hr
    rw [unsym_sym] at this
    exact this.mono hv' (mul_le_mul_of_nonneg_right (by linarith [le_abs_self C1]) (by linarith))
  have hInverseActionBound := h2 _ hv' _ hX hActionBound
  rw [← hact, inv_mul_cancel, (hSum8 g).2.2.1 v hWitness] at hInverseActionBound
  have hGrowthAtV := h3 v hWitness ((|invConstant| + 1) * ((|C1| + 1) * (1 + t)) ^ 6)
    (one_le_mul_of_one_le_of_one_le (by simp) (one_le_pow₀ hX))
    (hInverseActionBound.mono hWitness (mul_le_mul_of_nonneg_right (by linarith [le_abs_self invConstant]) (by positivity)))
  have hN : 8 * M ^ 2 ≠ 0 := by positivity
  have hζ1 : ∀ i, ‖ζ i‖ = 1 := fun i => by
    have := congrArg norm (hζ i)
    rw [norm_pow, norm_one] at this
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) hN).1 this
  have hNormSSqEqDetNorm : ‖s‖ ^ 2 = ‖(den γ.1 (sym v)).det‖ := by
    have := congrArg norm hs1
    rw [norm_pow, norm_pow, show 16 * M ^ 2 = 2 * (8 * M ^ 2) by ring, pow_mul] at this
    exact (pow_left_inj₀ (by positivity) (norm_nonneg _) hN).1 this
  have hWeightedFBound : ‖s‖ ^ k * ‖F v‖ ≤ growthConstant * ((|invConstant| + 1) * (|C1| + 1) ^ 6) ^ n * (1 + t) ^ (6 * n) := by
    refine le_trans ?_ (hGrowthAtV.trans_eq (by
      rw [pow_mul, mul_pow (|C1| + 1), ← mul_assoc (|invConstant| + 1), mul_pow _ ((1 + t) ^ 6), ← mul_assoc]))
    simp only [Pi.mul_apply, Pi.pow_apply, Pi.add_apply, Pi.one_apply, norm_mul, norm_pow]
    gcongr
    rw [← hNormSSqEqDetNorm, ← Complex.ofReal_one, ← Complex.ofReal_add, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    nlinarith [norm_nonneg s]
  obtain ⟨⟨i, hi⟩, -, hχ⟩ := h4 _ hr
  have hDeltaLeNormProduct : δ ≤ ‖s‖ * ‖thetaConstantAtLevel M (sym v)‖ := by
    obtain ⟨j, rfl⟩ := π.surjective i
    rw [hSEq, norm_mul, norm_mul, hζ1, mul_one] at hi
    exact hi.trans (mul_le_mul_of_nonneg_left (norm_le_pi_norm _ j) (norm_nonneg _))
  have hWeightedDecay : ‖s‖ ^ 4 ^ g * ‖ratIndicator M T (sym v)‖ ≤ |decayConstant| * Real.exp (-(δ * t)) := by
    have := hχ _ (hπ T hT)
    rw [Finset.prod_map] at this
    simp only [Equiv.coe_toEmbedding, hSEq, norm_prod, norm_mul, hζ1, mul_one, Finset.prod_mul_distrib,
      Finset.prod_const, hB.card T hT, norm_pow, one_pow] at this
    rw [ratIndicator, norm_prod]
    exact this.trans (mul_le_mul_of_nonneg_right (le_abs_self _) (Real.exp_pos _).le)
  rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity), norm_mul]
  calc ‖ratIndicator M T (sym v)‖ * ‖F v‖ * δ ^ (k + 4 ^ g)
      ≤ ‖ratIndicator M T (sym v)‖ * ‖F v‖ * (‖s‖ * ‖thetaConstantAtLevel M (sym v)‖) ^ (k + 4 ^ g) := by gcongr
    _ = (‖s‖ ^ 4 ^ g * ‖ratIndicator M T (sym v)‖) * (‖s‖ ^ k * ‖F v‖) * ‖thetaConstantAtLevel M (sym v)‖ ^ (k + 4 ^ g) := by
        rw [mul_pow, pow_add ‖s‖]; ring
    _ ≤ (|decayConstant| * Real.exp (-(δ * t))) * (growthConstant * ((|invConstant| + 1) * (|C1| + 1) ^ 6) ^ n * (1 + t) ^ (6 * n)) *
          ‖thetaConstantAtLevel M (sym v)‖ ^ (k + 4 ^ g) := by gcongr
    _ = |decayConstant| * (growthConstant * ((|invConstant| + 1) * (|C1| + 1) ^ 6) ^ n) * ((1 + t) ^ (6 * n) * Real.exp (-(δ * t))) *
          ‖thetaConstantAtLevel M (sym v)‖ ^ (k + 4 ^ g) := by ring
    _ ≤ _ := by
        gcongr
        exact (h5 t hTNonneg).trans (le_abs_self _)

theorem theta_form_construction_proof : ThetaFormConstructionFromInputs := by
  intro a2 hSum8 action_identities_hold hLayeredIndex g M 𝒯 hL T hT k F hF hFAux
  obtain ⟨hstab, -, hfin, hFamilySpec, -⟩ := a2 g M 𝒯 hL
  obtain ⟨hM, -, c, c', η, hc', hcc, -, hLBound, -, hB⟩ := hL
  have hMapMem : ∀ τ ∈ siegelProof g, upperTriangularCoords τ ∈ heightSubmodule g := fun τ h => by
    show sym _ ∈ siegelProof g
    rwa [(hSum8 g).1 τ h]
  have hinv : ∀ τ ∈ siegelProof g, ∀ τ' ∈ siegelProof g, ∀ s : ℂ, thetaConstantAtLevel M τ' = s • thetaConstantAtLevel M τ →
      ratIndicator M T τ' * F (upperTriangularCoords τ') = s ^ (k + 4 ^ g) * (ratIndicator M T τ * F (upperTriangularCoords τ)) := fun τ hτ τ' hτ' s hs => by
    have h1 : ratIndicator M T τ' = s ^ 4 ^ g * ratIndicator M T τ := by
      simp only [ratIndicator, hs, Pi.smul_apply, smul_eq_mul, Finset.prod_mul_distrib, Finset.prod_const, hB.card T hT]
    by_cases h0 : ratIndicator M T τ = 0
    · simp [h1, h0]
    obtain ⟨γ, hγ, rfl⟩ := hB.sep τ hτ τ' hτ' ⟨s, fun h => hFamilySpec τ' hτ' (by rw [hs, h, zero_smul]), hs⟩
    have h2 : act5 γ (upperTriangularCoords τ) = upperTriangularCoords (act2 γ.1 τ) := by rw [act5, (hSum8 g).1 τ hτ]
    have h3 := hFAux γ hγ _ (hMapMem τ hτ) s (by rwa [h2, (hSum8 g).1 _ hτ', (hSum8 g).1 τ hτ]) (by rwa [(hSum8 g).1 τ hτ])
    rw [h1, ← h2, h3]
    ring
  have hDifferentiableOn : ∀ T' : Finset (LayeredIndex g M), DifferentiableOn ℂ (fun τ : Fin g → Fin g → ℂ => ratIndicator M T' (of τ))
      {τ | of τ ∈ siegelProof g} := fun T' => by
    classical
    unfold ratIndicator
    induction T' using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      simp only [Finset.prod_insert ha]
      exact (hB.holomorphic a).fun_mul ih
  refine ⟨DifferentiableOn.fun_mul (hDifferentiableOn T) fun τ hτ => ?_, hinv, ?_⟩
  · exact (DifferentiableAt.comp (f := fun τ : Fin g → Fin g → ℂ => upperTriangularCoords (of τ)) τ
      (hF.1 _ (hMapMem _ hτ)).differentiableAt (differentiableAt_pi.2 fun p => by
        show DifferentiableAt ℂ (fun τ : Fin g → Fin g → ℂ => τ p.1.1 p.1.2) τ
        fun_prop)).differentiableWithinAt
  choose C hCNonneg hC using ratIndicator_mul_bound_by_theta_norm hSum8 action_identities_hold hLayeredIndex hM hc' hB hT k hF
  have : Fintype (SubFamily g ⧸ diagonal_equalizer_stable g M) := Fintype.ofFinite _
  refine ⟨∑ q : SubFamily g ⧸ diagonal_equalizer_stable g M, C q.out, fun τ hτ => ?_⟩
  obtain ⟨γ, hγ⟩ := hLBound τ hτ
  obtain ⟨h, hh⟩ := QuotientGroup.mk_out_eq_mul (diagonal_equalizer_stable g M) γ
  have hWitness := hMapMem τ hτ
  obtain ⟨hd, hv', -, hact⟩ := (hSum8 g).2.2.2 h.1⁻¹ _ hWitness
  have h1 := hC (γ * h.1) _ hv' (by
    rw [← hact, mul_inv_cancel_right, ((action_identities_hold g _).2 γ ((hSum8 g).2.2.2 γ _ hWitness).1).2.1, (hSum8 g).1 τ hτ]
    exact latticeBound_mono hc' hcc hγ)
  obtain ⟨s, hs0, hs⟩ := (hstab _).1 ((diagonal_equalizer_stable g M).inv_mem h.2) τ hτ
  have h2 : sym (act5 h.1⁻¹ (upperTriangularCoords τ)) = act2 (h.1⁻¹).1 τ := by rw [((action_identities_hold g _).2 _ hd).2.1, (hSum8 g).1 τ hτ]
  have h3 := hinv τ hτ _ hv' s (h2 ▸ hs)
  rw [unsym_sym] at h3
  rw [h3, h2, hs, norm_mul, norm_pow, norm_smul, mul_pow, mul_left_comm,
    mul_le_mul_iff_right₀ (pow_pos (norm_pos_iff.2 hs0) _), ← hh] at h1
  exact h1.trans (mul_le_mul_of_nonneg_right
    (Finset.single_le_sum (f := fun q : SubFamily g ⧸ diagonal_equalizer_stable g M => C q.out) (fun q _ => hCNonneg _) (Finset.mem_univ _))
    (by positivity))

end Siegel2.AnalyticUniformization
