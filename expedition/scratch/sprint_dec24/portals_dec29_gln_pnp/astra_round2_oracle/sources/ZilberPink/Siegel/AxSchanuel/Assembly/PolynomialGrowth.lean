import Mathlib
import ZilberPink.Siegel.AxSchanuel.Assembly.SymmetricCoordinates
set_option autoImplicit false
set_option linter.deprecated false
noncomputable section
namespace SiegelZilberPink.AxSchanuelOnArc
open Matrix Complex Filter Topology Metric
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

variable {g : ℕ}

theorem IsSiegelSizeBounded.mono {v : SymmetricCoordinateSpace g} (hv : v ∈ HS g) {X X' : ℝ} (h : IsSiegelSizeBounded v X) (hX : X ≤ X') : IsSiegelSizeBounded v X' :=
  ⟨fun p => (h.1 p).trans hX, fun m => (h.2 m).trans (mul_le_mul_of_nonneg_right hX
    (by simpa using hv.2.posSemidef.dotProduct_mulVec_nonneg m))⟩

def polB (g : ℕ) : Subalgebra ℂ (SymmetricCoordinateSpace g → ℂ) where
  carrier := {F | ∃ (C : ℝ) (n : ℕ), 0 ≤ C ∧ ∀ v ∈ HS g, ∀ X : ℝ, 1 ≤ X → IsSiegelSizeBounded v X → ‖F v‖ ≤ C * X ^ n}
  mul_mem' := by
    rintro F F' ⟨C, n, hC, h⟩ ⟨C', n', hC', h'⟩
    refine ⟨C * C', n + n', mul_nonneg hC hC', fun v hv X hX hs => ?_⟩
    rw [Pi.mul_apply, norm_mul, pow_add, mul_mul_mul_comm]
    exact mul_le_mul (h v hv X hX hs) (h' v hv X hX hs) (norm_nonneg _) (by positivity)
  add_mem' := by
    rintro F F' ⟨C, n, hC, h⟩ ⟨C', n', hC', h'⟩
    refine ⟨C + C', n + n', add_nonneg hC hC', fun v hv X hX hs => (norm_add_le _ _).trans ?_⟩
    rw [add_mul]
    exact add_le_add
      ((h v hv X hX hs).trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hX (by omega)) hC))
      ((h' v hv X hX hs).trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hX (by omega)) hC'))
  algebraMap_mem' := fun c => ⟨‖c‖, 0, norm_nonneg _, fun v _ X _ _ => by simp⟩

theorem IsHolomorphicModerateGrowth.polB {F : SymmetricCoordinateSpace g → ℂ} (h : IsHolomorphicModerateGrowth F) : F ∈ polB g := by
  obtain ⟨-, C, n, h⟩ := h
  exact ⟨|C|, n, abs_nonneg _, fun v hv X hX hs =>
    (h v hv X hX hs).trans (mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity))⟩

theorem den_polB (γ : Sp g) : (fun v : SymmetricCoordinateSpace g => ((‖(den γ.1 (sym v)).det‖ : ℝ) : ℂ)) ∈ polB g := by
  have hs : HasEntryFunctionsIn (polB g) (sym (g := g)) := fun i j =>
    ⟨1, 1, zero_le_one, fun v _ X _ hs => by simpa [sym_apply] using hs.1 _⟩
  obtain ⟨C, n, hC, h⟩ := HasEntryFunctionsIn.det (𝓜 := polB g) (f := fun v => den γ.1 (sym v)) fun i j =>
    (polB g).add_mem (((HasEntryFunctionsIn.const _).mul hs) i j) (fun_const_mem _)
  exact ⟨C, n, hC, fun v hv X hX hs => by simpa using h v hv X hX hs⟩

theorem pow_mul_exp_le (N : ℕ) {δ : ℝ} (hδ : 0 < δ) : ∃ C : ℝ, ∀ t : ℝ, 0 ≤ t →
    (1 + t) ^ N * Real.exp (-(δ * t)) ≤ C := by
  refine ⟨N.factorial * Real.exp δ / δ ^ N, fun t ht => ?_⟩
  have h := Real.pow_div_factorial_le_exp (δ * (1 + t)) (by positivity) N
  rw [div_le_iff₀ (by positivity), mul_pow, mul_add, mul_one, Real.exp_add] at h
  rw [le_div_iff₀ (by positivity), Real.exp_neg]
  have h2 := Real.exp_pos (δ * t)
  calc (1 + t) ^ N * (Real.exp (δ * t))⁻¹ * δ ^ N = δ ^ N * (1 + t) ^ N * (Real.exp (δ * t))⁻¹ := by ring
    _ ≤ Real.exp δ * Real.exp (δ * t) * N.factorial * (Real.exp (δ * t))⁻¹ := by gcongr
    _ = _ := by field_simp

theorem reduced_mono {c c' : ℝ} (h0 : 0 < c') (hc : c' ≤ c) {τ : Pt g} (h : Reduced c τ) : Reduced c' τ :=
  ⟨h.1, fun i => hc.trans (h.2.1 i),
    fun i j => (mul_le_mul_of_nonneg_right hc (abs_nonneg _)).trans (h.2.2.1 i j),
    fun m => (mul_le_mul_of_nonneg_right hc (Finset.sum_nonneg fun i _ =>
      mul_nonneg ((h0.le.trans hc).trans (h.2.1 i)) (sq_nonneg _))).trans (h.2.2.2.1 m), h.2.2.2.2⟩

theorem exists_norm_chi_mul_le_on_reduced (j2 : J2) (j2g : J2g) (m0f : M0f) {M : ℕ} {c : ℝ} {𝒯 : Finset (Finset (LevelCharacteristic g M))} (hM : 0 < M)
    (hc : 0 < c) (hB : Base g M c 𝒯) {T : Finset (LevelCharacteristic g M)} (hT : T ∈ 𝒯) (k : ℕ) {F : SymmetricCoordinateSpace g → ℂ} (hF : IsHolomorphicModerateGrowth F)
    (γ : Sp g) : ∃ C : ℝ, 0 ≤ C ∧ ∀ v ∈ HS g, Reduced c (sym (actV γ v)) →
      ‖chi M T (sym v) * F v‖ ≤ C * ‖thetaNull₂ M (sym v)‖ ^ (k + 4 ^ g) := by
  obtain ⟨C1, h1⟩ := (m0f g).2 c hc
  obtain ⟨C2, h2⟩ := (m0f g).1 γ⁻¹
  obtain ⟨C3, n, hC3, h3⟩ := (polB g).mul_mem ((polB g).pow_mem ((polB g).add_mem (polB g).one_mem (den_polB γ)) k)
    hF.polB
  obtain ⟨C4, δ, hδ, h4⟩ := hB.decay
  obtain ⟨C5, h5⟩ := pow_mul_exp_le (6 * n) hδ
  obtain ⟨π, ζ, hζ, hπ, hs⟩ := hB.mono γ
  refine ⟨|C4| * (C3 * ((|C2| + 1) * (|C1| + 1) ^ 6) ^ n) * |C5| / δ ^ (k + 4 ^ g), by positivity, fun v hv hr => ?_⟩
  obtain ⟨hd, hv', -, hact⟩ := (j2 g).2.2.2 γ v hv
  obtain ⟨s, hs1, hs2⟩ := hs _ hv
  rw [← ((j2g g v).2 γ hd).2.1] at hs2
  set t := trIm (sym (actV γ v)) with ht
  have ht0 : 0 ≤ t := Finset.sum_nonneg fun i _ => hc.le.trans (hr.2.1 i)
  have hX : 1 ≤ (|C1| + 1) * (1 + t) := one_le_mul_of_one_le_of_one_le (by simp) (by linarith)
  have z1 : IsSiegelSizeBounded (actV γ v) ((|C1| + 1) * (1 + t)) := by
    have := h1 _ hr
    rw [crd_sym] at this
    exact this.mono hv' (mul_le_mul_of_nonneg_right (by linarith [le_abs_self C1]) (by linarith))
  have z2 := h2 _ hv' _ hX z1
  rw [← hact, inv_mul_cancel, (j2 g).2.2.1 v hv] at z2
  have z3 := h3 v hv ((|C2| + 1) * ((|C1| + 1) * (1 + t)) ^ 6)
    (one_le_mul_of_one_le_of_one_le (by simp) (one_le_pow₀ hX))
    (z2.mono hv (mul_le_mul_of_nonneg_right (by linarith [le_abs_self C2]) (by positivity)))
  have hN : 8 * M ^ 2 ≠ 0 := by positivity
  have hζ1 : ∀ i, ‖ζ i‖ = 1 := fun i => by
    have := congrArg norm (hζ i)
    rw [norm_pow, norm_one] at this
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) hN).1 this
  have hs3 : ‖s‖ ^ 2 = ‖(den γ.1 (sym v)).det‖ := by
    have := congrArg norm hs1
    rw [norm_pow, norm_pow, show 16 * M ^ 2 = 2 * (8 * M ^ 2) by ring, pow_mul] at this
    exact (pow_left_inj₀ (by positivity) (norm_nonneg _) hN).1 this
  have z4 : ‖s‖ ^ k * ‖F v‖ ≤ C3 * ((|C2| + 1) * (|C1| + 1) ^ 6) ^ n * (1 + t) ^ (6 * n) := by
    refine le_trans ?_ (z3.trans_eq (by
      rw [pow_mul, mul_pow (|C1| + 1), ← mul_assoc (|C2| + 1), mul_pow _ ((1 + t) ^ 6), ← mul_assoc]))
    simp only [Pi.mul_apply, Pi.pow_apply, Pi.add_apply, Pi.one_apply, norm_mul, norm_pow]
    gcongr
    rw [← hs3, ← Complex.ofReal_one, ← Complex.ofReal_add, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    nlinarith [norm_nonneg s]
  obtain ⟨⟨i, hi⟩, -, hχ⟩ := h4 _ hr
  have z5 : δ ≤ ‖s‖ * ‖thetaNull₂ M (sym v)‖ := by
    obtain ⟨j, rfl⟩ := π.surjective i
    rw [hs2, norm_mul, norm_mul, hζ1, mul_one] at hi
    exact hi.trans (mul_le_mul_of_nonneg_left (norm_le_pi_norm _ j) (norm_nonneg _))
  have z6 : ‖s‖ ^ 4 ^ g * ‖chi M T (sym v)‖ ≤ |C4| * Real.exp (-(δ * t)) := by
    have := hχ _ (hπ T hT)
    rw [Finset.prod_map] at this
    simp only [Equiv.coe_toEmbedding, hs2, norm_prod, norm_mul, hζ1, mul_one, Finset.prod_mul_distrib,
      Finset.prod_const, hB.card T hT, norm_pow, one_pow] at this
    rw [chi, norm_prod]
    exact this.trans (mul_le_mul_of_nonneg_right (le_abs_self _) (Real.exp_pos _).le)
  rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity), norm_mul]
  calc ‖chi M T (sym v)‖ * ‖F v‖ * δ ^ (k + 4 ^ g)
      ≤ ‖chi M T (sym v)‖ * ‖F v‖ * (‖s‖ * ‖thetaNull₂ M (sym v)‖) ^ (k + 4 ^ g) := by gcongr
    _ = (‖s‖ ^ 4 ^ g * ‖chi M T (sym v)‖) * (‖s‖ ^ k * ‖F v‖) * ‖thetaNull₂ M (sym v)‖ ^ (k + 4 ^ g) := by
        rw [mul_pow, pow_add ‖s‖]; ring
    _ ≤ (|C4| * Real.exp (-(δ * t))) * (C3 * ((|C2| + 1) * (|C1| + 1) ^ 6) ^ n * (1 + t) ^ (6 * n)) *
          ‖thetaNull₂ M (sym v)‖ ^ (k + 4 ^ g) := by gcongr
    _ = |C4| * (C3 * ((|C2| + 1) * (|C1| + 1) ^ 6) ^ n) * ((1 + t) ^ (6 * n) * Real.exp (-(δ * t))) *
          ‖thetaNull₂ M (sym v)‖ ^ (k + 4 ^ g) := by ring
    _ ≤ _ := by
        gcongr
        exact (h5 t ht0).trans (le_abs_self _)

theorem M5_of_holds : M5_of := by
  intro a2 j2 j2g m0f g M 𝒯 hL T hT k F hF hlaw
  obtain ⟨hstab, -, hfin, hne, -⟩ := a2 g M 𝒯 hL
  obtain ⟨hM, -, c, c', η, hc', hcc, -, hred, -, hB⟩ := hL
  have hcrd : ∀ τ ∈ siegel g, upperTriangleCoords τ ∈ HS g := fun τ h => by
    show sym _ ∈ siegel g
    rwa [(j2 g).1 τ h]
  have hinv : ∀ τ ∈ siegel g, ∀ τ' ∈ siegel g, ∀ s : ℂ, thetaNull₂ M τ' = s • thetaNull₂ M τ →
      chi M T τ' * F (upperTriangleCoords τ') = s ^ (k + 4 ^ g) * (chi M T τ * F (upperTriangleCoords τ)) := fun τ hτ τ' hτ' s hs => by
    have h1 : chi M T τ' = s ^ 4 ^ g * chi M T τ := by
      simp only [chi, hs, Pi.smul_apply, smul_eq_mul, Finset.prod_mul_distrib, Finset.prod_const, hB.card T hT]
    by_cases h0 : chi M T τ = 0
    · simp [h1, h0]
    obtain ⟨γ, hγ, rfl⟩ := hB.sep τ hτ τ' hτ' ⟨s, fun h => hne τ' hτ' (by rw [hs, h, zero_smul]), hs⟩
    have h2 : actV γ (upperTriangleCoords τ) = upperTriangleCoords (act γ.1 τ) := by rw [actV, (j2 g).1 τ hτ]
    have h3 := hlaw γ hγ _ (hcrd τ hτ) s (by rwa [h2, (j2 g).1 _ hτ', (j2 g).1 τ hτ]) (by rwa [(j2 g).1 τ hτ])
    rw [h1, ← h2, h3]
    ring
  have hchi : ∀ T' : Finset (LevelCharacteristic g M), DifferentiableOn ℂ (fun τ : Fin g → Fin g → ℂ => chi M T' (of τ))
      {τ | of τ ∈ siegel g} := fun T' => by
    classical
    unfold chi
    induction T' using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      simp only [Finset.prod_insert ha]
      exact (hB.hol a).fun_mul ih
  refine ⟨DifferentiableOn.fun_mul (hchi T) fun τ hτ => ?_, hinv, ?_⟩
  · exact (DifferentiableAt.comp (f := fun τ : Fin g → Fin g → ℂ => upperTriangleCoords (of τ)) τ
      (hF.1 _ (hcrd _ hτ)).differentiableAt (differentiableAt_pi.2 fun p => by
        show DifferentiableAt ℂ (fun τ : Fin g → Fin g → ℂ => τ p.1.1 p.1.2) τ
        fun_prop)).differentiableWithinAt
  choose C hC0 hC using exists_norm_chi_mul_le_on_reduced j2 j2g m0f hM hc' hB hT k hF
  have : Fintype (Sp g ⧸ stab g M) := Fintype.ofFinite _
  refine ⟨∑ q : Sp g ⧸ stab g M, C q.out, fun τ hτ => ?_⟩
  obtain ⟨γ, hγ⟩ := hred τ hτ
  obtain ⟨h, hh⟩ := QuotientGroup.mk_out_eq_mul (stab g M) γ
  have hv := hcrd τ hτ
  obtain ⟨hd, hv', -, hact⟩ := (j2 g).2.2.2 h.1⁻¹ _ hv
  have h1 := hC (γ * h.1) _ hv' (by
    rw [← hact, mul_inv_cancel_right, ((j2g g _).2 γ ((j2 g).2.2.2 γ _ hv).1).2.1, (j2 g).1 τ hτ]
    exact reduced_mono hc' hcc hγ)
  obtain ⟨s, hs0, hs⟩ := (hstab _).1 ((stab g M).inv_mem h.2) τ hτ
  have h2 : sym (actV h.1⁻¹ (upperTriangleCoords τ)) = act (h.1⁻¹).1 τ := by rw [((j2g g _).2 _ hd).2.1, (j2 g).1 τ hτ]
  have h3 := hinv τ hτ _ hv' s (h2 ▸ hs)
  rw [crd_sym] at h3
  rw [h3, h2, hs, norm_mul, norm_pow, norm_smul, mul_pow, mul_left_comm,
    mul_le_mul_iff_right₀ (pow_pos (norm_pos_iff.2 hs0) _), ← hh] at h1
  exact h1.trans (mul_le_mul_of_nonneg_right
    (Finset.single_le_sum (f := fun q : Sp g ⧸ stab g M => C q.out) (fun q _ => hC0 _) (Finset.mem_univ _))
    (by positivity))

end SiegelZilberPink.AxSchanuelOnArc
