/- Reading edition
Combines chart ring membership, coordinate growth bounds, and Jacobian comparisons to
obtain a normalized configuration and the analytic conditions for an adapted atlas.
-/

import P.GeometricBounds.L.LogFormReductionAssembly

noncomputable section

open Metric Set

namespace ArithmeticCore.MilnorWood2.ArithmeticModel
open Hyperbolic2 (ComplexVec normSq2 Dominates2)

variable {k K : Type} [Field k] [Field K] [Algebra k K] {n d : ℕ}

namespace MonomialChartModel
variable {y : Fin d → K} (A : MonomialChartModel k y n) {R : Subalgebra k K}

private lemma div_sigma_mem_ring (b : Fin A.N) (i : Fin A.M) : A.w i / A.σ b ∈ A.ring b :=
  Algebra.subset_adjoin ⟨i, rfl⟩

private lemma ring_le_of_admissible_scale (hR : A.AdmissibleScale R) (b : Fin A.N) : A.ring b ≤ R := by
  refine Algebra.adjoin_le ?_
  rintro _ ⟨i, rfl⟩
  simpa only [div_eq_mul_inv, SetLike.mem_coe] using R.mul_mem (hR.1 i) (hR.2.2 b).1

private lemma coordinate_mem_ring (b : Fin A.N) (i : Fin n) : A.z b i ∈ A.ring b :=
  ((A.chart2 b).2.mem i).1

private lemma support_prod_mem_chart_ring (b : Fin A.N) : supportProduct (A.a b) (A.z b) ∈ A.ring b := Subalgebra.prod_mem _ fun i _ => A.coordinate_mem_ring b i

private lemma support_prod_ne_zero (b : Fin A.N) : supportProduct (A.a b) (A.z b) ≠ 0 := Finset.prod_ne_zero_iff.2 fun i _ => ((A.chart2 b).2.mem i).2

private lemma monomial_volume_ratio_mem (hR : A.AdmissibleScale R) (b : Fin A.N) : A.monomialVolumeRatio b ∈ R := by
  have : (supportProduct (A.a b) (A.z b))⁻¹ ∈ R := by
    rw [supportProduct, ← Finset.prod_inv_distrib]
    exact R.prod_mem fun i _ => (hR.2.2 b).2.2.2 i
  simpa only [monomialVolumeRatio, div_eq_mul_inv] using R.mul_mem (hR.2.2 b).2.1 this

private lemma inv_monomial_volume_ratio_mem (hR : A.AdmissibleScale R) (b : Fin A.N) : (A.monomialVolumeRatio b)⁻¹ ∈ R := by
  rw [monomialVolumeRatio, inv_div]
  simpa only [div_eq_mul_inv] using R.mul_mem (A.ring_le_of_admissible_scale hR b (A.support_prod_mem_chart_ring b)) (hR.2.2 b).2.2.1

private lemma monomial_volume_ratio_ne_zero {c : ℕ} (hc : A.IsAdmissibleAtlas c) (b : Fin A.N) : A.monomialVolumeRatio b ≠ 0 := div_ne_zero (hc.2 b).1 (A.support_prod_ne_zero b)

private lemma num_charts_pos {c : ℕ} (hc : A.IsAdmissibleAtlas c) : 0 < A.N := by
  obtain ⟨b, -⟩ := hc.1 ⊤ fun _ => trivial
  exact Fin.pos b

end MonomialChartModel

variable [Algebra k ℂ]

section Values
variable {R : Subalgebra k K}

private lemma val_eq_apply_of_mem5 {s : K} (hs : s ∈ R) (φ : ComplexPoint R) :
    φ.val s = (show R →ₐ[k] ℂ from φ) ⟨s, hs⟩ := by
  simp only [ComplexPoint.val, hs, dite_true]

private lemma val_one2 (φ : ComplexPoint R) : φ.val (1 : K) = 1 := by
  rw [val_eq_apply_of_mem5 R.one_mem]; exact map_one (show R →ₐ[k] ℂ from φ)

private lemma val_zero2 (φ : ComplexPoint R) : φ.val (0 : K) = 0 := by
  rw [val_eq_apply_of_mem5 R.zero_mem]; exact map_zero (show R →ₐ[k] ℂ from φ)

private lemma val_mul44 {s t : K} (hs : s ∈ R) (ht : t ∈ R) (φ : ComplexPoint R) : φ.val (s * t) = φ.val s * φ.val t := by
  rw [val_eq_apply_of_mem5 (R.mul_mem hs ht), val_eq_apply_of_mem5 hs, val_eq_apply_of_mem5 ht]
  exact map_mul (show R →ₐ[k] ℂ from φ) ⟨s, hs⟩ ⟨t, ht⟩

private lemma val_sub16 {s t : K} (hs : s ∈ R) (ht : t ∈ R) (φ : ComplexPoint R) : φ.val (s - t) = φ.val s - φ.val t := by
  rw [val_eq_apply_of_mem5 (R.sub_mem hs ht), val_eq_apply_of_mem5 hs, val_eq_apply_of_mem5 ht]
  exact map_sub (show R →ₐ[k] ℂ from φ) ⟨s, hs⟩ ⟨t, ht⟩

private lemma val_pow2 {s : K} (hs : s ∈ R) (m : ℕ) (φ : ComplexPoint R) : φ.val (s ^ m) = φ.val s ^ m := by
  rw [val_eq_apply_of_mem5 (R.pow_mem hs m), val_eq_apply_of_mem5 hs]
  exact map_pow (show R →ₐ[k] ℂ from φ) ⟨s, hs⟩ m

private lemma val_prod {ι : Type} (S : Finset ι) (f : ι → K) (hf : ∀ i ∈ S, f i ∈ R) (φ : ComplexPoint R) :
    φ.val (∏ i ∈ S, f i) = ∏ i ∈ S, φ.val (f i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [val_one2]
  | insert i S hi ih =>
    rw [Finset.prod_insert hi, Finset.prod_insert hi,
      val_mul44 (hf i (Finset.mem_insert_self i S)) (R.prod_mem fun j hj => hf j (Finset.mem_insert_of_mem hj)),
      ih fun j hj => hf j (Finset.mem_insert_of_mem hj)]

private lemma val_ne_zero_of_inv_mem {s : K} (hs : s ∈ R) (hs' : s⁻¹ ∈ R) (h0 : s ≠ 0) (φ : ComplexPoint R) : φ.val s ≠ 0 := by
  intro h
  have := val_mul44 hs hs' φ
  rw [mul_inv_cancel₀ h0, val_one2, h, zero_mul] at this
  exact one_ne_zero this

private lemma continuous_val2 (s : K) : Continuous fun φ : ComplexPoint R => φ.val s := by
  have : Continuous fun φ : ComplexPoint R => fun s : K => φ.val s := continuous_induced_dom
  exact (continuous_apply s).comp this

end Values

namespace MonomialChartModel
variable {y : Fin d → K} (A : MonomialChartModel k y n) {R : Subalgebra k K}

private lemma sum_norm_sq_eq_one_add_affine (φ : ComplexPoint R) : normSq2 (φ.evalFamily (A.w ∘ A.o)) = 1 + normSq2 (φ.evalFamily A.affineCoordinates3) := by
  simp only [normSq2, ComplexPoint.evalFamily, Function.comp_apply, Fin.sum_univ_succ, A.one, val_one2, norm_one, one_pow, MonomialChartModel.affineCoordinates3]

private lemma exists_sigma_norm_sq_bound (hR : A.AdmissibleScale R) (hB : AdmissibleBounds R) (b : Fin A.N) :
    ∃ B : ℝ, ∀ φ : ComplexPoint R, ‖φ.val (A.σ b)‖ ^ 2 ≤ B * (1 + normSq2 (φ.evalFamily A.affineCoordinates3)) := by
  obtain ⟨B, hB⟩ := hB (Fin (n + 1)) (A.w ∘ A.o) (A.σ b) (fun _ => hR.1 _) (hR.1 _) (A.dom (A.s b)).1
  exact ⟨B, fun φ => (hB φ).trans_eq (by rw [A.sum_norm_sq_eq_one_add_affine φ])⟩

omit [Algebra k ℂ] in
private lemma dominates_scaled_chart_element {c : ℕ} (hc : A.IsAdmissibleAtlas c) (b : Fin A.N) (t : K)
    (ht : ∀ b', (A.σ b / A.σ b') ^ c * t ∈ A.ring b') : Dominates2 k (fun j => A.w (A.o j) ^ c) (A.σ b ^ c * t) := by
  intro O hO
  obtain ⟨b', hb'⟩ := hc.1 O hO
  obtain ⟨j, hj⟩ := (A.dom (A.s b')).1 O hO
  refine ⟨j, ?_⟩
  have hNonzero : A.σ b' ≠ 0 := A.ne b'
  have e : A.σ b ^ c * t = (A.σ b / A.σ b') ^ c * t * A.σ b' ^ c := by
    rw [div_pow, mul_right_comm, div_mul_cancel₀ _ (pow_ne_zero c hNonzero)]
  rw [e, map_mul, map_pow, map_pow]
  exact mul_le_of_le_one_of_le ((O.valuation_le_one_iff _).mpr (hb' _ (ht b')))
    (pow_le_pow_left₀ zero_le hj c)

private lemma exists_scaled_coordinate_bound {c : ℕ} (hc : A.IsAdmissibleAtlas c) (hR : A.AdmissibleScale R) (hB : AdmissibleBounds R) (b : Fin A.N) :
    ∃ C : ℝ, ∀ φ : ComplexPoint R, ‖φ.val (A.σ b)‖ ^ (2 * c) * (1 + normSq2 (φ.evalFamily (A.z b))) ≤ C * (1 + normSq2 (φ.evalFamily A.affineCoordinates3)) ^ c := by
  have hσ : A.σ b ∈ R := hR.1 _
  have hg : ∀ j, A.w (A.o j) ^ c ∈ R := fun j => pow_mem (hR.1 _) c
  have hz : ∀ i, A.z b i ∈ R := fun i => A.ring_le_of_admissible_scale hR b (A.coordinate_mem_ring b i)
  obtain ⟨B₀, hB₀⟩ := hB (Fin (n + 1)) (fun j => A.w (A.o j) ^ c) (A.σ b ^ c) hg (pow_mem hσ c) (by
    simpa using A.dominates_scaled_chart_element hc b 1 fun b' => by
      rw [mul_one]; exact pow_mem (A.div_sigma_mem_ring b' (A.s b)) c)
  choose B hB' using fun i => hB (Fin (n + 1)) (fun j => A.w (A.o j) ^ c) (A.σ b ^ c * A.z b i) hg
    (mul_mem (pow_mem hσ c) (hz i)) (A.dominates_scaled_chart_element hc b _ fun b' => ((hc.2 b).2.2.2 b').1 i)
  have hG : ∀ φ : ComplexPoint R, normSq2 (φ.evalFamily fun j => A.w (A.o j) ^ c) ≤ (n + 1) * (1 + normSq2 (φ.evalFamily A.affineCoordinates3)) ^ c := by
    intro φ
    rw [← A.sum_norm_sq_eq_one_add_affine φ]
    have h1 : ∀ j, ‖φ.evalFamily (fun j => A.w (A.o j) ^ c) j‖ ^ 2 ≤ normSq2 (φ.evalFamily (A.w ∘ A.o)) ^ c := fun j => by
      have := Finset.single_le_sum (f := fun i => ‖φ.evalFamily (A.w ∘ A.o) i‖ ^ 2) (fun i _ => by positivity)
        (Finset.mem_univ j)
      simp only [ComplexPoint.evalFamily, Function.comp_apply] at this ⊢
      rw [val_pow2 (hR.1 _), norm_pow, ← pow_mul, mul_comm c 2, pow_mul]
      exact pow_le_pow_left₀ (by positivity) this c
    calc normSq2 _ ≤ ∑ _j : Fin (n + 1), normSq2 (φ.evalFamily (A.w ∘ A.o)) ^ c := Finset.sum_le_sum fun j _ => h1 j
      _ = _ := by simp
  refine ⟨(|B₀| + ∑ i, |B i|) * (n + 1), fun φ => ?_⟩
  have hNormSqNonneg : 0 ≤ normSq2 (φ.evalFamily fun j => A.w (A.o j) ^ c) := Finset.sum_nonneg fun _ _ => by positivity
  have e0 : ‖φ.val (A.σ b)‖ ^ (2 * c) = ‖φ.val (A.σ b ^ c)‖ ^ 2 := by
    rw [val_pow2 hσ, norm_pow, ← pow_mul, mul_comm]
  have e1 : ∀ i, ‖φ.val (A.σ b)‖ ^ (2 * c) * ‖φ.evalFamily (A.z b) i‖ ^ 2 = ‖φ.val (A.σ b ^ c * A.z b i)‖ ^ 2 := by
    intro i
    rw [val_mul44 (pow_mem hσ c) (hz i), val_pow2 hσ, norm_mul, norm_pow, mul_pow, ← pow_mul, mul_comm c 2]
    rfl
  calc ‖φ.val (A.σ b)‖ ^ (2 * c) * (1 + normSq2 (φ.evalFamily (A.z b)))
      = ‖φ.val (A.σ b ^ c)‖ ^ 2 + ∑ i, ‖φ.val (A.σ b ^ c * A.z b i)‖ ^ 2 := by
        rw [mul_add, mul_one, normSq2, Finset.mul_sum]; simp only [e1]; rw [e0]
    _ ≤ B₀ * normSq2 (φ.evalFamily fun j => A.w (A.o j) ^ c) + ∑ i, B i * normSq2 (φ.evalFamily fun j => A.w (A.o j) ^ c) :=
        add_le_add (hB₀ φ) (Finset.sum_le_sum fun i _ => hB' i φ)
    _ ≤ (|B₀| + ∑ i, |B i|) * normSq2 (φ.evalFamily fun j => A.w (A.o j) ^ c) := by
        rw [add_mul, Finset.sum_mul]
        exact add_le_add (mul_le_mul_of_nonneg_right (le_abs_self _) hNormSqNonneg)
          (Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (le_abs_self _) hNormSqNonneg)
    _ ≤ (|B₀| + ∑ i, |B i|) * ((n + 1) * (1 + normSq2 (φ.evalFamily A.affineCoordinates3)) ^ c) :=
        mul_le_mul_of_nonneg_left (hG φ) (by positivity)
    _ = _ := by ring

private lemma IsSmoothFormDisk.exists_uniform_bound_of_mem_ring {b : Fin A.N} {T : LocalChart3 (ComplexPoint R) n}
    (hT : A.IsSmoothFormDisk b T) {s : K} (hs : s ∈ A.ring b) :
    ∃ C : ℝ, ∀ ζ ∈ T.regularLocus, ‖(T.ι ζ).val s‖ ≤ C := by
  obtain ⟨Φ, hΦ, -, hPhiSpec15⟩ := hT.2
  obtain ⟨C, hC⟩ := (isCompact_closedBall T.c (2 * T.r)).exists_bound_of_continuousOn
    ((continuous_val2 (R := A.ring b) s).comp_continuousOn hΦ)
  exact ⟨C, fun ζ hζ => (hPhiSpec15 ζ hζ s hs).symm ▸ hC ζ (ball_subset_closedBall hζ.1)⟩

variable {U : BranchedDomain (ComplexPoint R) n}

private lemma bounded_derivations_loss_add_alpha {c : ℕ} (hc : A.IsAdmissibleAtlas c) (hR : A.AdmissibleScale R) (hU : IsGoodAnalyticModel U A.affineCoordinates3 A.D) :
    U.IsLogSumOfSquares (A.lossWeight U c + (c : ℝ) • U.α) := by
  have hm : ∀ b, A.σ b ^ c * A.monomialVolumeRatio b ∈ R := fun b => R.mul_mem (R.pow_mem (hR.1 _) c) (A.monomial_volume_ratio_mem hR b)
  refine ⟨A.N, fun b => ComplexPoint.val (A.σ b ^ c * A.monomialVolumeRatio b), fun b => hU.hData27 _ (hm b), fun x _ => ⟨?_, ?_⟩⟩
  · have hNonzero : ∀ b, x.val (A.σ b ^ c * A.monomialVolumeRatio b) ≠ 0 := fun b => by
      refine val_ne_zero_of_inv_mem (hm b) ?_ (mul_ne_zero (pow_ne_zero _ (A.ne _)) (A.monomial_volume_ratio_ne_zero hc b)) x
      rw [mul_inv, ← inv_pow]
      exact R.mul_mem (R.pow_mem (hR.2.2 b).1 c) (A.inv_monomial_volume_ratio_mem hR b)
    show 0 < ∑ b, ‖x.val (A.σ b ^ c * A.monomialVolumeRatio b)‖ ^ 2
    exact Finset.sum_pos' (fun b _ => by positivity)
      ⟨⟨0, A.num_charts_pos hc⟩, Finset.mem_univ _, pow_pos (norm_pos_iff.2 (hNonzero _)) 2⟩
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, MonomialChartModel.lossWeight, sub_add_cancel]
    rfl

private lemma bounded_log_difference_sigma (hR : A.AdmissibleScale R) (hU : IsGoodAnalyticModel U A.affineCoordinates3 A.D) {b : Fin A.N} {T : LocalChart3 (ComplexPoint R) n}
    (hT : A.IsSmoothFormDisk b T) : T.HasBoundedLogDifference U.α (ComplexPoint.val (A.σ b) ∘ T.ι) := by
  have hSigmaMem : A.σ b ∈ R := hR.1 (A.s b)
  have hSigmaNe7 : A.σ b ≠ 0 := A.ne b
  choose C hC using fun i : Fin (n + 1) => IsSmoothFormDisk.exists_uniform_bound_of_mem_ring A hT (A.div_sigma_mem_ring b (A.o i))
  obtain ⟨B, hB⟩ := A.exists_sigma_norm_sq_bound hR hU.bounds2 b
  have hM : 0 < ∑ i, C i ^ 2 + 1 := by positivity
  have hB' : 0 < max B 1 := lt_of_lt_of_le one_pos (le_max_right _ _)
  refine ⟨max (Real.log (∑ i, C i ^ 2 + 1)) (Real.log (max B 1)), fun ζ hζ => ?_⟩
  set x := T.ι ζ
  have hWitness : x.val (A.σ b) ≠ 0 := val_ne_zero_of_inv_mem hSigmaMem (hR.2.2 b).1 hSigmaNe7 x
  have hs : 0 < ‖x.val (A.σ b)‖ ^ 2 := by positivity
  have ht : 0 < 1 + normSq2 (x.evalFamily A.affineCoordinates3) := by unfold normSq2; positivity
  have hLowerBound : 1 + normSq2 (x.evalFamily A.affineCoordinates3) ≤ (∑ i, C i ^ 2 + 1) * ‖x.val (A.σ b)‖ ^ 2 := by
    rw [← A.sum_norm_sq_eq_one_add_affine x]
    calc ∑ i, ‖x.evalFamily (A.w ∘ A.o) i‖ ^ 2 ≤ ∑ i, ‖x.val (A.σ b)‖ ^ 2 * C i ^ 2 := by
          refine Finset.sum_le_sum fun i _ => ?_
          have he : x.evalFamily (A.w ∘ A.o) i = x.val (A.σ b) * x.val (A.w (A.o i) / A.σ b) := by
            rw [← val_mul44 hSigmaMem (A.ring_le_of_admissible_scale hR b (A.div_sigma_mem_ring b (A.o i))), mul_div_cancel₀ _ hSigmaNe7]; rfl
          rw [he, norm_mul, mul_pow]
          gcongr
          exact hC i ζ hζ
      _ ≤ (∑ i, C i ^ 2 + 1) * ‖x.val (A.σ b)‖ ^ 2 := by
          rw [← Finset.mul_sum, mul_comm]; gcongr; linarith
  have hNormSqLe : ‖x.val (A.σ b)‖ ^ 2 ≤ max B 1 * (1 + normSq2 (x.evalFamily A.affineCoordinates3)) :=
    (hB x).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) ht.le)
  have hα : U.α x = Real.log (1 + normSq2 (x.evalFamily A.affineCoordinates3)) := by simp only [BranchedDomain.α, hU.proj]
  refine ⟨hWitness, ?_⟩
  rw [Function.comp_apply, hα, abs_sub_le_iff]
  constructor
  · have h := Real.log_le_log ht hLowerBound
    rw [Real.log_mul hM.ne' hs.ne'] at h
    linarith [le_max_left (Real.log (∑ i, C i ^ 2 + 1)) (Real.log (max B 1))]
  · have h := Real.log_le_log hs hNormSqLe
    rw [Real.log_mul hB'.ne' ht.ne'] at h
    linarith [le_max_right (Real.log (∑ i, C i ^ 2 + 1)) (Real.log (max B 1))]

private lemma weighted_monomial_of_chart (hy : Function.Injective y) (hR : A.AdmissibleScale R) {b : Fin A.N} {T : LocalChart3 (ComplexPoint R) n} (hT : A.IsSmoothFormDisk b T) :
    T.HasMonomialComparison (ComplexPoint.evalFamily y) (A.a b) := by
  obtain ⟨Φ, hΦ, hPhiAux, hPhiSpec15⟩ := hT.2
  obtain ⟨l, hl, hq, hg, hg'⟩ := (A.chart2 b).2.monomial
  set q : Fin d → K := fun j => y j / y l
  set m : K := ∏ i, A.z b i ^ A.a b i
  have hqMem : ∀ j, q j ∈ A.ring b := hq
  have hgm : pairwiseDiffProduct q / m ∈ A.ring b := hg
  have hInvMem : m / pairwiseDiffProduct q ∈ A.ring b := hg'
  have hmMem : m ∈ A.ring b := prod_mem fun i _ => pow_mem (A.coordinate_mem_ring b i) _
  have hHeightGapMem : pairwiseDiffProduct q ∈ A.ring b := prod_mem fun i _ => prod_mem fun j _ => sub_mem (hqMem i) (hqMem j)
  have hm0 : m ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ => pow_ne_zero _ ((A.chart2 b).2.mem i).2
  have hg0 : pairwiseDiffProduct q ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ => Finset.prod_ne_zero_iff.mpr fun j hj =>
    sub_ne_zero.mpr fun h => (Finset.ne_of_mem_erase hj) (hy ((div_left_inj' hl).mp h)).symm
  have hK := isCompact_closedBall T.c (2 * T.r)
  have hcont : ∀ s : K, ContinuousOn (fun ζ => (Φ ζ).val s) (closedBall T.c (2 * T.r)) :=
    fun s => (continuous_val2 s).comp_continuousOn hΦ
  have hY : ContinuousOn (fun ζ => (Φ ζ).evalFamily q) (closedBall T.c (2 * T.r)) :=
    continuousOn_pi.mpr fun j => hcont (q j)
  obtain ⟨C₁, hC₁⟩ := hK.exists_bound_of_continuousOn hY
  obtain ⟨C₂, hC₂⟩ := hK.exists_bound_of_continuousOn (hcont (pairwiseDiffProduct q / m))
  obtain ⟨C₃, hC3Bound⟩ := hK.exists_bound_of_continuousOn (hcont (m / pairwiseDiffProduct q))
  refine ⟨l, fun ζ => (Φ ζ).evalFamily q, max C₁ (max C₂ C₃), hY.mono ball_subset_closedBall, fun ζ hζ => ?_,
    fun ζ hζ => ?_⟩
  · funext j
    rw [Pi.smul_apply, smul_eq_mul]
    show (T.ι ζ).val (y j) = (T.ι ζ).val (y l) * (Φ ζ).val (q j)
    rw [← hPhiSpec15 ζ hζ (q j) (hqMem j), ← val_mul44 (hR.2.1 l).1 (A.ring_le_of_admissible_scale hR b (hqMem j)), mul_div_cancel₀ _ hl]
  have hζ' := ball_subset_closedBall hζ
  have hm : ∏ i, ζ i ^ A.a b i = (Φ ζ).val m := by
    rw [val_prod _ _ fun i _ => pow_mem (A.coordinate_mem_ring b i) _]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [val_pow2 (A.coordinate_mem_ring b i), ← congrFun (hPhiAux ζ hζ') i]; rfl
  have hGapMap : pairwiseDiffProduct ((Φ ζ).evalFamily q) = (Φ ζ).val (pairwiseDiffProduct q) := by
    unfold pairwiseDiffProduct
    rw [val_prod _ _ fun i _ => prod_mem fun j _ => sub_mem (hqMem i) (hqMem j)]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [val_prod _ _ fun j _ => sub_mem (hqMem i) (hqMem j)]
    exact Finset.prod_congr rfl fun j _ => (val_sub16 (hqMem i) (hqMem j) _).symm
  have e₁ : (Φ ζ).val (pairwiseDiffProduct q) = (Φ ζ).val (pairwiseDiffProduct q / m) * (Φ ζ).val m := by
    rw [← val_mul44 hgm hmMem, div_mul_cancel₀ _ hm0]
  have e₂ : (Φ ζ).val m = (Φ ζ).val (m / pairwiseDiffProduct q) * (Φ ζ).val (pairwiseDiffProduct q) := by
    rw [← val_mul44 hInvMem hHeightGapMem, div_mul_cancel₀ _ hg0]
  refine ⟨(hC₁ ζ hζ').trans (le_max_left _ _), ?_, ?_⟩
  · rw [hm, hGapMap, e₂, norm_mul]
    exact mul_le_mul_of_nonneg_right ((hC3Bound ζ hζ').trans ((le_max_right _ _).trans (le_max_right _ _)))
      (norm_nonneg _)
  · rw [hm, hGapMap, e₁, norm_mul]
    exact mul_le_mul_of_nonneg_right ((hC₂ ζ hζ').trans ((le_max_left _ _).trans (le_max_right _ _)))
      (norm_nonneg _)

private lemma loss_weight_compared_to_jacobian {c : ℕ} (hc : A.IsAdmissibleAtlas c) (hR : A.AdmissibleScale R) (hU : IsGoodAnalyticModel U A.affineCoordinates3 A.D) {b : Fin A.N}
    {T : LocalChart3 (ComplexPoint R) n} (hT : A.IsSmoothFormDisk b T) (hon : T.Adapted2 U) :
    T.HasBoundedLogDifference (A.lossWeight U c) fun ζ => T.J (T.ι ζ) / supportProduct (A.a b) ζ := by
  have hσ : ∀ b, A.σ b ∈ R := fun b => hR.1 _
  have hF : ∀ b, A.σ b ^ c * A.monomialVolumeRatio b ∈ R := fun b => R.mul_mem (R.pow_mem (hσ b) c) (A.monomial_volume_ratio_mem hR b)
  have hg : ∀ b', (A.σ b' / A.σ b) ^ c * (A.monomialVolumeRatio b' / A.monomialVolumeRatio b) ∈ A.ring b := fun b' => ((hc.2 b').2.2.2 b).2.2
  choose M hM using fun b' => IsSmoothFormDisk.exists_uniform_bound_of_mem_ring A hT (hg b')
  obtain ⟨C₀, hC₀⟩ := A.bounded_log_difference_sigma hR hU hT
  refine ⟨Real.log (∑ b', M b' ^ 2) + c * C₀, fun ζ hζ => ?_⟩
  obtain ⟨hOnAux, hpx⟩ := hon.2.2.2.2 ζ hζ
  obtain ⟨hSigmaNe7, hα⟩ := hC₀ ζ hζ
  simp only [Function.comp_apply] at hSigmaNe7 hα ⊢
  set x := T.ι ζ
  obtain ⟨hp, hxEq⟩ := hT.1 x hOnAux
  have hGridEq : supportProduct (A.a b) ζ = x.val (supportProduct (A.a b) (A.z b)) := by
    rw [← hpx, hp]; unfold supportProduct
    rw [val_prod _ _ fun i _ => A.ring_le_of_admissible_scale hR b (A.coordinate_mem_ring b i)]; rfl
  have hvol : x.val (A.volume3 b) = x.val (A.monomialVolumeRatio b) * x.val (supportProduct (A.a b) (A.z b)) := by
    rw [← val_mul44 (A.monomial_volume_ratio_mem hR b) (A.ring_le_of_admissible_scale hR b (A.support_prod_mem_chart_ring b))]
    congr 1; unfold monomialVolumeRatio; field_simp [A.support_prod_ne_zero b]
  have hVolNe : x.val (A.volume3 b) ≠ 0 := val_ne_zero_of_inv_mem (hR.2.2 b).2.1 (hR.2.2 b).2.2.1 (hc.2 b).1 x
  have hRatioNe : x.val (A.monomialVolumeRatio b) ≠ 0 :=
    val_ne_zero_of_inv_mem (A.monomial_volume_ratio_mem hR b) (A.inv_monomial_volume_ratio_mem hR b) (A.monomial_volume_ratio_ne_zero hc b) x
  have hw0 : x.val (supportProduct (A.a b) (A.z b)) ≠ 0 := right_ne_zero_of_mul (hvol ▸ hVolNe)
  have hq : T.J x / supportProduct (A.a b) ζ = x.val (A.monomialVolumeRatio b) := by
    rw [hxEq, hGridEq, hvol, mul_div_assoc, div_self hw0, mul_one]
  rw [hq]
  refine ⟨hRatioNe, ?_⟩
  set t : Fin A.N → ℝ := fun b' => ‖x.val (A.σ b' ^ c * A.monomialVolumeRatio b')‖ ^ 2 with ht
  have hS : normSq2 (x.evalFamily fun b' => A.σ b' ^ c * A.monomialVolumeRatio b') = ∑ b', t b' := rfl
  have htEq : t b = (‖x.val (A.σ b)‖ ^ 2) ^ c * ‖x.val (A.monomialVolumeRatio b)‖ ^ 2 := by
    simp only [ht, val_mul44 (R.pow_mem (hσ b) c) (A.monomial_volume_ratio_mem hR b), val_pow2 (hσ b), norm_mul, norm_pow, mul_pow]
    rw [← pow_mul]; ring
  have hTPos : 0 < t b := by rw [htEq]; positivity
  have hle : ∀ b', t b' ≤ M b' ^ 2 * t b := by
    intro b'
    have hK : A.σ b' ^ c * A.monomialVolumeRatio b' = ((A.σ b' / A.σ b) ^ c * (A.monomialVolumeRatio b' / A.monomialVolumeRatio b)) * (A.σ b ^ c * A.monomialVolumeRatio b) := by
      have h1 : A.σ b ≠ 0 := A.ne _
      have h2 := A.monomial_volume_ratio_ne_zero hc b
      rw [div_pow]; field_simp
    have hWitness : x.val (A.σ b' ^ c * A.monomialVolumeRatio b') =
        x.val ((A.σ b' / A.σ b) ^ c * (A.monomialVolumeRatio b' / A.monomialVolumeRatio b)) * x.val (A.σ b ^ c * A.monomialVolumeRatio b) := by
      rw [hK, val_mul44 (A.ring_le_of_admissible_scale hR b (hg b')) (hF b)]
    simp only [ht, hWitness, norm_mul, mul_pow]
    gcongr
    exact hM b' ζ hζ
  have hSumLe : ∑ b', t b' ≤ (∑ b', M b' ^ 2) * t b := by
    rw [Finset.sum_mul]; exact Finset.sum_le_sum fun b' _ => hle b'
  have hSingleLe : t b ≤ ∑ b', t b' := Finset.single_le_sum (fun b' _ => by positivity) (Finset.mem_univ b)
  have hSumPos : 0 < ∑ b', M b' ^ 2 := by
    by_contra h
    nlinarith [not_lt.mp h]
  have hLogMono : Real.log (t b) ≤ Real.log (∑ b', t b') := Real.log_le_log hTPos hSingleLe
  have hLogSumLe : Real.log (∑ b', t b') ≤ Real.log (∑ b', M b' ^ 2) + Real.log (t b) := by
    rw [← Real.log_mul hSumPos.ne' hTPos.ne']; exact Real.log_le_log (hTPos.trans_le hSingleLe) hSumLe
  have hLogT : Real.log (t b) = c * Real.log (‖x.val (A.σ b)‖ ^ 2) + Real.log (‖x.val (A.monomialVolumeRatio b)‖ ^ 2) := by
    rw [htEq, Real.log_mul (by positivity) (by positivity), Real.log_pow]
  have hc0 : (0 : ℝ) ≤ c := Nat.cast_nonneg c
  obtain ⟨hα1, hα2⟩ := abs_le.mp hα
  have e1 := mul_le_mul_of_nonneg_left hα1 hc0
  have e2 := mul_le_mul_of_nonneg_left hα2 hc0
  unfold MonomialChartModel.lossWeight
  rw [hS]
  rw [abs_le]; constructor <;> nlinarith

private lemma sum_norm_sq_nonneg18 {ι : Type} [Fintype ι] (v : ι → ℂ) : 0 ≤ normSq2 v :=
  Finset.sum_nonneg fun _ _ => by positivity

private lemma exp_mul_alpha_eq_pow {U : BranchedDomain (ComplexPoint R) n} (hU : IsGoodAnalyticModel U A.affineCoordinates3 A.D) (c : ℕ) (x : ComplexPoint R) :
    Real.exp (c * U.α x) = (1 + normSq2 (x.evalFamily A.affineCoordinates3)) ^ c := by
  rw [Real.exp_nat_mul, BranchedDomain.α, hU.proj, Real.exp_log (by linarith [sum_norm_sq_nonneg18 (x.evalFamily A.affineCoordinates3)])]

private lemma scaled_chart_coordinate_bound {c : ℕ} (hc : A.IsAdmissibleAtlas c) (hR : A.AdmissibleScale R) (hU : IsGoodAnalyticModel U A.affineCoordinates3 A.D) {b : Fin A.N}
    {T : LocalChart3 (ComplexPoint R) n} (hT : A.IsSmoothFormDisk b T) : ∃ C : ℝ, ∀ x ∈ T.V.Ω,
      ‖x.val (A.σ b)‖ ^ (2 * c) * (1 + normSq2 (T.V.p x)) ≤ C * Real.exp (c * U.α x) := by
  obtain ⟨C, hC⟩ := A.exists_scaled_coordinate_bound hc hR hU.bounds2 b
  refine ⟨C, fun x hx => ?_⟩
  rw [(hT.1 x hx).1, A.exp_mul_alpha_eq_pow hU]
  exact hC x

private lemma scaled_jacobian_comparison {c : ℕ} (hc : A.IsAdmissibleAtlas c) (hR : A.AdmissibleScale R) (hU : IsGoodAnalyticModel U A.affineCoordinates3 A.D) {b b' : Fin A.N}
    {T T' : LocalChart3 (ComplexPoint R) n} (hT : A.IsSmoothFormDisk b T) (hT' : A.IsSmoothFormDisk b' T') (hAdaptedT : T'.Adapted2 U) :
    ∃ C : ℝ, ∀ ζ ∈ T'.regularLocus, ∀ x ∈ T.V.Ω, x = T'.ι ζ →
      ‖x.val (A.σ b)‖ ^ (2 * c) * ‖T'.J x‖ ^ 2 ≤ C * Real.exp (c * U.α x) * ‖T.J x‖ ^ 2 := by
  have hmem := ((hc.2 b).2.2.2 b').2.1
  obtain ⟨C, hC⟩ := IsSmoothFormDisk.exists_uniform_bound_of_mem_ring A hT' hmem
  obtain ⟨B, hB⟩ := A.exists_sigma_norm_sq_bound hR hU.bounds2 b'
  refine ⟨C ^ 2 * B ^ c, fun ζ hζ x hx hVEq => ?_⟩
  have hx' : x ∈ T'.V.Ω := by rw [hVEq]; exact (hAdaptedT.2.2.2.2 ζ hζ).1
  rw [(hT.1 x hx).2, (hT'.1 x hx').2, A.exp_mul_alpha_eq_pow hU]
  set g := (A.σ b / A.σ b') ^ c * (A.volume3 b' / A.volume3 b)
  have hg : g ∈ R := A.ring_le_of_admissible_scale hR b' hmem
  have hσ : ∀ b, A.σ b ∈ R := fun b => hR.1 _
  have hWitness : ∀ b, A.volume3 b ∈ R := fun b => (hR.2.2 b).2.1
  have hK : A.σ b ^ c * A.volume3 b' = g * A.σ b' ^ c * A.volume3 b := by
    have h1 : A.σ b' ≠ 0 := A.ne _
    have h2 : A.volume3 b ≠ 0 := (hc.2 b).1
    simp only [g, div_pow]; field_simp
  have hCrossEq : x.val (A.σ b) ^ c * x.val (A.volume3 b') = x.val g * x.val (A.σ b') ^ c * x.val (A.volume3 b) := by
    rw [← val_pow2 (hσ b), ← val_mul44 (R.pow_mem (hσ b) c) (hWitness b'), hK,
      val_mul44 (R.mul_mem hg (R.pow_mem (hσ b') c)) (hWitness b), val_mul44 hg (R.pow_mem (hσ b') c), val_pow2 (hσ b')]
  have hGNormLe : ‖x.val g‖ ≤ C := by rw [hVEq]; exact hC ζ hζ
  have hn := congrArg (fun z => ‖z‖ ^ 2) hCrossEq
  simp only [norm_mul, norm_pow, mul_pow] at hn
  have hB' := hB x
  have hB0 : 0 ≤ B := by
    by_contra h
    have : B * (1 + normSq2 (x.evalFamily A.affineCoordinates3)) < 0 := mul_neg_of_neg_of_pos (not_le.mp h) (by linarith [sum_norm_sq_nonneg18 (x.evalFamily A.affineCoordinates3)])
    linarith [sq_nonneg ‖x.val (A.σ b')‖]
  calc ‖x.val (A.σ b)‖ ^ (2 * c) * ‖x.val (A.volume3 b')‖ ^ 2
      = ‖x.val g‖ ^ 2 * (‖x.val (A.σ b')‖ ^ 2) ^ c * ‖x.val (A.volume3 b)‖ ^ 2 := by
        have e1 : ‖x.val (A.σ b)‖ ^ (2 * c) = (‖x.val (A.σ b)‖ ^ c) ^ 2 := by rw [← pow_mul, mul_comm]
        have e2 : (‖x.val (A.σ b')‖ ^ 2) ^ c = (‖x.val (A.σ b')‖ ^ c) ^ 2 := by rw [← pow_mul, ← pow_mul, mul_comm]
        rw [e1, e2]; exact hn
    _ ≤ C ^ 2 * (B * (1 + normSq2 (x.evalFamily A.affineCoordinates3))) ^ c * ‖x.val (A.volume3 b)‖ ^ 2 := by
        gcongr
    _ = C ^ 2 * B ^ c * (1 + normSq2 (x.evalFamily A.affineCoordinates3)) ^ c * ‖x.val (A.volume3 b)‖ ^ 2 := by rw [mul_pow]; ring

end MonomialChartModel

private lemma normalized_configuration_of_atlas {y : Fin (d + 2) → K} (A : MonomialChartModel k y n) {R : Subalgebra k K} {U : BranchedDomain (ComplexPoint R) n}
    (hy : Function.Injective y) (h0 : y 0 = 0) (h1 : y 1 = 1) (hR : A.AdmissibleScale R) (hU : IsGoodAnalyticModel U A.affineCoordinates3 A.D) :
    U.IsNormalizedConfiguration (ComplexPoint.evalFamily y) := by
  refine ⟨continuous_pi fun i => continuous_val2 (y i), fun φ => ⟨fun i j hij => ?_, ?_, ?_⟩,
    fun i => hU.hData27 _ (hR.2.1 i).1⟩
  · by_contra h
    refine val_ne_zero_of_inv_mem (R.sub_mem (hR.2.1 i).1 (hR.2.1 j).1) ((hR.2.1 i).2 j) (sub_ne_zero.2 (hy.ne h)) φ ?_
    rw [val_sub16 (hR.2.1 i).1 (hR.2.1 j).1]
    exact sub_eq_zero.2 hij
  · show φ.val (y 0) = 0
    rw [h0, val_zero2]
  · show φ.val (y 1) = 1
    rw [h1, val_one2]

theorem analytic_conditions_of_atlas : AtlasEtaleNormalized := by
  intro k K _ _ _ _ n d c y A R U hy h0 h1 hc hR hU
  refine ⟨normalized_configuration_of_atlas A hy h0 h1 hR hU, fun N b T hcov hT => ⟨hcov, A.bounded_derivations_loss_add_alpha hc hR hU,
    fun γ => (hU.hData27 _ (hR.1 (A.s (b γ)))).1, fun γ => A.bounded_log_difference_sigma hR hU (hT γ),
    fun γ => A.weighted_monomial_of_chart hy hR (hT γ), fun γ => A.loss_weight_compared_to_jacobian hc hR hU (hT γ) (hcov.1 γ),
    fun γ => A.scaled_chart_coordinate_bound hc hR hU (hT γ), fun γ γ' => A.scaled_jacobian_comparison hc hR hU (hT γ) (hT γ') (hcov.1 γ')⟩⟩

end ArithmeticCore.MilnorWood2.ArithmeticModel
