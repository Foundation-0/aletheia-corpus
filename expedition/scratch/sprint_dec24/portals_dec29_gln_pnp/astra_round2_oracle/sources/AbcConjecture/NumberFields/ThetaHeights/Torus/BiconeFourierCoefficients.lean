module
public import AbcConjecture.NumberFields.ThetaHeights.Torus.BiconeFourierExpansion
import AbcConjecture.NumberFields.ThetaHeights.SmoothThetaFamily.ThetaQuasiPeriodic
import AbcConjecture.NumberFields.ThetaHeights.ThetaBicone.ThetaFunctions.FourierSeriesUnique
import AbcConjecture.NumberFields.ThetaHeights.ThetaBicone.Bicone.FourierExpansion
import AbcConjecture.NumberFields.ThetaHeights.ThetaBicone.Fourier.MonomialThetaExpansion
import AbcConjecture.NumberFields.ThetaHeights.ThetaBicone.Fourier.MonomialFrequencyFinite

noncomputable section

namespace AbcNumberFields.ThetaHeights

open MvPolynomial MeasureTheory Complex Matrix

variable {g : ℕ}

private def modeExp (M : ℕ) (k : Fin g → ℤ) (z : Fin g → ℂ) : ℂ :=
  exp (2 * Real.pi * I * ∑ j, (k j : ℂ) / M * z j)

private def latticeFactor (M : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ) (p : Fin g → ℤ)
    (z : Fin g → ℂ) : ℂ :=
  exp (-(Real.pi * I * ((fun j => (((M : ℤ) * p j : ℤ) : ℂ)) ⬝ᵥ
      τ *ᵥ fun j => (((M : ℤ) * p j : ℤ) : ℂ))) -
    2 * Real.pi * I * ((fun j => (((M : ℤ) * p j : ℤ) : ℂ)) ⬝ᵥ z))

private theorem modeExp_add (M : ℕ) (k : Fin g → ℤ) (z w : Fin g → ℂ) :
    modeExp M k (z + w) = modeExp M k z * modeExp M k w := by
  unfold modeExp
  rw [← Complex.exp_add]
  congr 1
  simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]

private theorem modeExp_zero (M : ℕ) (k : Fin g → ℤ) : modeExp M k 0 = 1 := by
  simp [modeExp]

private theorem modeExp_real {M : ℕ} (hM : 0 < M) (k : Fin g → ℤ) (t : Fin g → ℝ) :
    modeExp M k (fun j => ((M * t j : ℝ) : ℂ)) =
      exp (2 * Real.pi * I * ((∑ j, (k j : ℝ) * t j : ℝ) : ℂ)) := by
  have hM' : (M : ℂ) ≠ 0 := by exact_mod_cast hM.ne'
  unfold modeExp
  congr 1
  push_cast
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  field_simp

private theorem latticeFactor_pow_mul_modeExp {M : ℕ} (hM : 0 < M) (l : ℕ)
    (τ : Matrix (Fin g) (Fin g) ℂ) (p k : Fin g → ℤ) (z : Fin g → ℂ) :
    latticeFactor M τ p z ^ l * modeExp M k z =
      exp (-(l : ℂ) * (Real.pi * I * ((fun j => (((M : ℤ) * p j : ℤ) : ℂ)) ⬝ᵥ
        τ *ᵥ fun j => (((M : ℤ) * p j : ℤ) : ℂ)))) *
        modeExp M (k - ((l * M ^ 2 : ℕ) : ℤ) • p) z := by
  have hM' : (M : ℂ) ≠ 0 := by exact_mod_cast hM.ne'
  unfold latticeFactor modeExp
  rw [← Complex.exp_nat_mul, ← Complex.exp_add, ← Complex.exp_add]
  congr 1
  simp only [dotProduct, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  push_cast
  have h : ∀ j, ((k j : ℂ) - (l * M ^ 2) * p j) / M * z j =
      (k j : ℂ) / M * z j - l * (M * p j * z j) := by
    intro j
    field_simp
  simp only [h, Finset.sum_sub_distrib, ← Finset.mul_sum]
  ring

private theorem eval_scale_second {M j l : ℕ}
    {G : MvPolynomial (Characteristic g M ⊕ Characteristic g M) ℂ}
    (hG : G.IsWeightedHomogeneous (biconeBidegree g M) (j, l))
    (x : Characteristic g M ⊕ Characteristic g M → ℂ) (μ : ℂ) :
    eval (fun i => μ ^ (biconeBidegree g M i).2 * x i) G = μ ^ l * eval x G := by
  classical
  rw [MvPolynomial.eval_eq, MvPolynomial.eval_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have hw := hG (mem_support_iff.mp hd)
  have hl : ∑ i ∈ d.support, (biconeBidegree g M i).2 * d i = l := by
    have h2 := congrArg Prod.snd hw
    rw [Finsupp.weight_apply, Finsupp.sum, Prod.snd_sum] at h2
    simpa [smul_eq_mul, mul_comm] using h2
  rw [mul_left_comm]
  congr 1
  simp_rw [mul_pow, Finset.prod_mul_distrib, ← pow_mul, Finset.prod_pow_eq_pow_sum, hl]

private theorem biconeSlice_add_lattice {M j l : ℕ}
    {G : MvPolynomial (Characteristic g M ⊕ Characteristic g M) ℂ}
    (hG : G.IsWeightedHomogeneous (biconeBidegree g M) (j, l))
    {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : τ.IsSymm) (p : Fin g → ℤ) (z : Fin g → ℂ) :
    biconeSlice M τ G (z + latticePoint τ (fun j => (M : ℤ) * p j) 0) =
      latticeFactor M τ p z ^ l * biconeSlice M τ G z := by
  unfold biconeSlice
  change eval (biconePoint M τ _) G = latticeFactor M τ p z ^ l * eval (biconePoint M τ z) G
  rw [← eval_scale_second hG]
  congr 2
  funext i
  rcases i with c | c
  · simp [biconePoint, biconeBidegree]
  · simp only [biconePoint, biconeBidegree, Sum.elim_inr, pow_one]
    rw [thetaQuasiPeriodic_holds g M τ z _ 0 c hτ]
    congr 1
    unfold latticeFactor
    set n : ℤ := ∑ j, p j * ((c.2 j : ℕ) : ℤ) with hn
    have key : -(Real.pi * I * ((fun j => (((fun j => (M : ℤ) * p j) j : ℤ) : ℂ)) ⬝ᵥ
          τ *ᵥ fun j => (((fun j => (M : ℤ) * p j) j : ℤ) : ℂ))) -
        2 * Real.pi * I * ((fun j => (((fun j => (M : ℤ) * p j) j : ℤ) : ℂ)) ⬝ᵥ
          fun j => z j + ((c.2 j : ℕ) : ℂ) / M) +
        2 * Real.pi * I * ((fun j => ((c.1 j : ℕ) : ℂ) / M) ⬝ᵥ
          fun j => (((0 : Fin g → ℤ) j : ℤ) : ℂ)) =
        (-(Real.pi * I * ((fun j => (((M : ℤ) * p j : ℤ) : ℂ)) ⬝ᵥ
          τ *ᵥ fun j => (((M : ℤ) * p j : ℤ) : ℂ))) -
        2 * Real.pi * I * ((fun j => (((M : ℤ) * p j : ℤ) : ℂ)) ⬝ᵥ z)) +
          ((-n : ℤ) : ℂ) * (2 * Real.pi * I) := by
      rcases Nat.eq_zero_or_pos M with hM | hM
      · subst hM
        have : IsEmpty (Fin g) := ⟨fun j => (c.2 j).elim0⟩
        simp [dotProduct, hn]
      · have hM' : (M : ℂ) ≠ 0 := by exact_mod_cast hM.ne'
        simp only [dotProduct, hn]
        push_cast
        simp only [Pi.zero_apply, Int.cast_zero, mul_zero, Finset.sum_const_zero, add_zero,
          mul_add, Finset.sum_add_distrib]
        field_simp
        ring
    rw [key, exp_add, exp_int_mul_two_pi_mul_I, mul_one]

private theorem biconeSlice_eq_eval (M : ℕ)
    (G : MvPolynomial (Characteristic g M ⊕ Characteristic g M) ℂ)
    (τ : Matrix (Fin g) (Fin g) ℂ) (z : Fin g → ℂ) :
    biconeSlice M τ G z = eval (biconeThetaPoint M τ z) G := by
  simp only [biconeSlice]
  rfl

private theorem slotZFrequency_eq {M : ℕ} (hM : 0 < M)
    {m : (Characteristic g M ⊕ Characteristic g M) →₀ ℕ} (n : MonomialSlot m → Fin g → ℤ) :
    slotZFrequency n = fun j => ((∑ s : MonomialSlot m, if s.1.isRight then
      (M : ℤ) * n s j + ((slotCharacteristic s).1 j : ℕ) else 0 : ℤ) : ℚ) / M := by
  funext j
  have hM' : (M : ℚ) ≠ 0 := by exact_mod_cast hM.ne'
  simp only [slotZFrequency, Finset.sum_apply]
  push_cast
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun s _ => ?_
  split_ifs with h
  · simp only [slotShift]
    field_simp
  · simp

private theorem biconeFourierCoeff_eq_zero {M : ℕ} (hM : 0 < M)
    (G : MvPolynomial (Characteristic g M ⊕ Characteristic g M) ℂ)
    (A : Matrix (Fin g) (Fin g) ℚ) {v : Fin g → ℚ}
    (hv : v ∉ Set.range fun k : Fin g → ℤ => fun j => (k j : ℚ) / M) :
    biconeFourierCoeff G A v = 0 := by
  unfold biconeFourierCoeff
  refine Finset.sum_eq_zero fun m _ => ?_
  have : IsEmpty {n : MonomialSlot m → Fin g → ℤ //
      slotTauFrequency n = A ∧ slotZFrequency n = v} := by
    refine ⟨fun n => hv ⟨fun j => ∑ s : MonomialSlot m, if s.1.isRight then
      (M : ℤ) * n.1 s j + ((slotCharacteristic s).1 j : ℕ) else 0, ?_⟩⟩
    exact (slotZFrequency_eq hM n.1).symm.trans n.2.2
  rw [monomialFourierCoeff, tsum_empty, mul_zero]

private theorem biconeSlice_expansion {M : ℕ} (hM : 0 < M)
    (G : MvPolynomial (Characteristic g M ⊕ Characteristic g M) ℂ)
    {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : Siegel τ) :
    ∃ D : (Fin g → ℤ) → ℂ, ∀ z, Summable (fun k => ‖D k * modeExp M k z‖) ∧
      HasSum (fun k => D k * modeExp M k z) (biconeSlice M τ G z) := by
  classical
  have hE := fun z => biconeFourierExpansionOf_holds g M monomialFourierFinite_holds
    (monomialThetaExpansion_holds g M) hM G τ z hτ
  let T : Matrix (Fin g) (Fin g) ℚ → ℂ := fun A =>
    exp (Real.pi * I * ∑ j, ∑ k, (A j k : ℂ) * τ j k)
  let d : (Fin g → ℚ) → ℂ := fun v => ∑' A, biconeFourierCoeff G A v * T A
  let φ : (Fin g → ℤ) → (Fin g → ℚ) := fun k j => (k j : ℚ) / M
  have hsplit : ∀ A v (w : Fin g → ℂ), biconeExponential A v τ w =
      T A * exp (2 * Real.pi * I * ∑ j, (v j : ℂ) * w j) := by
    intro A v w
    simp only [biconeExponential, T, ← Complex.exp_add]
  have hfib0 : ∀ v, Summable fun A => biconeFourierCoeff G A v * T A := by
    intro v
    have h0 := ((Equiv.prodComm (Fin g → ℚ) (Matrix (Fin g) (Fin g) ℚ)).summable_iff.mpr
      (hE 0).1).prod_factor v
    refine Summable.of_norm (h0.congr fun A => ?_)
    simp [hsplit]
  have hinj : Function.Injective φ := by
    intro k k' h
    have hM' : (M : ℚ) ≠ 0 := by exact_mod_cast hM.ne'
    funext j
    have := congrFun h j
    simp only [φ, div_left_inj' hM', Int.cast_inj] at this
    exact this
  have hzero : ∀ v ∉ Set.range φ, d v = 0 := by
    intro v hv
    simp [d, biconeFourierCoeff_eq_zero hM G _ hv]
  refine ⟨fun k => d (φ k), fun z => ?_⟩
  let F : Matrix (Fin g) (Fin g) ℚ × (Fin g → ℚ) → ℂ := fun Av =>
    biconeFourierCoeff G Av.1 Av.2 * biconeExponential Av.1 Av.2 τ z
  let ev : (Fin g → ℚ) → ℂ := fun v => exp (2 * Real.pi * I * ∑ j, (v j : ℂ) * z j)
  have hHas : HasSum (F ∘ Equiv.prodComm (Fin g → ℚ) (Matrix (Fin g) (Fin g) ℚ))
      (eval (biconeThetaPoint M τ z) G) := (Equiv.prodComm _ _).hasSum_iff.mpr (hE z).2
  have hNorm : Summable ((fun Av => ‖F Av‖) ∘
      Equiv.prodComm (Fin g → ℚ) (Matrix (Fin g) (Fin g) ℚ)) :=
    (Equiv.prodComm _ _).summable_iff.mpr (hE z).1
  have exists_place_above₆ : ∀ v, HasSum (fun A => (F ∘ Equiv.prodComm (Fin g → ℚ)
      (Matrix (Fin g) (Fin g) ℚ)) (v, A)) (d v * ev v) := by
    intro v
    have := (hfib0 v).hasSum.mul_right (ev v)
    convert this using 1
    funext A
    simp only [Function.comp, Equiv.prodComm_apply, Prod.swap, F, hsplit, ev]
    ring
  have hsum : HasSum (fun v => d v * ev v) (eval (biconeThetaPoint M τ z) G) :=
    hHas.prod_fiberwise exists_place_above₆
  have hbound : ∀ v, ‖d v * ev v‖ ≤ ∑' A, ((fun Av => ‖F Av‖) ∘
      Equiv.prodComm (Fin g → ℚ) (Matrix (Fin g) (Fin g) ℚ)) (v, A) := by
    intro v
    rw [← (exists_place_above₆ v).tsum_eq]
    exact norm_tsum_le_tsum_norm (hNorm.prod_factor v)
  have hsumN : Summable fun v => ‖d v * ev v‖ :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hbound hNorm.prod
  have hcomp : ∀ k, d (φ k) * ev (φ k) = d (φ k) * modeExp M k z := by
    intro k
    simp only [ev, φ, modeExp]
    push_cast
    rfl
  constructor
  · have := (hinj.summable_iff (f := fun v => ‖d v * ev v‖)
      (fun v hv => by simp [hzero v hv])).mpr hsumN
    refine this.congr fun k => ?_
    simp only [Function.comp, hcomp]
  · rw [biconeSlice_eq_eval]
    have := (hinj.hasSum_iff (f := fun v => d v * ev v)
      (fun v hv => by simp [hzero v hv])).mpr hsum
    refine this.congr_fun fun k => ?_
    simp only [Function.comp, hcomp]

private theorem integral_Icc_exp (n : ℤ) :
    ∫ x in Set.Icc (0 : ℝ) 1, exp (2 * Real.pi * I * n * x) = if n = 0 then 1 else 0 := by
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one]
  split_ifs with hn
  · subst hn; simp
  · have hc : (2 * Real.pi * I * n : ℂ) ≠ 0 := by
      simp [Real.pi_ne_zero, I_ne_zero, hn]
    rw [integral_exp_mul_complex hc]
    have h1 : exp (2 * Real.pi * I * n) = 1 := by
      convert exp_int_mul_two_pi_mul_I n using 2
      ring
    simp [h1]

private theorem integral_cube_exp (n : Fin g → ℤ) :
    ∫ x in Set.univ.pi (fun _ : Fin g => Set.Icc (0 : ℝ) 1),
      exp (2 * Real.pi * I * ∑ j, (n j : ℂ) * x j) = if n = 0 then 1 else 0 := by
  have hprod : ∀ x : Fin g → ℝ, exp (2 * Real.pi * I * ∑ j, (n j : ℂ) * x j) =
      ∏ j, exp (2 * Real.pi * I * n j * x j) := by
    intro x
    rw [← Complex.exp_sum, Finset.mul_sum]
    exact congrArg exp (Finset.sum_congr rfl fun j _ => by ring)
  simp_rw [hprod]
  rw [volume_pi, Measure.restrict_pi_pi,
    integral_fintype_prod_eq_prod (f := fun j (x : ℝ) => exp (2 * Real.pi * I * n j * x))]
  simp_rw [integral_Icc_exp]
  split_ifs with hn
  · subst hn; simp
  · obtain ⟨j, hj⟩ := Function.ne_iff.mp hn
    exact Finset.prod_eq_zero (Finset.mem_univ j) (by simpa using hj)

private theorem biconeZCoefficient_eq {M : ℕ} (hM : 0 < M) {f : (Fin g → ℂ) → ℂ}
    {D : (Fin g → ℤ) → ℂ}
    (hD : ∀ z, Summable (fun k => ‖D k * modeExp M k z‖) ∧
      HasSum (fun k => D k * modeExp M k z) (f z))
    (m : Fin g → ℤ) : biconeZCoefficient M f m = D m := by
  have hM' : (M : ℂ) ≠ 0 := by exact_mod_cast hM.ne'
  have hDs : Summable fun k => ‖D k‖ := by
    simpa [modeExp_zero] using (hD 0).1
  have key : ∀ x : Fin g → ℝ, f (fun i => (M : ℂ) * x i) *
      exp (-(2 * Real.pi * I) * ∑ i, (m i : ℂ) * x i) =
      ∑' k, D k * exp (2 * Real.pi * I * ∑ j, ((k - m) j : ℂ) * x j) := by
    intro x
    rw [← ((hD fun i => (M : ℂ) * x i).2.mul_right
      (exp (-(2 * Real.pi * I) * ∑ i, (m i : ℂ) * x i))).tsum_eq]
    refine tsum_congr fun k => ?_
    rw [modeExp, mul_assoc, ← exp_add]
    congr 2
    simp only [Pi.sub_apply, Int.cast_sub, sub_mul, Finset.sum_sub_distrib]
    have : ∀ j, (k j : ℂ) / M * (M * x j) = k j * x j := fun j => by field_simp
    simp only [this]
    ring
  unfold biconeZCoefficient
  simp_rw [key]
  have hcube : IsCompact (Set.univ.pi fun _ : Fin g => Set.Icc (0 : ℝ) 1) :=
    isCompact_univ_pi fun _ => isCompact_Icc
  have hnorm : ∀ k (x : Fin g → ℝ),
      ‖D k * exp (2 * Real.pi * I * ∑ j, ((k - m) j : ℂ) * x j)‖ = ‖D k‖ := by
    intro k x
    have : 2 * Real.pi * I * ∑ j, ((k - m) j : ℂ) * x j =
        ((2 * Real.pi * ∑ j, ((k - m) j : ℝ) * x j : ℝ) : ℂ) * I := by
      push_cast; ring
    rw [norm_mul, this, norm_exp_ofReal_mul_I, mul_one]
  rw [← integral_tsum_of_summable_integral_norm]
  · simp_rw [integral_const_mul, integral_cube_exp, sub_eq_zero]
    simp
  · intro k
    exact ContinuousOn.integrableOn_compact hcube (by fun_prop)
  · simp_rw [hnorm, integral_const, smul_eq_mul]
    exact hDs.mul_left _

private theorem coefficient_shift {M l : ℕ} (hM : 0 < M) {τ : Matrix (Fin g) (Fin g) ℂ}
    {f : (Fin g → ℂ) → ℂ} {D : (Fin g → ℤ) → ℂ}
    (hD : ∀ z, Summable (fun k => ‖D k * modeExp M k z‖) ∧
      HasSum (fun k => D k * modeExp M k z) (f z))
    (p : Fin g → ℤ)
    (hf : ∀ z, f (z + latticePoint τ (fun j => (M : ℤ) * p j) 0) =
      latticeFactor M τ p z ^ l * f z)
    (k : Fin g → ℤ) :
    D k * modeExp M k (latticePoint τ (fun j => (M : ℤ) * p j) 0) =
      exp (-(l : ℂ) * (Real.pi * I * ((fun j => (((M : ℤ) * p j : ℤ) : ℂ)) ⬝ᵥ
        τ *ᵥ fun j => (((M : ℤ) * p j : ℤ) : ℂ)))) *
        D (k + ((l * M ^ 2 : ℕ) : ℤ) • p) := by
  classical
  set w := latticePoint τ (fun j => (M : ℤ) * p j) 0 with hw
  set κ := exp (-(l : ℂ) * (Real.pi * I * ((fun j => (((M : ℤ) * p j : ℤ) : ℂ)) ⬝ᵥ
        τ *ᵥ fun j => (((M : ℤ) * p j : ℤ) : ℂ)))) with hκ
  set N : ℤ := ((l * M ^ 2 : ℕ) : ℤ) with hN
  let e : (Fin g → ℤ) ≃ (Fin g → ℤ) := Equiv.addRight (N • p)
  have hsumD : Summable (fun k => ‖D k‖) := by
    simpa [modeExp_zero] using (hD 0).1
  have hsumDe : Summable (fun k => ‖D (k + N • p)‖) :=
    (e.summable_iff.mpr hsumD : _)
  set c : (Fin g → ℤ) → ℂ := fun k => D k * modeExp M k w - κ * D (k + N • p) with hc
  have hcs : Summable (fun k => ‖c k‖) := by
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun k => ?_)
      ((hD w).1.add (hsumDe.mul_left ‖κ‖))
    calc ‖c k‖ ≤ ‖D k * modeExp M k w‖ + ‖κ * D (k + N • p)‖ := norm_sub_le _ _
      _ = _ := by rw [norm_mul κ]
  have hser : ∀ x : Fin g → ℂ, HasSum (fun k => c k * modeExp M k x) 0 := by
    intro x
    have h1 : HasSum (fun k => D k * modeExp M k w * modeExp M k x) (f (x + w)) := by
      convert (hD (x + w)).2 using 1
      funext k
      rw [modeExp_add]
      ring
    have h2 : HasSum (fun k => κ * D (k + N • p) * modeExp M k x) (f (x + w)) := by
      have h := (hD x).2.mul_left (latticeFactor M τ p x ^ l)
      rw [← hf x] at h
      have h' := (e.hasSum_iff).mpr h
      convert h' using 1
      funext k
      simp only [Function.comp_apply, e, Equiv.coe_addRight]
      rw [mul_left_comm, latticeFactor_pow_mul_modeExp hM, add_sub_cancel_right]
      ring
    convert h1.sub h2 using 1
    · funext k
      simp only [hc]
      ring
    · simp
  have hzero := torusSeriesUnique_holds (Fin g) c hcs (fun t => by
    convert hser (fun j => ((M * t j : ℝ) : ℂ)) using 1
    funext n
    rw [modeExp_real hM])
  have hk := congrFun hzero k
  simp only [hc, Pi.zero_apply] at hk
  exact sub_eq_zero.mp hk

public theorem biconeZCoefficients_holds : BiconeZCoefficients := by
  intro g M j l G τ hM hl hG hτ hc
  obtain ⟨D, hD⟩ := biconeSlice_expansion hM G hτ
  have hcoef : ∀ m, biconeZCoefficient M (biconeSlice M τ G) m = D m :=
    biconeZCoefficient_eq hM hD
  have hN : (0 : ℤ) < ((l * M ^ 2 : ℕ) : ℤ) := by
    have : 0 < l * M ^ 2 := Nat.mul_pos (by omega) (pow_pos hM 2)
    exact_mod_cast this
  have hbox : ∀ k : Fin g → ℤ, (∀ i, 0 ≤ k i ∧ k i < ((l * M ^ 2 : ℕ) : ℤ)) → D k = 0 := by
    intro k hk
    have h := congrFun hc (fun i => ⟨(k i).toNat, by have := hk i; omega⟩)
    simp only [biconeCoefficients, Pi.zero_apply] at h
    rw [← hcoef k, ← h]
    congr 1
    funext i
    simp [Int.toNat_of_nonneg (hk i).1]
  have hall : ∀ k, D k = 0 := by
    intro k
    set N : ℤ := ((l * M ^ 2 : ℕ) : ℤ) with hNdef
    have h := coefficient_shift (l := l) hM hD (fun i => -(k i / N))
      (biconeSlice_add_lattice hG hτ.1 _) k
    rw [hbox (k + N • fun i => -(k i / N)) (fun i => by
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      refine ⟨?_, ?_⟩
      · have := Int.emod_nonneg (k i) hN.ne'
        rw [Int.emod_def] at this
        linarith
      · have := Int.emod_lt_of_pos (k i) hN
        rw [Int.emod_def] at this
        linarith)] at h
    rw [mul_zero] at h
    exact (mul_eq_zero.mp h).resolve_right (by unfold modeExp; exact exp_ne_zero _)
  funext z
  have h0 : HasSum (fun k => D k * modeExp M k z) 0 := by
    simp only [hall, zero_mul]
    exact hasSum_zero
  exact (hD z).2.unique h0

end AbcNumberFields.ThetaHeights
