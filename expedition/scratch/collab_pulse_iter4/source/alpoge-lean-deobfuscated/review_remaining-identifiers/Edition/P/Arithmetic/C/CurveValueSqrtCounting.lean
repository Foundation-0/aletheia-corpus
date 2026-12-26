/- Reading edition
Count values of f of absolute value at most N on integer zeros of a nonzero H,
outside finitely many polynomial sections. Combine height and integral point bounds
with polynomial parametrizations over ℚ and a derivative estimate to obtain O(√N).
-/

module
public import P.Arithmetic.P.PolynomialValueSetsOnIntegerLattice

@[expose] public section

noncomputable section

namespace ArithmeticCore.Deduction2.BinaryValues2

open scoped Polynomial

namespace CurveValueCount

theorem eval_aeval_param (f : BinaryPolynomial2) (p q : ℚ[X]) (t : ℚ) :
    (MvPolynomial.aeval ![p, q] f).eval t = ev f (p.eval t, q.eval t) := by
  change _ = MvPolynomial.eval ![p.eval t, q.eval t] f
  induction f using MvPolynomial.induction_on with
  | C a => simp
  | add f g hf hg => simp [hf, hg]
  | mul_X f i hf => fin_cases i <;> simp [hf]

theorem aeval_comp_param (f : BinaryPolynomial2) (p q s : ℚ[X]) :
    MvPolynomial.aeval ![p.comp s, q.comp s] f = (MvPolynomial.aeval ![p, q] f).comp s := by
  induction f using MvPolynomial.induction_on with
  | C a => simp
  | add f g hf hg => simp [hf, hg, Polynomial.add_comp]
  | mul_X f i hf => fin_cases i <;> simp [hf, Polynomial.mul_comp]

theorem exists_factor_vanishing {H : BinaryPolynomial2} (hH : H ≠ 0) {z : ℤ × ℤ} (h : val H z = 0) :
    ∃ G ∈ UniqueFactorizationMonoid.factors H, val G z = 0 := by
  simp only [val, ev] at h ⊢
  obtain ⟨u, hu⟩ := UniqueFactorizationMonoid.factors_prod hH
  set φ := MvPolynomial.eval ![((z.1 : ℤ) : ℚ), ((z.2 : ℤ) : ℚ)]
  have hu' : φ (UniqueFactorizationMonoid.factors H).prod * φ (u : BinaryPolynomial2) = 0 := by
    rw [← map_mul, hu, h]
  have hPhiUnitNeZero : φ (u : BinaryPolynomial2) ≠ 0 := (u.isUnit.map φ).ne_zero
  have h0 := (mul_eq_zero.mp hu').resolve_right hPhiUnitNeZero
  rw [map_multiset_prod, Multiset.prod_eq_zero_iff, Multiset.mem_map] at h0
  exact h0

theorem card_le_with_exceptions (V : Finset ℚ) (P : ℚ → Prop) (C : ℝ)
    (hC : ∀ N : ℝ, 1 ≤ N → ∀ T : Finset ℚ, (∀ r ∈ T, |(r : ℝ)| ≤ N ∧ P r) →
      (T.card : ℝ) ≤ C * N ^ (1 / 2 : ℝ))
    (N : ℝ) (hN : 1 ≤ N) (T : Finset ℚ) (hT : ∀ r ∈ T, |(r : ℝ)| ≤ N ∧ (r ∉ V → P r)) :
    (T.card : ℝ) ≤ (V.card + C) * N ^ (1 / 2 : ℝ) := by
  classical
  have h1 : T ⊆ V ∪ T.filter (fun r => r ∉ V) := by
    intro r hr
    by_cases h : r ∈ V
    · exact Finset.mem_union_left _ h
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hr, h⟩)
  have h2 : (T.card : ℝ) ≤ V.card + (T.filter (fun r => r ∉ V)).card := by
    exact_mod_cast (Finset.card_le_card h1).trans (Finset.card_union_le _ _)
  have h3 := hC N hN (T.filter (fun r => r ∉ V)) fun r hr => by
    obtain ⟨hrMem7, hrProp3⟩ := Finset.mem_filter.mp hr
    exact ⟨(hT r hrMem7).1, (hT r hrMem7).2 hrProp3⟩
  have h4 : (1 : ℝ) ≤ N ^ (1 / 2 : ℝ) := Real.one_le_rpow hN (by norm_num)
  have h5 : (V.card : ℝ) ≤ V.card * N ^ (1 / 2 : ℝ) := le_mul_of_one_le_right (Nat.cast_nonneg _) h4
  rw [add_mul]
  linarith

theorem poly_values_sqrt_count (SL : PolyDerivLowerCount) (g : ℚ[X]) (hg : 2 ≤ g.natDegree) :
    ∃ C : ℝ, ∀ N : ℝ, 1 ≤ N → ∀ T : Finset ℚ,
      (∀ r ∈ T, |(r : ℝ)| ≤ N ∧ ∃ t : ℤ, g.eval (t : ℚ) = r) →
        (T.card : ℝ) ≤ C * N ^ (1 / 2 : ℝ) := by
  classical
  set d := g.natDegree with hd
  set gReal : ℝ[X] := g.map (algebraMap ℚ ℝ) with hgAux
  have hg0 : g ≠ 0 := by
    rintro rfl
    simp at hd
    omega
  have hlc : (g.leadingCoeff : ℝ) ≠ 0 := by exact_mod_cast Polynomial.leadingCoeff_ne_zero.mpr hg0
  set leadConst : ℝ := |(d.factorial : ℝ) * (g.leadingCoeff : ℝ)| with hLc
  have hLeadConstPos : 0 < leadConst := abs_pos.mpr (mul_ne_zero (by exact_mod_cast d.factorial_ne_zero) hlc)
  have hIterDerivEval : ∀ x : ℝ,
      (Polynomial.derivative^[d] gReal).eval x = (d.factorial : ℝ) * (g.leadingCoeff : ℝ) := by
    intro x
    have hIterDerivDegZero : (Polynomial.derivative^[d] gReal).natDegree = 0 := by
      have h1 := Polynomial.natDegree_iterate_derivative gReal d
      have h2 : gReal.natDegree = d := Polynomial.natDegree_map _
      omega
    rw [Polynomial.eq_C_of_natDegree_eq_zero hIterDerivDegZero, Polynomial.eval_C,
      Polynomial.coeff_iterate_derivative, zero_add, Nat.descFactorial_self, nsmul_eq_mul, hgAux,
      Polynomial.coeff_map]
    rw [hd, Polynomial.coeff_natDegree]
    simp
  obtain ⟨C, hC⟩ := SL d (by omega)
  set K : ℝ := 1 + 1 / leadConst ^ (1 / (d : ℝ)) with hK
  refine ⟨max C 0 * K, fun N hN T hT => ?_⟩
  have hNNonneg14 : (0 : ℝ) ≤ N := by linarith
  choose! preimageOf htf using fun r hr => (hT r hr).2
  have hinj : Set.InjOn preimageOf T := by
    intro r₁ h₁ r₂ h₂ he
    rw [← htf r₁ h₁, ← htf r₂ h₂, he]
  have hcard : (T.image preimageOf).card = T.card := Finset.card_image_of_injOn hinj
  set M : ℝ := ∑ n ∈ T.image preimageOf, |(n : ℝ)| with hM
  have hImageBounds : ∀ n ∈ T.image preimageOf, (n : ℝ) ∈ Set.Icc (-M) M ∧ |gReal.eval (n : ℝ)| ≤ N := by
    intro n hn
    obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hn
    have hle : |((preimageOf r : ℤ) : ℝ)| ≤ M :=
      Finset.single_le_sum (f := fun n : ℤ => |(n : ℝ)|) (fun _ _ => abs_nonneg _) hn
    refine ⟨abs_le.mp hle, ?_⟩
    have hEvalCast : gReal.eval ((preimageOf r : ℤ) : ℝ) = ((g.eval ((preimageOf r : ℤ) : ℚ) : ℚ) : ℝ) := by
      rw [hgAux, Polynomial.eval_map]
      simp
    rw [hEvalCast, htf r hr]
    exact (hT r hr).1
  have hbound := hC gReal (-M) M leadConst N (T.image preimageOf) hLeadConstPos hNNonneg14 (fun x _ => by rw [hIterDerivEval]) hImageBounds
  rw [hcard] at hbound
  have hdR : (2 : ℝ) ≤ d := by exact_mod_cast hg
  have he : 1 / (d : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hdR
  have hX : (N / leadConst) ^ (1 / (d : ℝ)) ≤ N ^ (1 / 2 : ℝ) / leadConst ^ (1 / (d : ℝ)) := by
    rw [Real.div_rpow hNNonneg14 hLeadConstPos.le]
    exact div_le_div_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le hN he) (by positivity)
  have h1 : (1 : ℝ) ≤ N ^ (1 / 2 : ℝ) := Real.one_le_rpow hN (by norm_num)
  have hRootBoundNonneg : 0 ≤ (N / leadConst) ^ (1 / (d : ℝ)) := by positivity
  have hsum : 1 + (N / leadConst) ^ (1 / (d : ℝ)) ≤ K * N ^ (1 / 2 : ℝ) := by
    have : N ^ (1 / 2 : ℝ) / leadConst ^ (1 / (d : ℝ)) = 1 / leadConst ^ (1 / (d : ℝ)) * N ^ (1 / 2 : ℝ) := by
      ring
    rw [hK, add_mul, one_mul]
    linarith
  calc (T.card : ℝ) ≤ C * (1 + (N / leadConst) ^ (1 / (d : ℝ))) := hbound
    _ ≤ max C 0 * (1 + (N / leadConst) ^ (1 / (d : ℝ))) :=
      mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
    _ ≤ max C 0 * (K * N ^ (1 / 2 : ℝ)) := mul_le_mul_of_nonneg_left hsum (le_max_right _ _)
    _ = max C 0 * K * N ^ (1 / 2 : ℝ) := by ring

theorem sqrt_count_nonpolynomial_curve (hIntPtBound : IntegralPointBoundOffPolynomialCurves) (hCurveHeight4 : CurveHeightBound) (f G : BinaryPolynomial2) (hG : Irreducible G)
    (hno : ¬ ∃ p q : ℚ[X], (0 < p.natDegree ∨ 0 < q.natDegree) ∧ MvPolynomial.aeval ![p, q] G = 0) :
    ∃ C : ℝ, ∀ N : ℝ, 1 ≤ N → ∀ T : Finset ℚ,
      (∀ r ∈ T, |(r : ℝ)| ≤ N ∧ ∃ z : ℤ × ℤ, val G z = 0 ∧ val f z = r) →
        (T.card : ℝ) ≤ C * N ^ (1 / 2 : ℝ) := by
  classical
  obtain ⟨E, C₀, A, hE⟩ := hCurveHeight4 f G hG
  set ε : ℝ := 1 / (2 * ((A : ℝ) + 1)) with hε
  have hEpsPos : 0 < ε := by positivity
  obtain ⟨C₁, hC₁⟩ := hIntPtBound G ε hG.ne_zero hEpsPos
  set K : ℝ := max 1 (|C₀| * 2 ^ A) with hK
  have hK1 : 1 ≤ K := le_max_left _ _
  have hAε : (A : ℝ) * ε ≤ 1 / 2 := by
    rw [hε, mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  have key : ∀ N : ℝ, 1 ≤ N → ∀ T : Finset ℚ,
      (∀ r ∈ T, |(r : ℝ)| ≤ N ∧ ∃ z : ℤ × ℤ, val G z = 0 ∧ val f z = r ∧ r ∉ E) →
        (T.card : ℝ) ≤ max C₁ 0 * K ^ ε * N ^ (1 / 2 : ℝ) := by
    intro N hN T hT
    have hNNonneg14 : (0 : ℝ) ≤ N := by linarith
    choose! pointOf hzf using fun r hr => (hT r hr).2
    have hinj : Set.InjOn pointOf T := by
      intro r₁ h₁ r₂ h₂ he
      rw [← (hzf r₁ h₁).2.1, ← (hzf r₂ h₂).2.1, he]
    have hcard : (T.image pointOf).card = T.card := Finset.card_image_of_injOn hinj
    set Y : ℝ := K * N ^ A with hY
    have hOneLeY : 1 ≤ Y := one_le_mul_of_one_le_of_one_le hK1 (one_le_pow₀ hN)
    have hImageBounds : ∀ z ∈ T.image pointOf, budget z ≤ Y ∧ val G z = 0 ∧ ¬ ∃ p q : ℚ[X],
        (0 < p.natDegree ∨ 0 < q.natDegree) ∧ p.eval 0 = z.1 ∧ q.eval 0 = z.2 ∧
          MvPolynomial.aeval ![p, q] G = 0 := by
      intro z hz
      obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hz
      obtain ⟨zRoot, hfr, hEstimateAux2⟩ := hzf r hr
      refine ⟨?_, zRoot, ?_⟩
      · have h1 := hE (pointOf r) zRoot (by rw [hfr]; exact hEstimateAux2)
        have h2 : |(val f (pointOf r) : ℝ)| ≤ N := by rw [hfr]; exact (hT r hr).1
        have h3 : (1 + |(val f (pointOf r) : ℝ)|) ^ A ≤ (2 * N) ^ A :=
          pow_le_pow_left₀ (by positivity) (by linarith) A
        calc budget (pointOf r) ≤ C₀ * (1 + |(val f (pointOf r) : ℝ)|) ^ A := h1
          _ ≤ |C₀| * (1 + |(val f (pointOf r) : ℝ)|) ^ A :=
            mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity)
          _ ≤ |C₀| * (2 * N) ^ A := mul_le_mul_of_nonneg_left h3 (abs_nonneg _)
          _ = |C₀| * 2 ^ A * N ^ A := by rw [mul_pow]; ring
          _ ≤ K * N ^ A := mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
      · rintro ⟨p, q, hpq, -, -, hParamRoot⟩
        exact hno ⟨p, q, hpq, hParamRoot⟩
    have hbound := hC₁ Y hOneLeY (T.image pointOf) hImageBounds
    rw [hcard] at hbound
    have hYPowLe : Y ^ ε ≤ K ^ ε * N ^ (1 / 2 : ℝ) := by
      rw [hY, Real.mul_rpow (by linarith) (by positivity), ← Real.rpow_natCast_mul hNNonneg14]
      exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hN hAε) (by positivity)
    calc (T.card : ℝ) ≤ C₁ * Y ^ ε := hbound
      _ ≤ max C₁ 0 * Y ^ ε := mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
      _ ≤ max C₁ 0 * (K ^ ε * N ^ (1 / 2 : ℝ)) := mul_le_mul_of_nonneg_left hYPowLe (le_max_right _ _)
      _ = max C₁ 0 * K ^ ε * N ^ (1 / 2 : ℝ) := by ring
  refine ⟨E.card + max C₁ 0 * K ^ ε, fun N hN T hT => ?_⟩
  refine card_le_with_exceptions E (fun r => ∃ z : ℤ × ℤ, val G z = 0 ∧ val f z = r ∧ r ∉ E) _ key N hN T
    fun r hr => ⟨(hT r hr).1, fun hEstimateAux2 => ?_⟩
  obtain ⟨z, hz, hfz⟩ := (hT r hr).2
  exact ⟨z, hz, hfz, hEstimateAux2⟩

def CurveValueCountBound (f G : BinaryPolynomial2) (L : Finset (ℚ[X] × ℚ[X])) (C : ℝ) : Prop :=
  ∀ N : ℝ, 1 ≤ N → ∀ T : Finset ℚ,
    (∀ r ∈ T, |(r : ℝ)| ≤ N ∧ ∃ z : ℤ × ℤ, val G z = 0 ∧ val f z = r ∧
      ∀ l ∈ L, (l.1.eval r, l.2.eval r) ≠ ((z.1 : ℚ), (z.2 : ℚ))) →
    (T.card : ℝ) ≤ C * N ^ (1 / 2 : ℝ)

theorem sqrt_count_param_curve (SL : PolyDerivLowerCount) (f G : BinaryPolynomial2) (p₀ q₀ : ℚ[X]) (E : Finset (ℤ × ℤ))
    (hE : ∀ z : ℤ × ℤ, val G z = 0 → z ∉ E →
      ∃ t : ℤ, (p₀.eval (t : ℚ), q₀.eval (t : ℚ)) = ((z.1 : ℚ), (z.2 : ℚ))) :
    ∃ L : Finset (ℚ[X] × ℚ[X]), (∀ l ∈ L, MvPolynomial.aeval ![l.1, l.2] f = Polynomial.X) ∧
      ∃ C : ℝ, CurveValueCountBound f G L C := by
  classical
  set g := MvPolynomial.aeval ![p₀, q₀] f with hg
  set V : Finset ℚ := E.image (val f) with hV
  have hbase : ∀ z : ℤ × ℤ, val G z = 0 → val f z ∉ V → ∃ t : ℤ, val f z = g.eval (t : ℚ) ∧
      (p₀.eval (t : ℚ), q₀.eval (t : ℚ)) = ((z.1 : ℚ), (z.2 : ℚ)) := by
    intro z hz hzV
    have hzNotMemE : z ∉ E := fun h => hzV (Finset.mem_image_of_mem _ h)
    obtain ⟨t, ht⟩ := hE z hz hzNotMemE
    refine ⟨t, ?_, ht⟩
    rw [hg, eval_aeval_param, ht]
    rfl
  by_cases h2 : 2 ≤ g.natDegree
  · obtain ⟨C, hC⟩ := poly_values_sqrt_count SL g h2
    refine ⟨∅, by simp, V.card + C, fun N hN T hT => card_le_with_exceptions V
      (fun r => ∃ t : ℤ, g.eval (t : ℚ) = r) C hC N hN T fun r hr => ⟨(hT r hr).1, fun hrProp3 => ?_⟩⟩
    obtain ⟨z, hz, hfz, -⟩ := (hT r hr).2
    obtain ⟨t, ht, -⟩ := hbase z hz (by rw [hfz]; exact hrProp3)
    exact ⟨t, by rw [← ht, hfz]⟩
  by_cases h1 : g.natDegree = 1
  · set a := g.coeff 1 with haDef
    set b := g.coeff 0 with hbDef2
    have hgLinear : g = Polynomial.C a * Polynomial.X + Polynomial.C b :=
      Polynomial.eq_X_add_C_of_natDegree_le_one h1.le
    have ha : a ≠ 0 := by
      have hg0 : g ≠ 0 := by
        rintro h
        rw [h] at h1
        simp at h1
      have := Polynomial.leadingCoeff_ne_zero.mpr hg0
      rwa [Polynomial.leadingCoeff, h1] at this
    set s : ℚ[X] := Polynomial.C a⁻¹ * (Polynomial.X - Polynomial.C b) with hsDef2
    refine ⟨{(p₀.comp s, q₀.comp s)}, ?_, V.card + 0, fun N hN T hT => card_le_with_exceptions V
      (fun _ => False) 0 ?_ N hN T fun r hr => ⟨(hT r hr).1, fun hrProp3 => ?_⟩⟩
    · intro l hl
      rw [Finset.mem_singleton] at hl
      subst hl
      change MvPolynomial.aeval ![p₀.comp s, q₀.comp s] f = Polynomial.X
      rw [aeval_comp_param]
      change g.comp s = _
      rw [hgLinear, hsDef2]
      simp only [Polynomial.add_comp, Polynomial.mul_comp, Polynomial.C_comp, Polynomial.X_comp]
      rw [← mul_assoc, ← Polynomial.C_mul, mul_inv_cancel₀ ha, Polynomial.C_1, one_mul]
      ring
    · intro N _ T hT
      have hTEmpty : T = ∅ := Finset.eq_empty_of_forall_notMem fun r hr => (hT r hr).2
      simp [hTEmpty]
    · obtain ⟨z, hz, hfz, hL⟩ := (hT r hr).2
      obtain ⟨t, ht, htSpec⟩ := hbase z hz (by rw [hfz]; exact hrProp3)
      apply hL _ (Finset.mem_singleton_self _)
      have hst : s.eval r = t := by
        rw [hsDef2, ← hfz, ht, hgLinear]
        simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_sub, Polynomial.eval_X,
          Polynomial.eval_add]
        field_simp
        ring
      simp only [Polynomial.eval_comp, hst]
      exact htSpec
  · have h0 : g.natDegree = 0 := by omega
    refine ⟨∅, by simp, V.card + 1, fun N hN T hT =>
      card_le_with_exceptions V (fun r => r          = g.coeff 0) 1 ?_ N hN T
        fun r hr => ⟨(hT r hr).1, fun hrProp3 => ?_⟩⟩
    · intro N hN T hT
      have hle : T.card ≤ 1 := Finset.card_le_one.mpr fun r₁ h₁ r₂ h₂ => by
        rw [(hT r₁ h₁).2, (hT r₂ h₂).2]
      have h4 : (1 : ℝ) ≤ N ^ (1 / 2 : ℝ) := Real.one_le_rpow hN (by norm_num)
      calc (T.card : ℝ) ≤ 1 := by exact_mod_cast hle
        _ ≤ 1 * N ^ (1 / 2 : ℝ) := by linarith
    · obtain ⟨z, hz, hfz, -⟩ := (hT r hr).2
      obtain ⟨t, ht, -⟩ := hbase z hz (by rw [hfz]; exact hrProp3)
      rw [← hfz, ht]
      nth_rewrite 1 [Polynomial.eq_C_of_natDegree_eq_zero h0]
      exact Polynomial.eval_C

theorem exists_curve_value_count_bound (hWeightedHeight2 : IntegralPointBoundOffPolynomialCurves) (SL : PolyDerivLowerCount) (hRatParam : RationalCurveParam) (hCurveHeight4 : CurveHeightBound) (f G : BinaryPolynomial2)
    (hG : Irreducible G) :
    ∃ L : Finset (ℚ[X] × ℚ[X]), (∀ l ∈ L, MvPolynomial.aeval ![l.1, l.2] f = Polynomial.X) ∧
      ∃ C : ℝ, CurveValueCountBound f G L C := by
  by_cases hParamExists : ∃ p q : ℚ[X], (0 < p.natDegree ∨ 0 < q.natDegree) ∧
      MvPolynomial.aeval ![p, q] G = 0
  · obtain ⟨p, q, hpq, hParamRoot⟩ := hParamExists
    obtain ⟨p₀, q₀, E, hE⟩ := hRatParam G p q hG hpq hParamRoot
    exact sqrt_count_param_curve SL f G p₀ q₀ E hE
  · obtain ⟨C, hC⟩ := sqrt_count_nonpolynomial_curve hWeightedHeight2 hCurveHeight4 f G hG hParamExists
    refine ⟨∅, by simp, C, fun N hN T hT => hC N hN T fun r hr => ?_⟩
    obtain ⟨h1, z, hz, hfz, -⟩ := hT r hr
    exact ⟨h1, z, hz, hfz⟩

end CurveValueCount

open CurveValueCount in
theorem curve_value_sqrt_count : CurveCountAssembly := by
  intro hWeightedHeight2 SL hRatParam hCurveHeight4 f H hH
  classical
  have hc : ∀ G : BinaryPolynomial2, ∃ L : Finset (ℚ[X] × ℚ[X]), ∃ C : ℝ, Irreducible G →
      (∀ l ∈ L, MvPolynomial.aeval ![l.1, l.2] f = Polynomial.X) ∧ CurveValueCountBound f G L C := by
    intro G
    by_cases hG : Irreducible G
    · obtain ⟨L, hL, C, hC⟩ := exists_curve_value_count_bound hWeightedHeight2 SL hRatParam hCurveHeight4 f G hG
      exact ⟨L, C, fun _ => ⟨hL, hC⟩⟩
    · exact ⟨∅, 0, fun h => absurd h hG⟩
  choose exceptSet3 boundConst5 hL4 using hc
  set F := (UniqueFactorizationMonoid.factors H).toFinset with hF
  have hirr : ∀ G ∈ F, Irreducible G := fun G hG =>
    UniqueFactorizationMonoid.irreducible_of_factor G (Multiset.mem_toFinset.mp hG)
  refine ⟨F.biUnion exceptSet3, ∑ G ∈ F, boundConst5 G, ?_, fun N hN T hT => ?_⟩
  · intro l hl
    obtain ⟨G, hG, hl⟩ := Finset.mem_biUnion.mp hl
    exact (hL4 G (hirr G hG)).1 l hl
  · set rootsByFactor : BinaryPolynomial2 → Finset ℚ := fun G => T.filter fun r => ∃ z : ℤ × ℤ, val G z = 0 ∧ val f z = r ∧
      ∀ l ∈ exceptSet3 G, (l.1.eval r, l.2.eval r) ≠ ((z.1 : ℚ), (z.2 : ℚ)) with hAuxEstimate5
    have hsub : T ⊆ F.biUnion rootsByFactor := by
      intro r hr
      obtain ⟨-, z, hHZero, hfz, hL⟩ := hT r hr
      obtain ⟨G, hGMem, hGZero⟩ := exists_factor_vanishing hH hHZero
      have hGMemF : G ∈ F := Multiset.mem_toFinset.mpr hGMem
      exact Finset.mem_biUnion.mpr ⟨G, hGMemF, Finset.mem_filter.mpr ⟨hr, z, hGZero, hfz,
        fun l hl => hL l (Finset.mem_biUnion.mpr ⟨G, hGMemF, hl⟩)⟩⟩
    have hcard : (T.card : ℝ) ≤ ∑ G ∈ F, ((rootsByFactor G).card : ℝ) := by
      exact_mod_cast (Finset.card_le_card hsub).trans Finset.card_biUnion_le
    have hG : ∀ G ∈ F, ((rootsByFactor G).card : ℝ) ≤ boundConst5 G * N ^ (1 / 2 : ℝ) := fun G hG =>
      (hL4 G (hirr G hG)).2 N hN (rootsByFactor G) fun r hr => by
        obtain ⟨hrMem7, hw⟩ := Finset.mem_filter.mp hr
        exact ⟨(hT r hrMem7).1, hw⟩
    calc (T.card : ℝ) ≤ ∑ G ∈ F, ((rootsByFactor G).card : ℝ) := hcard
      _ ≤ ∑ G ∈ F, boundConst5 G * N ^ (1 / 2 : ℝ) := Finset.sum_le_sum hG
      _ = (∑ G ∈ F, boundConst5 G) * N ^ (1 / 2 : ℝ) := (Finset.sum_mul _ _ _).symm

end ArithmeticCore.Deduction2.BinaryValues2
