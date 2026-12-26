/- Reading edition
Combines factorization estimates, Witt vector nonvanishing, null submodule membership, and
prime selection to derive the conditional height–conductor bound.
-/

module
public import P.Arithmetic.R.RelationDegreeAndHouseBoundsPart2
public import P.Arithmetic.H.HeightEliminationNumericalBoundsPart2

@[expose] public section

noncomputable section
namespace ArithmeticCore.HeightElimination
open AuxiliaryTheory AuxiliaryTheory.CoordinateModels.WittPolynomials MvPolynomial NumberField

theorem ev_frobenius_X {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {ι : Type} {m : ℕ} (ζ : CoordinateFamily p ι K) (x : ι) :
    ev K (fun _ : ι => m + 1) ζ (wittFrobeniusSubstitution p (fun _ : ι => m + 1) K (X x)) = (ζ x).coeff 0 ^ p ^ m := by
  have : (wittVariables p (fun _ : ι => m + 1) K x).coeff 0 = X ⟨(x, 0), Nat.succ_pos m⟩ := by
    simp [wittVariables, WittVector.coeff_mk]
  rw [wittFrobeniusSubstitution, aeval_X, this, map_pow]
  exact congrArg (· ^ p ^ m) (ev_X (K := K) (dep := fun _ : ι => m + 1) ζ ⟨(x, 0), Nat.succ_pos m⟩)

theorem coeff_ne_zero2 {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [CharP K p] {d : ℕ} {a : Fin d → WittVector p K}
    {N : ℤ} (h : ∏ i, a i = (N : WittVector p K)) (hN : ¬ (p : ℤ) ∣ N) (i : Fin d) : (a i).coeff 0 ≠ 0 := by
  have h1 := congrArg (WittVector.constantCoeff (p := p) (R := K)) h
  rw [map_prod, map_intCast] at h1
  have h2 : (N : K) ≠ 0 := mt (CharP.intCast_eq_zero_iff K p _).1 hN
  rw [← h1] at h2
  exact Finset.prod_ne_zero_iff.1 h2 i (Finset.mem_univ i)

variable {F : Type} [Field F] [NumberField F]

theorem TranscendenceData.importedHeightGapProof {s m κ d t : ℕ} {h o : ℝ} {z : AuxVar2 (exponentR d t) → 𝓞 F} (hd : 1 ≤ d)
    (fd : TranscendenceData d (exponentR d t) (1 / (t + 2) / 2 ^ (d + 2)) h o z) (ho : 0 ≤ o) (hr : exponentR d t * o ≤ h) (j : ℕ) :
    indicatorWeight d (exponentR d t) s (certificateScaleIndex s d t) m κ (fun x => logHouse (z x)) j + h ≤
      dyadicPairEntry d s (certificateScaleIndex s d t) m κ j * integerLogHeight (Algebra.norm ℤ (z (energyAtZeroOrC (exponentR d t) j))) := by
  have hd' : (1 : ℝ) ≤ d := Nat.one_le_cast.2 hd
  cases j with
  | zero =>
    obtain ⟨w, hw⟩ : ∃ w : ℝ, w = (t + 2) * 2 ^ (d + 2) := ⟨_, rfl⟩
    have ht : (0 : ℝ) ≤ t := Nat.cast_nonneg _
    have hw1 : 1 ≤ w := hw ▸ one_le_mul_of_one_le_of_one_le (by linarith) (one_le_pow₀ one_le_two)
    have hCast : (exponentR d t : ℝ) = 22 * w := by rw [hw, exponentR]; push_cast; ring
    have el : (certificateScaleIndex s d t : ℝ) = 40 * (s + 1) * w := by rw [hw, certificateScaleIndex]; push_cast; ring
    have hDiv : (1 / (t + 2) / 2 ^ (d + 2) : ℝ) = 1 / w := by rw [hw, div_div]
    obtain ⟨y, hy⟩ : ∃ y : ℝ, y = h / (22 * w) := ⟨_, rfl⟩
    have hEq : h = 22 * w * y := by rw [hy]; field_simp
    have hOLe : o ≤ y := by
      rw [hy, le_div_iff₀ (by positivity), mul_comm, ← hCast]
      exact hr
    have hy0 : 0 ≤ y := ho.trans hOLe
    have hwy : y ≤ w * y := le_mul_of_one_le_left hy0 hw1
    have h1 := fd.hundred_le_lam AuxVar2.prodA (by simp)
    have h2 := fd.hundred_le_lam AuxVar2.base_specialization (by simp)
    obtain ⟨h3, h4⟩ := fd.unit
    have h5 := fd.lo
    rw [hCast, ← hy] at h3 h4
    have hMul : h * (1 / w - 6 / (22 * w)) = 16 * y := by rw [hy]; field_simp; ring
    rw [hCast, hDiv, hMul] at h5
    have hT : (1 : ℝ) ≤ baseMultiplicity m := Nat.one_le_cast.2 (Nat.succ_le_of_lt (by unfold baseMultiplicity; positivity))
    have := initial_weight_add_margin_le (S := logHouse (z AuxVar2.prodA) + logHouse (z AuxVar2.base_specialization)) (a := logHouse (z AuxVar2.unitA) + logHouse (z AuxVar2.unitB))
      (N := integerLogHeight (Algebra.norm ℤ (z AuxVar2.energy))) hd' hT (Nat.cast_nonneg s) hw1 hy0 (by linarith) (by linarith)
      (le_trans (mul_le_mul_of_nonneg_left (by linarith) (by linarith)) h5)
    simp only [indicatorWeight, dyadicPairEntry, energyAtZeroOrC]
    rw [Nat.cast_mul, Nat.cast_sub (twice_s_add_one_le_length s d t), hCast, el]
    push_cast
    linarith
  | succ j =>
    have h1 := fd.hundred_le_lam AuxVar2.a (by simp)
    have h2 := fd.hundred_le_lam AuxVar2.b (by simp)
    have h3 := fd.hundred_le_lam AuxVar2.c (by simp)
    have h4 : (8 * d : ℝ) ≤ exponentR d t := by exact_mod_cast eight_mul_degree_le_exponent d t
    have := successor_weight_add_height_le (κ := κ) (G := degreeStepFactor d κ (j + 1)) (S := ∑ i ∈ Finset.range j, (degreeStepFactor d κ (i + 1) : ℝ)) hd'
      (Nat.cast_nonneg κ) (by exact_mod_cast first_order_le_successor_order hd κ j) (by exact_mod_cast scaled_sum_le_next_order hd κ j) (by positivity) ho
      ((mul_le_mul_of_nonneg_right h4 ho).trans hr) (max_le h1 (max_le h2 h3)) h3 fd.small fd.hNormHeight2
    simp only [indicatorWeight, dyadicPairEntry, energyAtZeroOrC]
    rw [Finset.sum_range_succ]
    exact this

theorem exists_pow_eval_lower_bound : HeightBoundReduction := by
  intro cF hF hA s m κ d t J₀ Q hd hc hO F _ _ hField x h0 h1
  by_contra hcon
  have hL := one_le_lD2 F
  have hN := logarithmic_radical_nonneg x
  have ht : (0 : ℝ) ≤ t := Nat.cast_nonneg _
  have hd' : (1 : ℝ) ≤ d := Nat.one_le_cast.2 hd
  have hr := two_le_deg_param d t
  have hr' : (2 : ℝ) ≤ exponentR d t := by exact_mod_cast hr
  have hlt : (1 + 1 / (t + 1)) * StatementData.logarithmicRadical2 x +
      (exponentR d t * (cF d (exponentR d t) * onePlusLogAbsDiscriminant F) + J₀ * onePlusLogAbsDiscriminant F + Q * onePlusLogAbsDiscriminant F + onePlusLogAbsDiscriminant F) < StatementData.ht x := by
    refine lt_of_eq_of_lt ?_ (not_le.1 hcon)
    simp only [auxiliaryBound4, onePlusLogAbsDiscriminant]
    push_cast
    ring
  obtain ⟨o, ho⟩ : ∃ o : ℝ, o = cF d (exponentR d t) * onePlusLogAbsDiscriminant F := ⟨_, rfl⟩
  rw [← ho] at hlt
  have hONonneg : 0 ≤ o := by rw [ho]; positivity
  have hJLeJMulLD : (J₀ : ℝ) ≤ J₀ * onePlusLogAbsDiscriminant F := le_mul_of_one_le_right (Nat.cast_nonneg _) hL
  have hQLeQMulLD : (Q : ℝ) ≤ Q * onePlusLogAbsDiscriminant F := le_mul_of_one_le_right (Nat.cast_nonneg _) hL
  have hJNonneg : (0 : ℝ) ≤ J₀ := Nat.cast_nonneg _
  have hQNonneg : (0 : ℝ) ≤ Q := Nat.cast_nonneg _
  have hro : 2 * o ≤ exponentR d t * o := mul_le_mul_of_nonneg_right hr' hONonneg
  have hN' : 0 ≤ (1 + 1 / (t + 1)) * StatementData.logarithmicRadical2 x := by positivity
  have hδ : StatementData.logarithmicRadical2 x ≤ (1 - 1 / (t + 2)) * StatementData.ht x := by
    have e : (1 - 1 / (t + 2) : ℝ) = (1 + 1 / (t + 1) : ℝ)⁻¹ := by field_simp; ring
    rw [e, le_inv_mul_iff₀ (by positivity)]
    linarith
  obtain ⟨h, z, hh, fd⟩ := hF F d (exponentR d t) hField hr (1 / (t + 2)) x (by positivity)
    ((div_le_one (by positivity)).2 (by linarith)) h0 h1 hδ (by rw [← ho]; linarith)
  rw [← ho] at fd
  have hOneLeH : 1 ≤ h := by linarith
  have hHLeDMulH : h ≤ d * h := le_mul_of_one_le_left (by linarith) hd'
  obtain ⟨J, hJEq⟩ : ∃ J : ℝ, J = 50 * (d * h) := ⟨_, rfl⟩
  have hJPos : 0 < J := by linarith
  obtain ⟨hRequired, hKAddTwo, hLower2⟩ := required_degree_lower_bounds s (certificateScaleIndex s d t) m κ hd hr
  have hFiftyDLeBound : (50 * d : ℝ) ≤ requiredDegree d (exponentR d t) s (certificateScaleIndex s d t) m κ := by exact_mod_cast hKAddTwo
  have hNonneg : ∀ y, 0 ≤ logHouse (z y) / J := fun y => div_nonneg (logHouse_nonneg2 _) hJPos.le
  have hNorm : ∀ y, integerLogHeight (Algebra.norm ℤ (z y)) ≤ d * logHouse (z y) := fun y => hField ▸ integer_log_height_norm_le (z y)
  have hNormHeight2 : integerLogHeight (Algebra.norm ℤ (z AuxVar2.c)) ≤ 2 * (d * h) := by
    have := mul_le_mul_of_nonneg_left (show logHouse (z AuxVar2.c) ≤ 2 * h by linarith [fd.hundred_le_lam AuxVar2.c (by simp)])
      (by linarith : (0 : ℝ) ≤ d)
    linarith [hNorm AuxVar2.c]
  have nm : integerLogHeight (Algebra.norm ℤ (z AuxVar2.m)) ≤ d * h :=
    (hNorm AuxVar2.m).trans (mul_le_mul_of_nonneg_left (by linarith [fd.small]) (by linarith))
  obtain ⟨p, hp, σ, hPNotDvdProduct, hkp, hσ, hSigmaBound⟩ := hO F hField J z
    (fun i => MvPolynomial.map (algebraMap ℤ (𝓞 F)) (rel (exponentR d t) i)) (energyAtZeroOrC _) (dyadicPairEntry d s (certificateScaleIndex s d t) m κ)
    (fun y => logHouse (z y) / J) (indicatorWeight d (exponentR d t) s (certificateScaleIndex s d t) m κ fun y => logHouse (z y) / J)
    (Algebra.norm ℤ (z AuxVar2.c) * Algebra.norm ℤ (z AuxVar2.m)) (by linarith) (by change Q * onePlusLogAbsDiscriminant F ≤ J; linarith)
    (fun y => ⟨(div_mul_cancel₀ _ hJPos.ne').ge, by
      rw [div_le_iff₀ hJPos]
      linarith [fd.all y]⟩)
    (fun i => ⟨(Finset.sup_mono (support_map_subset _ _)).trans ((relation_degree_coeff_bound hr i).1.trans hRequired), fun a => by
      have := mul_le_mul_of_nonneg_left (log_house_int_cast_le_two (F := F) ((relation_degree_coeff_bound hr i).2 a)) hQNonneg
      rw [coeff_map, eq_intCast]
      change Q * logHouse _ ≤ J
      linarith, by rw [eval_map, ← aeval_def]; exact fd.rel i⟩)
    (fun j hj => ⟨hLower2 j hj, by
      cases j with
      | zero => have := fd.hi; simp only [energyAtZeroOrC]; linarith
      | succ j => simp only [energyAtZeroOrC]; linarith, stage_weight_nonneg hd _ _ _ _ _ hNonneg j, by
      have h2 := fd.importedHeightGapProof (s := s) (m := m) (κ := κ) hd hONonneg (by linarith) j
      have h3 : 1 / (requiredDegree d (exponentR d t) s (certificateScaleIndex s d t) m κ : ℝ) ≤ h / J := by
        rw [div_le_div_iff₀ (by linarith) hJPos]
        nlinarith
      rw [stage_weight_div _ _ _ _ _ _ _ hJPos, ← mul_div_assoc]
      refine (add_le_add le_rfl h3).trans ?_
      rw [← add_div]
      exact div_le_div_of_nonneg_right h2 hJPos.le⟩)
    (mul_ne_zero (Algebra.norm_ne_zero_iff.2 fd.ne.1) (Algebra.norm_ne_zero_iff.2 fd.ne.2))
    ((logHeight_mul_le2 _ _).trans (by nlinarith))
  obtain ⟨e, e', hmem⟩ := hA s (certificateScaleIndex s d t) m κ d (exponentR d t) _ hc hd hr (twice_s_add_one_le_length s d t) le_rfl p hkp _ hNonneg
  have hPolynomialEval : ∀ (q : Fin 7 × Fin d) (f : MvPolynomial (AuxVar2 (exponentR d t)) ℤ),
      eval₂ ((WittVector.map C).comp (σ q.2))
        (fun y => wittVariables p (fun _ : AuxVar2 (exponentR d t) × Fin d => m + 1) (PrimeCoordinates.PrimeFieldClosure p) (y, q.2))
        (MvPolynomial.map (algebraMap ℤ (𝓞 F)) f) =
      aeval (fun y => wittVariables p (fun _ : AuxVar2 (exponentR d t) × Fin d => m + 1) (PrimeCoordinates.PrimeFieldClosure p) (y, q.2)) f := fun q f => by
    rw [eval₂_map, aeval_def]
    congr 1
    exact RingHom.ext_int _ _
  simp only [hPolynomialEval] at hSigmaBound
  have hz := hSigmaBound _ hmem
  have hSigmaCNeZero := coeff_ne_zero2 (hσ (z AuxVar2.c)) fun hdvd => hPNotDvdProduct (hdvd.mul_right _)
  have hSigmaMNeZero := coeff_ne_zero2 (hσ (z AuxVar2.m)) fun hdvd => hPNotDvdProduct (hdvd.mul_left _)
  simp only [map_prod, map_mul, map_pow, ev_frobenius_X] at hz
  exact Finset.prod_ne_zero_iff.2 (fun i _ => mul_ne_zero (pow_ne_zero _ (pow_ne_zero _ (hSigmaCNeZero i)))
    (pow_ne_zero _ (pow_ne_zero _ (hSigmaMNeZero i)))) hz

end ArithmeticCore.HeightElimination
