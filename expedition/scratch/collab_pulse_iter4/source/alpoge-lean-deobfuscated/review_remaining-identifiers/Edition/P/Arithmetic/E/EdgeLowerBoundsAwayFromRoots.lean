/- Reading edition
Combines a uniform lower bound away from positive edge roots with weighted monomial
estimates and the leading edge approximation.
-/

module
public import P.Arithmetic.P.PolynomialValueSetsOnIntegerLattice

@[expose] public section

noncomputable section
namespace ArithmeticCore.Deduction2.BinaryValues2
open MvPolynomial
open scoped Polynomial

namespace EdgeLowerBounds

theorem edge_polynomial_ne_zero_of_max_weight {f : BinaryPolynomial2} {lam μ : ℚ} (h : IsMaxWeight f lam μ) : edgePolynomial f lam μ ≠ 0 := by
  obtain ⟨m, hm, hw⟩ := h.2
  intro h0
  have hc : (edgePolynomial f lam μ).coeff (m 0) = f.coeff m := by
    unfold edgePolynomial
    rw [Polynomial.finsetSum_coeff, Finset.sum_eq_single m]
    · simp
    · intro m' hm' hmPrimeNeM
      rw [Polynomial.coeff_monomial, ite_eq_right_iff]
      intro hContra
      refine absurd ?_ hmPrimeNeM
      have h1 : m' 1 = m 1 := by
        have hw' := (Finset.mem_filter.1 hm').2.trans hw.symm
        unfold wt at hw'
        rw [hContra] at hw'
        exact_mod_cast add_left_cancel hw'
      ext i
      fin_cases i
      · exact hContra
      · exact h1
    · intro hnot
      exact absurd (Finset.mem_filter.2 ⟨hm, hw⟩) hnot
  rw [h0, Polynomial.coeff_zero] at hc
  exact (MvPolynomial.mem_support_iff.1 hm) hc.symm

theorem cast_ev_eq_aeval (f : BinaryPolynomial2) (z : ℚ × ℚ) :
    ((ev f z : ℚ) : ℝ) = aeval ![(z.1 : ℝ), (z.2 : ℝ)] f := by
  have hx : (![(z.1 : ℝ), (z.2 : ℝ)] : Fin 2 → ℝ) = algebraMap ℚ ℝ ∘ ![z.1, z.2] := by
    ext i
    fin_cases i <;> simp
  rw [hx, MvPolynomial.aeval_algebraMap_apply, eq_ratCast, ev, MvPolynomial.aeval_eq_eval₂Hom,
    Algebra.algebraMap_self]
  rfl

theorem eval_lower_bound_away_from_roots (E : ℚ[X]) (hE : E ≠ 0) (κ A : ℝ) (hκ : 0 < κ) :
    ∃ e : ℝ, 0 < e ∧ ∀ w : ℝ, κ ≤ w → w ≤ A →
      (∀ a : ℝ, 0 < a → 0 < (E.map (algebraMap ℚ ℝ)).rootMultiplicity a → κ ≤ |w - a|) →
        e ≤ |Polynomial.aeval w E| := by
  set T : Set ℝ := ⋂ a : ℝ, ⋂ (_ : 0 < a),
    ⋂ (_ : 0 < (E.map (algebraMap ℚ ℝ)).rootMultiplicity a), {w | κ ≤ |w - a|} with hT
  have hTClosed : IsClosed T :=
    isClosed_iInter fun a => isClosed_iInter fun _ => isClosed_iInter fun _ =>
      isClosed_le continuous_const (continuous_id.sub continuous_const).abs
  have hK : IsCompact (Set.Icc κ A ∩ T) := isCompact_Icc.inter_right hTClosed
  have hmem : ∀ w : ℝ, κ ≤ w → w ≤ A →
      (∀ a : ℝ, 0 < a → 0 < (E.map (algebraMap ℚ ℝ)).rootMultiplicity a → κ ≤ |w - a|) →
        w ∈ Set.Icc κ A ∩ T := fun w h1 h2 h3 =>
    ⟨⟨h1, h2⟩, Set.mem_iInter.2 fun a => Set.mem_iInter.2 fun ha => Set.mem_iInter.2 fun hm =>
      h3 a ha hm⟩
  have hNonzero : ∀ w ∈ Set.Icc κ A ∩ T, Polynomial.aeval w E ≠ 0 := by
    intro w hw h0
    have hRootReal : (E.map (algebraMap ℚ ℝ)).IsRoot w := by
      rw [Polynomial.IsRoot, Polynomial.eval_map_algebraMap]
      exact h0
    have hpos : 0 < (E.map (algebraMap ℚ ℝ)).rootMultiplicity w :=
      (Polynomial.rootMultiplicity_pos (Polynomial.map_ne_zero hE)).2 hRootReal
    have hd := Set.mem_iInter.1 (Set.mem_iInter.1 (Set.mem_iInter.1 hw.2 w)
      (hκ.trans_le hw.1.1)) hpos
    simp only [sub_self, abs_zero, Set.mem_ofPred_eq] at hd
    linarith
  rcases (Set.Icc κ A ∩ T).eq_empty_or_nonempty with h | h
  · refine ⟨1, one_pos, fun w h1 h2 h3 => ?_⟩
    have := hmem w h1 h2 h3
    rw [h] at this
    exact absurd this (Set.notMem_empty w)
  · have hcont : Continuous fun w : ℝ => |Polynomial.aeval w E| :=
      (Polynomial.continuous_aeval E).abs
    obtain ⟨w₀, hw₀, hMinOn⟩ := hK.exists_isMinOn h hcont.continuousOn
    refine ⟨|Polynomial.aeval w₀ E|, abs_pos.2 (hNonzero w₀ hw₀), fun w h1 h2 h3 => ?_⟩
    exact isMinOn_iff.1 hMinOn w (hmem w h1 h2 h3)

theorem monomial_le_of_weight_le {lam μ A u v : ℝ} {i j : ℕ} (hw : i * lam + j ≤ μ) (hWitness : 1 ≤ v) (hu0 : 0 ≤ u)
    (hu : u ≤ A * v ^ lam) : u ^ i * v ^ j ≤ max 1 A ^ i * v ^ μ := by
  have hvPos : 0 < v := one_pos.trans_le hWitness
  have hvPowNonneg : 0 ≤ v ^ lam := Real.rpow_nonneg hvPos.le _
  have hu' : u ≤ max 1 A * v ^ lam := hu.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hvPowNonneg)
  have hM : 0 ≤ max 1 A ^ i := pow_nonneg (zero_le_one.trans (le_max_left _ _)) _
  calc u ^ i * v ^ j ≤ (max 1 A * v ^ lam) ^ i * v ^ j :=
        mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hu0 hu' i) (pow_nonneg hvPos.le _)
    _ = max 1 A ^ i * v ^ (lam * i + j) := by
        rw [mul_pow, ← Real.rpow_mul_natCast hvPos.le, Real.rpow_add hvPos, Real.rpow_natCast]
        ring
    _ ≤ max 1 A ^ i * v ^ μ :=
        mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hWitness (by linarith)) hM

end EdgeLowerBounds

open EdgeLowerBounds in
theorem away_root_bound_of_edge_approx : ApproxImpliesOffRoot := by
  intro hTail f lam μ κ A htop hTopDegree hκ
  obtain ⟨e, he, hE⟩ := eval_lower_bound_away_from_roots (edgePolynomial f lam μ) (edge_polynomial_ne_zero_of_max_weight htop) κ A hκ
  obtain ⟨c, hc1, hc⟩ := hTail f lam μ A (e / 2) htop.1 (by positivity)
  set M : ℝ := max 1 A ^ f.degreeOf 0 with hM
  have hM1 : 1 ≤ M := one_le_pow₀ (le_max_left _ _)
  obtain ⟨q, hqPos, hq⟩ := exists_rat_btwn (show (0 : ℝ) < e / (2 * M) by positivity)
  refine ⟨c, by linarith, q, by exact_mod_cast hqPos, ?_⟩
  intro z hz m hm
  suffices h : (q : ℝ) * (|(z.1 : ℝ)| ^ m 0 * |(z.2 : ℝ)| ^ m 1) ≤ |((ev f z : ℚ) : ℝ)| by
    exact_mod_cast h
  obtain ⟨⟨hu0, huBound, hcSpec⟩, hnot⟩ := hz
  set U : ℝ := (z.1 : ℝ) with hU
  set V : ℝ := (z.2 : ℝ) with hV
  have hUPos : 0 < U := by rw [hU]; exact_mod_cast hu0
  have hV1 : 1 ≤ V := by linarith
  have hV0 : 0 < V := by linarith
  have hVl : 0 < V ^ (lam : ℝ) := Real.rpow_pos_of_pos hV0 _
  have hVMuPos : 0 < V ^ (μ : ℝ) := Real.rpow_pos_of_pos hV0 _
  have hULower6 : κ * V ^ (lam : ℝ) < U := by
    by_contra h
    exact hnot (Or.inl ⟨hu0, not_lt.1 h, hcSpec⟩)
  have hRootGap : ∀ a : ℝ, 0 < a → 0 < edgeRootMultiplicity f lam μ a →
      κ * V ^ (lam : ℝ) < |U - a * V ^ (lam : ℝ)| := by
    intro a ha hMultPos
    by_contra h
    exact hnot (Or.inr ⟨a, ha, hMultPos, not_lt.1 h, hcSpec⟩)
  set w : ℝ := U / V ^ (lam : ℝ) with hw
  have hw1 : κ ≤ w := (le_div_iff₀ hVl).2 hULower6.le
  have hwLeA : w ≤ A := (div_le_iff₀ hVl).2 huBound
  have hRootFar : ∀ a : ℝ, 0 < a →
      0 < ((edgePolynomial f lam μ).map (algebraMap ℚ ℝ)).rootMultiplicity a → κ ≤ |w - a| := by
    intro a ha hMultPos
    have heq : w - a = (U - a * V ^ (lam : ℝ)) / V ^ (lam : ℝ) := by
      rw [hw]
      field_simp
    rw [heq, abs_div, abs_of_pos hVl, le_div_iff₀ hVl]
    exact (hRootGap a ha hMultPos).le
  have hEvalLower := hE w hw1 hwLeA hRootFar
  have happ := hc U V (by rw [abs_of_pos hUPos]; exact huBound) hcSpec
  have hEvalLowerHalf : e / 2 * V ^ (μ : ℝ) ≤ |aeval ![U, V] f| := by
    have h1 : V ^ (μ : ℝ) * e ≤ |V ^ (μ : ℝ) * Polynomial.aeval w (edgePolynomial f lam μ)| := by
      rw [abs_mul, abs_of_pos hVMuPos]
      exact mul_le_mul_of_nonneg_left hEvalLower hVMuPos.le
    have h2 := abs_sub_abs_le_abs_sub (V ^ (μ : ℝ) * Polynomial.aeval w (edgePolynomial f lam μ))
      (aeval ![U, V] f)
    rw [abs_sub_comm] at h2
    linarith
  have hwt : (m 0 : ℝ) * lam + m 1 ≤ μ := by
    have h := (Rat.cast_le (K := ℝ)).2 (htop.1 m hm)
    push_cast [wt] at h
    exact h
  have hMonomialBound : U ^ m 0 * V ^ m 1 ≤ M * V ^ (μ : ℝ) :=
    (monomial_le_of_weight_le hwt hV1 hUPos.le huBound).trans (mul_le_mul_of_nonneg_right
      (pow_le_pow_right₀ (le_max_left _ _) (monomial_le_degreeOf 0 hm)) hVMuPos.le)
  have hq' : (q : ℝ) * M ≤ e / 2 := by
    have := mul_le_mul_of_nonneg_right hq.le (zero_le_one.trans hM1)
    rwa [div_mul_eq_mul_div, mul_div_mul_right _ _ (by positivity : M ≠ 0)] at this
  rw [cast_ev_eq_aeval, abs_of_pos hUPos, abs_of_pos hV0]
  calc (q : ℝ) * (U ^ m 0 * V ^ m 1) ≤ q * (M * V ^ (μ : ℝ)) :=
        mul_le_mul_of_nonneg_left hMonomialBound (by exact_mod_cast hqPos.le)
    _ = (q * M) * V ^ (μ : ℝ) := by ring
    _ ≤ e / 2 * V ^ (μ : ℝ) := mul_le_mul_of_nonneg_right hq' hVMuPos.le
    _ ≤ |aeval ![U, V] f| := hEvalLowerHalf

end ArithmeticCore.Deduction2.BinaryValues2
