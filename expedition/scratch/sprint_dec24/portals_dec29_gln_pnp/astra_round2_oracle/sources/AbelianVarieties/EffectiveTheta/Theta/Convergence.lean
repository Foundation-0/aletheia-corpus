import AbelianVarieties.EffectiveTheta.Theta.Parts
import AbelianVarieties.ThetaFunctions.ThetaSeries.QuasiPeriods

namespace ThetaBound

open AnalyticThetaSeries.K Matrix Complex Topology

variable {ν : Type} [Fintype ν] [DecidableEq ν] {Ω : Matrix ν ν ℂ}

def shifted (a : V ν) (l : ν → ℤ) (i : ν) : ℂ := (l i : ℂ) + a.1 i

noncomputable def term (Ω : Matrix ν ν ℂ) (a : V ν) (l : ν → ℤ) : ℂ :=
  ex (shifted a l ⬝ᵥ Ω *ᵥ shifted a l + (fun i => 2 * (l i : ℂ) + a.1 i) ⬝ᵥ cx a.2)

omit [DecidableEq ν] in
theorem jet_eq (a : V ν) (j : Option ν) : jet Ω a j = ∑' l, j.elim 1 (shifted a l) * term Ω a l := rfl

omit [DecidableEq ν] in
theorem norm_term (a : V ν) (l : ν → ℤ) : ‖term Ω a l‖ =
    Real.exp (-(Real.pi * ((fun i => (l i : ℝ) + a.1 i) ⬝ᵥ Ω.map im *ᵥ fun i => (l i : ℝ) + a.1 i))) := by
  have e : shifted a l = cx fun i => (l i : ℝ) + a.1 i := by funext i; simp [shifted, cx]
  have e' : (fun i => 2 * (l i : ℂ) + a.1 i) = cx fun i => 2 * (l i : ℝ) + a.1 i := by funext i; simp [cx]
  rw [term, norm_ex₂, e, e', cx_dotProduct_cx, add_im, ofReal_im, add_zero, im_cx_dotProduct, im_mulVec_cx]

omit [DecidableEq ν] in
theorem exists_term_bound (h : (Ω.map im).PosDef) (a : V ν) (R : ℝ) : ∃ ε > 0, ∃ K : ℝ, ∀ W : Matrix ν ν ℂ,
    (∀ i j, ‖W i j - Ω i j‖ ≤ ε) → ∀ l : ν → ℤ,
      Real.exp (R * ∑ i, |(l i : ℝ)|) * ‖term W a l‖ ≤ K * Real.exp (-∑ i, |(l i : ℝ)|) := by
  obtain ⟨c, c0, hc⟩ := exists_mul_sq_sum_abs_le_of_posDef₂ h
  refine ⟨c / 2, by positivity, Real.exp ((|R| + 1) * ∑ i, |a.1 i| + (|R| + 1) ^ 2 / (4 * c)), fun W hW l => ?_⟩
  rw [norm_term, ← Real.exp_add, ← Real.exp_add, Real.exp_le_exp]
  set x : ν → ℝ := fun i => (l i : ℝ) + a.1 i with hx
  have h1 := hc x
  have h2 : |x ⬝ᵥ (W.map im - Ω.map im) *ᵥ x| ≤ c / 2 * (∑ i, |x i|) * ∑ i, |x i| := by
    refine abs_dotProduct_le_mul_sum_abs₂ _ _ fun i => ?_
    change |(W.map im - Ω.map im) i ⬝ᵥ x| ≤ _
    rw [dotProduct_comm]
    exact abs_dotProduct_le_mul_sum_abs₂ _ _ fun j => (abs_im_le_norm (W i j - Ω i j)).trans (hW i j)
  have h3 : ∑ i, |(l i : ℝ)| ≤ ∑ i, |x i| + ∑ i, |a.1 i| := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun i _ => by simpa [hx] using abs_sub (x i) (a.1 i)
  have t0 : 0 ≤ ∑ i, |(l i : ℝ)| := Finset.sum_nonneg fun _ _ => abs_nonneg _
  rw [sub_mulVec, dotProduct_sub] at h2
  generalize ∑ i, |x i| = s at h1 h2 h3
  have h4 : (|R| + 1) * s - (|R| + 1) ^ 2 / (4 * c) ≤ c * s ^ 2 := by
    have : 0 ≤ (2 * c * s - (|R| + 1)) ^ 2 / (4 * c) := by positivity
    have e : (2 * c * s - (|R| + 1)) ^ 2 / (4 * c) =
      c * s ^ 2 - (|R| + 1) * s + (|R| + 1) ^ 2 / (4 * c) := by field_simp; ring
    linarith
  have h5 : c / 2 * s ^ 2 ≤ x ⬝ᵥ W.map im *ᵥ x := by nlinarith [(abs_le.1 h2).1]
  have h6 := mul_le_mul Real.two_le_pi h5 (by positivity) Real.pi_pos.le
  have h7 := mul_le_mul_of_nonneg_left h3 (show 0 ≤ |R| + 1 by positivity)
  have h8 := mul_le_mul_of_nonneg_right (le_abs_self R) t0
  linarith

omit [DecidableEq ν] in
theorem norm_moment_le (a : V ν) (m : List ν) : ∃ K : ℝ, ∀ l : ν → ℤ,
    ‖(m.map (shifted a l)).prod‖ ≤ K * Real.exp (m.length * ∑ i, |(l i : ℝ)|) := by
  induction m with
  | nil => exact ⟨1, by simp⟩
  | cons i m ih =>
    obtain ⟨K, hK⟩ := ih
    refine ⟨(1 + |a.1 i|) * K, fun l => ?_⟩
    have t0 : 0 ≤ ∑ i, |(l i : ℝ)| := Finset.sum_nonneg fun _ _ => abs_nonneg _
    have h1 : |(l i : ℝ)| ≤ ∑ i, |(l i : ℝ)| :=
      Finset.single_le_sum (f := fun i => |(l i : ℝ)|) (fun _ _ => abs_nonneg _) (Finset.mem_univ i)
    have h2 := Real.add_one_le_exp (∑ i, |(l i : ℝ)|)
    have h3 : ‖shifted a l i‖ ≤ (1 + |a.1 i|) * Real.exp (∑ i, |(l i : ℝ)|) := by
      refine (norm_add_le _ _).trans ?_
      rw [norm_intCast, norm_real, Real.norm_eq_abs]
      nlinarith [abs_nonneg (a.1 i)]
    rw [List.map_cons, List.prod_cons, norm_mul, List.length_cons, Nat.cast_succ, add_mul (m.length : ℝ), one_mul,
      Real.exp_add]
    exact (mul_le_mul h3 (hK l) (norm_nonneg _) (by positivity)).trans_eq (by ring)

theorem summable_norm_moment (h : (Ω.map im).PosDef) (a : V ν) (m : List ν) :
    Summable fun l => ‖(m.map (shifted a l)).prod * term Ω a l‖ := by
  obtain ⟨K, hK⟩ := norm_moment_le a m
  obtain ⟨ε, ε0, K', hK'⟩ := exists_term_bound h a m.length
  refine (summable_exp_neg_sum_abs₂.mul_left (|K| * K')).of_nonneg_of_le (fun _ => norm_nonneg _) fun l => ?_
  rw [norm_mul, mul_assoc]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (hK' Ω (fun i j => by simpa using ε0.le) l) (abs_nonneg K))
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right ((hK l).trans
    (mul_le_mul_of_nonneg_right (le_abs_self K) (Real.exp_pos _).le)) (norm_nonneg _)

theorem summable_norm_jet (h : (Ω.map im).PosDef) (a : V ν) (j : Option ν) :
    Summable fun l => ‖j.elim 1 (shifted a l) * term Ω a l‖ := by
  simpa using summable_norm_moment h a j.toList |>.congr fun l => by cases j <;> simp

omit [DecidableEq ν] in
theorem jet_none (h : Ω.IsSymm) (a : V ν) : jet Ω a none = ThetaSeriesValue Ω a := by
  rw [jet_eq, ThetaSeriesValue, theta, ← tsum_mul_left]
  refine tsum_congr fun l => ?_
  have e : shifted a l = (fun i => (l i : ℂ)) + cx a.1 := rfl
  have e' : (fun i => 2 * (l i : ℂ) + a.1 i) = (fun i => (l i : ℂ)) + (fun i => (l i : ℂ)) + cx a.1 := by
    funext i; simp [cx, two_mul]
  rw [Option.elim_none, one_mul, term, ← ex_add₂, e, e']
  simp only [per, two_smul, mulVec_add, dotProduct_add, add_dotProduct]
  rw [dotProduct_mulVec_comm_of_isSymm₂ h (cx a.1) (fun i => (l i : ℂ))]
  congr 1
  ring

omit [DecidableEq ν] in
theorem point_eq (h : Ω.IsSymm) (N : ℕ) (a : V ν) (b : ThetaIndex ν N) : point N Ω a b = tr 1 (pt b) (ThetaSeriesValue Ω) a := by
  simp [point, frame, tr, jet_none h]

omit [DecidableEq ν] in
theorem jet_add_lat (a : V ν) (l : (ν → ℤ) × (ν → ℤ)) (j : Option ν) :
    jet Ω (a + lat l) j = ex ((l.1 ⬝ᵥ l.2 : ℤ) + sym a (lat l)) * jet Ω a j := by
  rw [jet_eq, jet_eq, ← (Equiv.addRight l.1).tsum_eq (fun n => j.elim 1 (shifted a n) * term Ω a n), ← tsum_mul_left]
  refine tsum_congr fun n => ?_
  have e : shifted (a + lat l) n = shifted a (n + l.1) := by
    funext i; simp [shifted, lat]; ring
  have e' : (fun i => 2 * (n i : ℂ) + (a + lat l).1 i) ⬝ᵥ cx (a + lat l).2 =
      ((l.1 ⬝ᵥ l.2 : ℤ) + sym a (lat l)) + (fun i => 2 * ((n + l.1) i : ℂ) + a.1 i) ⬝ᵥ cx a.2 +
        2 * (n ⬝ᵥ l.2 : ℤ) := by
    simp only [dotProduct, sym, cx, lat, Prod.fst_add, Prod.snd_add, Pi.add_apply]
    push_cast
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [Equiv.coe_addRight, term, term, e, e', mul_left_comm, ← ex_add₂, ← add_assoc, ex_add₂ _ (2 * _),
    ex_two_mul_intCast, mul_one, add_left_comm]

end ThetaBound
