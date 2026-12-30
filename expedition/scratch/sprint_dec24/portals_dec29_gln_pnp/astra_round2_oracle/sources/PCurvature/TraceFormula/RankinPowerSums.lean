import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Algebra.Group.SubmonoidClosure

namespace PCurvatureTheory.Trace.Rankin
open Filter Topology

def powSum {R : Type*} [CommRing R] (M : Multiset R) (n : ℕ) : R := (M.map (· ^ n)).sum

theorem map_powSum {R R' : Type*} [CommRing R] [CommRing R'] (f : R →+* R') (M : Multiset R) (n : ℕ) : f (powSum M n) = powSum (M.map f) n := by
  simp [powSum, map_multiset_sum]

theorem mul_powSum {R : Type*} [CommRing R] (c : R) (M : Multiset R) (n : ℕ) : c ^ n * powSum M n = powSum (M.map (c * ·)) n := by
  simp [powSum, mul_pow, Multiset.sum_map_mul_left]

def PolesWithin (R : ℝ) (u : ℕ → ℂ) : Prop := ∃ B Γ : Multiset ℂ, (∀ β ∈ B, ‖β‖ ≤ R) ∧ ∀ n > 0, u n = powSum B n - powSum Γ n

theorem PolesWithin.sum {R : ℝ} {I : Type*} (s : Finset I) {u : I → ℕ → ℂ} (h : ∀ i, PolesWithin R (u i)) : PolesWithin R (∑ i ∈ s, u i) := by
  refine Finset.sum_induction _ _ ?_ ⟨0, 0, by simp, by simp⟩ fun i _ => h i
  rintro u v ⟨B, Γ, hB, hu⟩ ⟨B', Γ', hB', hv⟩
  refine ⟨B + B', Γ + Γ', fun β h => (Multiset.mem_add.1 h).elim (hB β) (hB' β), fun n hn => ?_⟩
  simp only [Pi.add_apply, hu n hn, hv n hn, powSum, Multiset.map_add, Multiset.sum_add]
  ring

theorem frequently_re (M : Multiset ℂ) : ∃ᶠ m in atTop, ∀ z ∈ M, ‖z‖ ^ m / 2 ≤ (z ^ m).re := by
  classical
  let x : M.toFinset → Circle := fun z => Circle.exp (z : ℂ).arg
  have near : ∀ᶠ y : M.toFinset → Circle in 𝓝 1, ∀ z, 1 / 2 < (y z : ℂ).re := eventually_all.2 fun z =>
    continuousAt_const.eventually_lt (Complex.continuous_re.comp (continuous_subtype_val.comp (continuous_apply z))).continuousAt (by norm_num)
  refine ((mapClusterPt_one_atTop_pow x).frequently near).mono fun m hm z hz => ?_
  have h := hm ⟨z, Multiset.mem_toFinset.2 hz⟩
  simp only [x, Pi.pow_apply, Circle.coe_pow, Circle.coe_exp] at h
  conv_rhs => rw [← Complex.norm_mul_exp_arg_mul_I z, mul_pow, ← Complex.ofReal_pow, Complex.re_ofReal_mul]
  nlinarith [pow_nonneg (norm_nonneg z) m]

theorem re_powSum (M : Multiset ℂ) (m : ℕ) : (powSum M m).re = (M.map fun z => (z ^ m).re).sum := by
  simpa [powSum] using map_multiset_sum Complex.reAddGroupHom (M.map (· ^ m))

theorem PolesWithin.norm_pow_le {R : ℝ} {u : ℕ → ℂ} (h : PolesWithin R u) (hR : 0 < R) {M : Multiset ℂ} {n k : ℕ} (hn : 0 < n)
    (le : ∀ m > 0, (powSum M m).re ^ k ≤ (u (n * m)).re) {a : ℂ} (ha : a ∈ M) : ‖a‖ ^ k ≤ R ^ n := by
  obtain ⟨B, Γ, hB, hu⟩ := h
  by_contra! lt
  have big := (tendsto_pow_atTop_atTop_of_one_lt ((one_lt_div (pow_pos hR n)).2 lt)).eventually_gt_atTop (2 ^ k * B.card)
  obtain ⟨m, hm, big, pos⟩ := ((frequently_re (M + Γ.map (· ^ n))).and_eventually (big.and (eventually_gt_atTop 0))).exists
  have nonneg (z : ℂ) hz : 0 ≤ (z ^ m).re := le_trans (by positivity) (hm z hz)
  have h1 : ‖a‖ ^ m / 2 ≤ (powSum M m).re := by
    rw [re_powSum]
    exact (hm a (by simp [ha])).trans (Multiset.single_le_sum (Multiset.forall_mem_map_iff.2 fun z hz => nonneg z (by simp [hz])) _
      (Multiset.mem_map_of_mem (fun z : ℂ => (z ^ m).re) ha))
  have h2 : 0 ≤ (powSum Γ (n * m)).re := by
    rw [re_powSum]
    refine Multiset.sum_nonneg (Multiset.forall_mem_map_iff.2 fun z hz => ?_)
    rw [pow_mul]
    exact nonneg _ (Multiset.mem_add.2 (.inr (Multiset.mem_map_of_mem _ hz)))
  have h3 : (powSum B (n * m)).re ≤ B.card * R ^ (n * m) := by
    rw [re_powSum]
    refine (Multiset.sum_le_card_nsmul _ (R ^ (n * m)) (Multiset.forall_mem_map_iff.2 fun z hz => ?_)).trans (by simp)
    exact (Complex.re_le_norm _).trans (by rw [norm_pow]; gcongr; exact hB z hz)
  have h4 := (pow_le_pow_left₀ (by positivity) h1 k).trans (le m pos)
  rw [hu _ (by positivity), Complex.sub_re, div_pow, div_le_iff₀ (by positivity), pow_right_comm] at h4
  rw [div_pow, lt_div_iff₀ (by positivity), ← pow_mul R] at big
  nlinarith [pow_pos (two_pos (α := ℝ)) k]

end PCurvatureTheory.Trace.Rankin
