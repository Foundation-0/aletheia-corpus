import AbcConjecture.NumberFields.AllDegrees.Laws.FibreInequalities.IntegerPointStatement

open MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AbcNumberFields.DegreeFree.Laws.CurveB
open AbcFoundations AbcFoundations.Heights HCone NumberField UniformInequality AbcNumberFields.DegreeFree AbcNumberFields.DegreeFree.Layer

namespace PointEvalBound
variable {A : Host} {k : ℕ} (E : A.B.IntegerNodeData₂ k)

theorem word_gam (e : ℕ) : A.B.toLeveledPartitionPartyModel.Word (E.Gam e) :=
  (E.word_hFam (fun v => (E.fin v).2) e e).2

theorem fin_fib {q : A.F × A.F} (hq : E.Off q) : A.Fin' (E.fib q) := by
  rw [← E.hnCurve_fiber_of_off hq]
  refine ⟨(E.finite_range_hnCurve_step.image (·.fib q)).subset (Set.range_subset_iff.2 fun a => ⟨_, ⟨a, rfl⟩, rfl⟩), fun a => ?_⟩
  rw [HarderNarasimhan.Data.hnCurve_fiber_step, E.labelWordSubbundle_fib _ hq.1]
  exact PP.Word.map _ (E.word_hFam (fun v => (E.fin v).2) _ _).1

theorem intLab_fib {q : A.F × A.F} (hq : E.Off q) : HarderNarasimhan.IsIntegerLabel (E.fib q) E.RR :=
  E.hnCurve_fiber_of_off hq ▸ E.intLab_fib hq.1

theorem bAt_bot (ℓ : Nat.Primes) (n : A.X ℓ) : A.B.bAt ℓ (⊥ : A.M.Sub Unit) n = 0 := by
  rw [ArithOver.bAt, A.B.bar_unit, (A.pl ℓ).bar_bot, Closed.bSub_bot n.pt.2]

theorem bAt_top (ℓ : Nat.Primes) {n : A.X ℓ} (hn : (A.pl ℓ).vol n = 0) : A.B.bAt ℓ (⊤ : A.M.Sub Unit) n = 0 := by
  have top := Closed.bSub_top (ι := Unit) n.pt.2
  rw [Closed.pow_unit] at top
  rw [ArithOver.bAt, A.B.bar_unit, (A.pl ℓ).bar_top, top]
  exact mul_eq_zero_of_right _ hn

theorem b_eq_sum (ℓ : Nat.Primes) {y : A.M.F} {R : ℕ} (hy : HarderNarasimhan.IsIntegerLabel y R) {n : A.X ℓ} (hn : (A.pl ℓ).vol n = 0) :
    (A.pl ℓ).b y n = ∑ i ∈ Finset.Ioc (-(R : ℤ)) R, A.B.bAt ℓ (y.step i) n := by
  have hy' := mesh_iff_intLab.2 hy
  have integral : (A.pl ℓ).b y n = ∫ c, A.B.bAt ℓ (y.step c) n := by
    simp only [(A.pl ℓ).b_eq_integral y (hy'.finite_range one_pos) n hn, ArithOver.bAt, A.B.bar_unit]
  rw [integral, hy'.integral_step one_pos (fun S => A.B.bAt ℓ S n) (bAt_bot ℓ n) (bAt_top ℓ hn) (mul_one _).ge]
  simp

theorem sum_Ioc_eq_sum_range (R : ℕ) (f : ℝ → ℝ) :
    ∑ i ∈ Finset.Ioc (-(R : ℤ)) R, f i = ∑ j ∈ Finset.range (2 * R), f (R - j) := by
  refine Finset.sum_nbij' (fun i => (R - i).toNat) (fun j => R - j) (fun i hi => ?_) (fun j hj => ?_)
    (fun i hi => ?_) (fun j _ => by simp) fun i hi => ?_
  all_goals simp only [Finset.mem_Ioc, Finset.mem_range] at *
  · omega
  · omega
  · omega
  · rw [← Int.cast_natCast (R - i : ℤ).toNat, Int.toNat_of_nonneg (by omega)]
    simp

theorem sum_length_step_eq_add_mean {y : A.M.F} {R : ℕ} (hy : HarderNarasimhan.IsIntegerLabel y R) :
    ∑ j ∈ Finset.range (2 * R), FiniteLengthSystem.lg (y.step (R - j)) = R + y.mean := by
  rw [← hy.mean_eq, A.mass, mul_one, add_comm]

theorem sum_sum_range (a : ℕ → ℝ) (n : ℕ) :
    ∑ j ∈ Finset.range n, ∑ i ∈ Finset.range j, a i = ∑ i ∈ Finset.range n, (n - 1 - i) * a i := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, Finset.sum_range_succ, ← Finset.sum_add_distrib]
    push_cast
    rw [show (n + 1 - 1 - n : ℝ) = 0 by ring, zero_mul, add_zero]
    exact Finset.sum_congr rfl fun i _ => by ring

theorem sum_length_gamma_sub_eq_norm_fibre_sq_sub {q : A.F × A.F} (hq : E.Off q) :
    ∑ j ∈ Finset.range (2 * E.RR), (FiniteLengthSystem.lg (E.Gam j) - j * FiniteLengthSystem.lg ((E.fib q).step (E.RR - j))) =
      nrm (E.fib q) ^ 2 - E.RR ^ 2 := by
  simp only [E.length_Gamma_eq_sum_hnCurve_steps hq.1, E.hnCurve_fiber_of_off hq]
  rw [(intLab_fib E hq).nrm_sq, A.mass, mul_one, add_sub_cancel_left, Finset.sum_sub_distrib, sum_sum_range,
    ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun i _ => by push_cast; ring

theorem margin_le (R : ℕ) : (2 * R : ℕ) * (5 * mg (4 * R + 1)) ≤ 200 * (R : ℝ) ^ 2 * Real.log (2 * R) := by
  rcases R.eq_zero_or_pos with rfl | hR
  · simp
  have h : (1 : ℝ) ≤ R := by exact_mod_cast hR
  have h₁ : Real.log (2 * (4 * R + 1)) ≤ 4 * Real.log (2 * R) := by
    have : (R : ℝ) ≤ R ^ 4 := le_self_pow₀ h (by norm_num)
    calc Real.log (2 * (4 * R + 1)) ≤ Real.log ((2 * R) ^ 4) := Real.log_le_log (by positivity) (by linarith)
      _ = 4 * Real.log (2 * R) := by rw [Real.log_pow]; norm_num
  have h₂ : mg (4 * R + 1) ≤ 5 * R * (4 * Real.log (2 * R)) := by
    rw [mg, show ((4 * R + 1 : ℕ) : ℝ) = 4 * R + 1 by push_cast; ring]
    exact mul_le_mul (by linarith) h₁ (Real.log_nonneg (by linarith)) (by positivity)
  push_cast
  nlinarith

end PointEvalBound

open PointEvalBound in
theorem pointEvalBound (hStep : StepLower) (hVol : EvalVolume) (hSum : HeightAsSum) : PointEvalBound := by
  intro A k E p 𝔓 hc hp hd
  have int := intLab_fib E hp
  have fin := fin_fib E hp
  have lgGam := sum_length_gamma_sub_eq_norm_fibre_sq_sub E hp
  have gam := A.dg.nonpos _ (word_gam E 0)
  set y := E.fib ((p.1 : A.F), (p.2 : A.F))
  set L := ∑ v, (E.R v - (E.z v).mean) * ∑ ℓ ∈ 𝔓 v, padicValInt ℓ (nodeValue E v p) * Real.log ℓ
  set b := fun j : ℕ => ∑ v, ∑ ℓ ∈ 𝔓 v, Real.log ℓ * A.B.bAt ℓ (y.step ((E.RR : ℝ) - j))
    ((A.pl ℓ).nu ((padicValInt ℓ (nodeValue E v p) : ℝ≥0) • E.z v)) with hb
  have steps : ∑ j ∈ Finset.range (2 * E.RR), ((A.dg.deg (E.Gam (j + 1)) - A.dg.deg (E.Gam j)) +
      ht p * (FiniteLengthSystem.lg (E.Gam j) - j * FiniteLengthSystem.lg (y.step ((E.RR : ℝ) - j))) + FiniteLengthSystem.lg (y.step ((E.RR : ℝ) - j)) * L -
      5 * mg (4 * E.RR + 1)) ≤ ∑ j ∈ Finset.range (2 * E.RR), (b j + A.deg (y.step ((E.RR : ℝ) - j))) :=
    Finset.sum_le_sum fun j hj => by
      have hj := Finset.mem_range.1 hj
      linarith [hStep A E p 𝔓 j hc hp hd, hVol A E p j hc hp hj,
        margin_mono₂ (show 2 * j + 1 ≤ 4 * E.RR + 1 by omega)]
  have gains : ∑ j ∈ Finset.range (2 * E.RR), b j = ∑ v, ∑ ℓ ∈ 𝔓 v, Real.log ℓ * (A.pl ℓ).b y
      ((A.pl ℓ).nu ((padicValInt ℓ (nodeValue E v p) : ℝ≥0) • E.z v)) := by
    rw [hb, Finset.sum_comm]
    refine Finset.sum_congr rfl fun v _ => Finset.sum_comm.trans (Finset.sum_congr rfl fun ℓ _ => ?_)
    rw [b_eq_sum ℓ int ((A.pl ℓ).nu_ray_laws _ 0).2.1, ← Finset.mul_sum,
      sum_Ioc_eq_sum_range _ fun a => A.B.bAt ℓ (y.step a) _]
  have height : ∑ j ∈ Finset.range (2 * E.RR), A.deg (y.step ((E.RR : ℝ) - j)) = -A.D y := by
    rw [hSum A y E.RR fin int, neg_neg, sum_Ioc_eq_sum_range _ fun a => A.deg (y.step a)]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib _ fun _ => 5 * mg _, ← Finset.mul_sum,
    ← Finset.sum_mul] at steps
  rw [Finset.sum_range_sub fun j => A.dg.deg (E.Gam j), lgGam, sum_length_step_eq_add_mean int, gains, height, Finset.sum_const,
    Finset.card_range, nsmul_eq_mul] at steps
  linarith [margin_le E.RR]

end AbcNumberFields.DegreeFree.Laws.CurveB
