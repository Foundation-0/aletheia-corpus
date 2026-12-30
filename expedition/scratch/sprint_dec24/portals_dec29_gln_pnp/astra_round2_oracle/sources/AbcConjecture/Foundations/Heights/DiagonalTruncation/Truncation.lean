module

public import AbcConjecture.Foundations.Heights.Transfer.TameClasses
import AbcConjecture.Foundations.Heights.TameOperations.RoundingAndShifts
import AbcConjecture.Foundations.Heights.TameOperations.Scale
import AbcConjecture.Foundations.Preliminaries.Filtrations.StepwiseInequalities

@[expose] public section

open Filter Topology Asymptotics
open scoped NNReal
noncomputable section

namespace AbcFoundations.Heights.ClipDiagonal
open TameOperations
variable {R : Regime} {S : Setup R} {x x' : S.SetupConeUltralimit} {y y' : ℕ → S.A.M.F}

theorem rep_of_near (h : S.Rep y x) (fin : ∀ i, S.A.Fin' (y' i)) {ρ : ℕ → ℕ} (lab : ∀ i, HarderNarasimhan.IsIntegerLabel (y' i) (ρ i))
    (hρ : (fun i => (ρ i : ℝ)) =O[(R.U : Filter ℕ)] fun i => R.J i ^ (1 / 10 : ℝ))
    (near : Tendsto (fun i => dist (y i) (y' i) / S.lam i) (R.U : Filter ℕ) (𝓝 0)) {c : ℝ}
    (height : ∀ ε > 0, ∀ᶠ i in (R.U : Filter ℕ), S.d.D (y' i) / ((S.lam i : ℝ) ^ 2 * R.J i) ≤ c + ε) :
    S.Rep y' x ∧ S.ht y' ≤ c := by
  have diff : (fun i => (y i).mean - (y' i).mean) =O[(R.U : Filter ℕ)] fun i => dist (y i) (y' i) :=
    .of_bound' (.of_forall fun i => (Fil.abs_mean_sub_le (mass_one S.A) _ _).trans (le_abs_self _))
  have mean : (fun i => (y' i).mean) =o[(R.U : Filter ℕ)] fun i => (S.lam i : ℝ) := by
    simpa using h.1.mean.sub (diff.trans_isLittleO (isLittleO_lam S near))
  have bound : (fun i => S.d.D (y' i)) =O[(R.U : Filter ℕ)] fun i => (S.lam i : ℝ) ^ 2 * R.J i := by
    refine .of_bound (c + 1) ?_
    filter_upwards [height 1 one_pos, scale_pos S] with i hi pos
    rwa [Real.norm_of_nonneg (S.d.D_nonneg (fin i)), Real.norm_of_nonneg pos.le, ← div_le_iff₀ pos]
  have adm : S.Adm y' := ⟨fin, ⟨ρ, lab, hρ⟩, mean, bound⟩
  exact ⟨h.of_near adm near,
    le_of_forall_pos_le_add fun ε hε => le_of_tendsto (Setup.Adm.tendsto_ht adm).1 (height ε hε)⟩

theorem eq_of_rep (h : S.Rep y x) (h' : S.Rep y x') : x = x' :=
  eq_of_dist_eq_zero (tendsto_nhds_unique (h.tendsto_dist h') (by simpa only [dist_self, zero_div] using
    tendsto_const_nhds))

theorem tendsto_tail (h : S.Rep y x) {n : ℕ → ℕ}
    (approx : ∀ ε > 0, ∃ a, ∃ x' ∈ S.Bdd a, dist x x' < ε ∧
      ∀ᶠ i in (R.U : Filter ℕ), ⌈(a : ℝ) * S.lam i⌉₊ ≤ n i) :
    Tendsto (fun i => dist (y i) ((y i).clip (n i)) / S.lam i) (R.U : Filter ℕ) (𝓝 0) := by
  refine tendsto_order.2 ⟨fun ε hε => .of_forall fun i => hε.trans_le (by positivity), fun ε hε => ?_⟩
  obtain ⟨a, x', ⟨b, rep, lab⟩, close, range⟩ := approx (ε / 2) (half_pos hε)
  filter_upwards [lab, range, (h.tendsto_dist rep).eventually_lt_const close] with i hb hn hi
  have tail := Fil.dist_clip_le_two_mul_of_within (x := y i) (R := n i) (hb.of_le hn).within
  have := div_le_div_of_nonneg_right tail (Nat.cast_nonneg (S.lam i))
  rw [mul_div_assoc] at this
  linarith

theorem exists_rep_clip (h : S.Rep y x) {n : ℕ → ℕ}
    (hn : (fun i => (n i : ℝ)) =O[(R.U : Filter ℕ)] fun i => R.J i ^ (1 / 10 : ℝ))
    (approx : ∀ ε > 0, ∃ a, ∃ x' ∈ S.Bdd a, dist x x' < ε ∧
      ∀ᶠ i in (R.U : Filter ℕ), ⌈(a : ℝ) * S.lam i⌉₊ ≤ n i) :
    ∃ y', S.Rep y' x ∧ S.ht y' ≤ S.ht y ∧ ∀ i, HarderNarasimhan.IsIntegerLabel (y' i) (n i) := by
  obtain ⟨ρ, lab, -⟩ := h.1.range
  have lab' := fun i => isIntegerLabel_clip (lab i) (n i)
  have main := rep_of_near h (fun i => (h.1.fin i).clip (n i)) lab' hn (tendsto_tail h approx) (c := S.ht y)
    fun ε hε => by
      filter_upwards [(Setup.Adm.tendsto_ht h.1).1.eventually_le_const (lt_add_of_pos_right _ hε), scale_pos S]
        with i hi pos
      exact (div_le_div_of_nonneg_right (S.d.D_clip_le (h.1.fin i) _) pos.le).trans hi
  exact ⟨_, main.1, main.2, lab'⟩

variable (S) in
theorem lam_sq_isBigO_range :
    (fun i => ((S.lam i ^ 2 : ℕ) : ℝ)) =O[(R.U : Filter ℕ)] fun i => R.J i ^ (1 / 10 : ℝ) := by
  refine .of_bound' ?_
  filter_upwards [R.hU S.lam_le, one_le_J R] with i hi hJ
  have square : R.J i ^ (1 / 10 : ℝ) = (R.J i ^ (1 / 20 : ℝ)) ^ 2 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]
    norm_num
  rw [Real.norm_natCast, square, Nat.cast_pow]
  exact (pow_le_pow_left₀ (Nat.cast_nonneg _) hi 2).trans (le_abs_self _)

theorem exists_rep_clip_sq (hx : x ∈ S.Tame) (h : S.Rep y x) :
    ∃ y', S.Rep y' x ∧ S.ht y' ≤ S.ht y ∧ ∀ i, HarderNarasimhan.IsIntegerLabel (y' i) (S.lam i ^ 2) := by
  refine exists_rep_clip h (lam_sq_isBigO_range S) fun ε hε => ?_
  obtain ⟨x', hx', close⟩ := Metric.mem_closure_iff.1 hx.2 ε hε
  obtain ⟨a, ha⟩ := Set.mem_iUnion.1 hx'
  refine ⟨a, x', ha, close, ((lam_top S).eventually_ge_atTop a).mono fun i hi => Nat.ceil_le.2 ?_⟩
  rw [Nat.cast_pow, sq]
  exact mul_le_mul_of_nonneg_right hi (Nat.cast_nonneg _)

theorem exists_rep_of_approx (h : S.Rep y x) {c : ℝ}
    (approx : ∀ ε > 0, ∃ x' ∈ S.Tame, ∃ y', S.Rep y' x' ∧ dist x x' < ε ∧ S.ht y' < c + ε) :
    ∃ y', S.Rep y' x ∧ S.ht y' ≤ c := by
  have step : ∀ k : ℕ, ∃ w : ℕ → S.A.M.F, (∀ i, S.A.Fin' (w i) ∧ HarderNarasimhan.IsIntegerLabel (w i) (S.lam i ^ 2)) ∧
      ∀ᶠ i in (R.U : Filter ℕ), dist (y i) (w i) / S.lam i < 1 / ((k : ℝ) + 1) ∧
        S.d.D (w i) / ((S.lam i : ℝ) ^ 2 * R.J i) < c + 1 / ((k : ℝ) + 1) := fun k => by
    obtain ⟨x', tame, y', rep, close, low⟩ := approx _ (Nat.one_div_pos_of_nat (n := k))
    obtain ⟨w, rep', le, lab⟩ := exists_rep_clip_sq tame rep
    exact ⟨w, fun i => ⟨rep'.1.fin i, lab i⟩, ((h.tendsto_dist rep').eventually_lt_const close).and
      ((Setup.Adm.tendsto_ht rep'.1).1.eventually_lt_const (le.trans_lt low))⟩
  choose w good small using step
  obtain ⟨m, hm, diag⟩ := exists_diag R.U R.hU _ small
  have vanish : Tendsto (fun i => 1 / ((m i : ℝ) + 1)) (R.U : Filter ℕ) (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat.comp hm
  refine ⟨fun i => w (m i) i, rep_of_near h (fun i => (good _ i).1) (fun i => (good _ i).2) (lam_sq_isBigO_range S)
    (squeeze_zero' (.of_forall fun i => by positivity) (diag.mono fun i hi => (hi _ le_rfl).1.le) vanish)
    fun ε hε => ?_⟩
  filter_upwards [diag, vanish.eventually_le_const hε] with i hi small
  linarith [(hi _ le_rfl).2]

variable (S) in
theorem lipschitz_ultralimitClip (a : ℝ≥0) : LipschitzWith 1 (S.ultralimitClip a) :=
  (MetricUltralimit₂.exists_map _ 1 (S.lipschitz_clip_center a) (S.clip_center_zero_bounded a)).choose_spec.1

theorem ultralimitClip_eq_self {a : ℝ≥0} (h : S.Rep y x)
    (keep : ∀ᶠ i in (R.U : Filter ℕ), (y i).clip (a * S.lam i) = y i) : S.ultralimitClip a x = x := by
  obtain ⟨y', rep, -, close, -⟩ := h.clip a
  refine eq_of_rep rep (h.of_near rep.1 ?_)
  have bound := h.tendsto_nrm.2.2.add (tendsto_div_lam S (f := fun _ => 3) (.of_forall fun _ => le_rfl))
  rw [add_zero] at bound
  refine squeeze_zero' (.of_forall fun i => by positivity) (keep.mono fun i hi => ?_) bound
  have := close i
  rw [hi] at this
  rw [← add_div]
  exact div_le_div_of_nonneg_right ((dist_triangle_right _ _ (y i).ctr).trans (by linarith)) (Nat.cast_nonneg _)

theorem ultralimitClip_eq_of_bounded {a a' : ℝ≥0} (h : x ∈ S.Bdd a) (ha : a + 1 ≤ a') : S.ultralimitClip a' x = x := by
  obtain ⟨y, rep, lab⟩ := h
  refine ultralimitClip_eq_self rep ?_
  filter_upwards [lab, one_le_lam S] with i hi h₁
  refine Fil.Within.clip_eq_self (hi.within.mono ?_)
  have h₂ := Nat.ceil_lt_add_one (show 0 ≤ (a : ℝ) * S.lam i by positivity)
  have h₃ := mul_le_mul_of_nonneg_right (NNReal.coe_le_coe.2 ha) (Nat.cast_nonneg (S.lam i))
  push_cast at h₃ ⊢
  linarith

end AbcFoundations.Heights.ClipDiagonal
