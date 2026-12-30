module

public import AbcConjecture.Foundations.Places.Real.Limits.SlimSequences
public import AbcConjecture.Foundations.Preliminaries.Filtrations.Centering
public import AbcConjecture.Foundations.Preliminaries.Filtrations.AntitoneFamilies
public import AbcConjecture.Foundations.HarderNarasimhan.DirectSum

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section

namespace AbcFoundations.Heights.TameOperations
open HCone

section Lattice
variable {L : Type*} [RkLat L]

private theorem clip_le_clip_addConst (x : Fil L) {a b : ℝ≥0} {δ : ℝ} (h₁ : a - b ≤ δ) (h₂ : b - a ≤ δ) :
    x.clip a ≤ (x.clip b).addConst δ := fun c => by
  rw [Fil.addConst_step, Fil.step_clip_eq_ite, Fil.step_clip_eq_ite]
  by_cases low : c - δ ≤ -b
  · rw [ite_eq_left low]; exact le_top
  rw [ite_eq_right low, ite_eq_right (show ¬c ≤ -a by linarith)]
  by_cases high : c ≤ a
  · rw [ite_eq_left high, ite_eq_left (by linarith)]
    exact x.anti (by linarith)
  · rw [ite_eq_right high]; exact bot_le

theorem dist_clip_clip_le_abs_sub (hm : mass L = 1) (x : Fil L) (a b : ℝ≥0) : dist (x.clip a) (x.clip b) ≤ |(a : ℝ) - b| := by
  have h₁ := le_abs_self ((a : ℝ) - b)
  have h₂ : (b : ℝ) - a ≤ |(a : ℝ) - b| := abs_sub_comm (b : ℝ) a ▸ le_abs_self _
  simpa [hm] using Fil.dist_le_of_le (abs_nonneg _) (clip_le_clip_addConst x h₁ h₂) (clip_le_clip_addConst x h₂ h₁)

theorem clip_zero (a : ℝ≥0) : (0 : Fil L).clip a = 0 := (Fil.within_zero.mono a.coe_nonneg).clip_eq_self

theorem dist_center_self (hm : mass L = 1) (x : Fil L) : dist x x.ctr = |x.mean| := by
  rw [dist_comm, Fil.ctr, Fil.dist_addConst_self hm, abs_neg]

theorem abs_mean_le_of_within (hm : mass L = 1) {x : Fil L} {r : ℝ} (h : x.Within r) (hr : 0 ≤ r) :
    |x.mean| ≤ r := by
  have := Fil.abs_mean_sub_le hm x 0
  rw [Fil.mean_zero, sub_zero] at this
  exact this.trans (h.nrm_le hr hm.le)
end Lattice

section Labels
variable {K : Type} [Field K] {M : FiniteLengthSystem.{0} K} {y : M.F} {ρ : ℕ}

theorem isIntegerLabel_clip (h : HarderNarasimhan.IsIntegerLabel y ρ) (n : ℕ) : HarderNarasimhan.IsIntegerLabel (y.clip n) n := by
  refine .of_within (fun a => ?_) (Fil.within_clip_self y n)
  have low : ((⌈a⌉ : ℤ) : ℝ) ≤ -n ↔ a ≤ -n := by exact_mod_cast Int.ceil_le (z := -n)
  have high : ((⌈a⌉ : ℤ) : ℝ) ≤ n ↔ a ≤ n := by exact_mod_cast Int.ceil_le (z := n)
  simp only [Fil.step_clip_eq_ite, NNReal.coe_natCast, low, high, ← h.1 a]

theorem clip_eq_self_of_isIntegerLabel (h : HarderNarasimhan.IsIntegerLabel y ρ) : y.clip ρ = y := Fil.Within.clip_eq_self h.within

theorem intLab_round {r : ℝ} (h : y.Within r) {θ : ℝ} (hθ : θ ∈ Set.Ico (0 : ℝ) 1) :
    HarderNarasimhan.IsIntegerLabel ((y.round 1 θ one_pos).addConst (-θ)) (⌈r⌉₊ + 1) := by
  have step : ∀ a, ((y.round 1 θ one_pos).addConst (-θ)).step a = y.step (θ + ⌈a⌉) := fun a => by simp
  have hr := Nat.le_ceil r
  refine ⟨fun a => by rw [step, step, Int.ceil_intCast], ?_, ?_⟩
  · rw [step, Int.ceil_neg, Int.floor_natCast]
    refine h.low _ ?_
    push_cast
    linarith [hθ.2]
  · rw [step, Int.ceil_add_one, Int.ceil_natCast]
    refine h.high _ ?_
    push_cast
    linarith [hθ.1]

theorem intLab_mv {A : LeveledPartitionPartyModel K} {y : A.M.F} (h : HarderNarasimhan.IsIntegerLabel y ρ) (g : GG Name) : HarderNarasimhan.IsIntegerLabel (A.mv g y) ρ :=
  ⟨fun a => congrArg ((A.act.hom g).app Unit) (h.1 a), (congrArg _ h.2.1).trans (PP.Hom.app_top _),
    (congrArg _ h.2.2).trans (PP.Hom.app_bot _)⟩
end Labels

section Heights
variable {A : Arith} (d : Degree A) {y z : A.M.F}

theorem mass_one (A : Arith) : mass (A.M.Sub Unit) = 1 := A.mass

theorem D_addConst (y : A.M.F) (c : ℝ) : d.D (y.addConst c) = d.D y := by
  simpa using d.D_smul 1 c y

theorem exists_smul (fy : A.Fin' y) (t : ℝ≥0) : ∃ y', A.Fin' y' ∧ d.D y' ≤ t * d.D y ∧ dist y' (t • y) ≤ 2 ∧
    ∀ ρ, HarderNarasimhan.IsIntegerLabel y ρ → HarderNarasimhan.IsIntegerLabel y' (⌈(t : ℝ) * ρ⌉₊ + 1) := by
  obtain ⟨θ, hθ, hD⟩ := d.exists_round (fy.smul t) one_pos
  refine ⟨((t • y).round 1 θ one_pos).addConst (-θ), ((fy.smul t).round θ one_pos).addConst _, ?_, ?_,
    fun ρ h => intLab_round (h.within.smul t) hθ⟩
  · rw [D_addConst, ← d.D_smul t 0 y, Fil.addConst_zero]
    exact hD
  · have shift := Fil.dist_addConst_self (mass_one A) ((t • y).round 1 θ one_pos) (-θ)
    have round := Fil.dist_round (θ := θ) one_pos (t • y)
    rw [mass_one, Real.sqrt_one, dist_comm] at round
    rw [abs_neg, abs_of_nonneg hθ.1] at shift
    linarith [dist_triangle (((t • y).round 1 θ one_pos).addConst (-θ)) ((t • y).round 1 θ one_pos) (t • y), hθ.2]

theorem exists_isIntegerLabel_near_clip {ρ : ℕ} (fy : A.Fin' y) (hy : HarderNarasimhan.IsIntegerLabel y ρ) (a : ℝ≥0) : ∃ y', A.Fin' y' ∧ d.D y' ≤ d.D y ∧
    dist y' (y.clip a).ctr ≤ 2 ∧ HarderNarasimhan.IsIntegerLabel y' ⌈2 * (a : ℝ)⌉₊ := by
  have hm := mass_one A
  set n := ⌊(a : ℝ)⌋₊
  have hn : (n : ℝ) ≤ a := Nat.floor_le a.coe_nonneg
  have hn' : (a : ℝ) < n + 1 := Nat.lt_floor_add_one _
  set m := (y.clip n).mean
  have mean : |m| ≤ n := abs_mean_le_of_within hm (Fil.within_clip_self y n) (Nat.cast_nonneg n)
  have q₁ : -(n : ℤ) ≤ ⌈-m⌉ := by
    have := Int.le_ceil (-m)
    exact_mod_cast (show -(n : ℝ) ≤ ⌈-m⌉ by linarith [(abs_le.1 mean).2])
  have q₂ : ⌈-m⌉ ≤ n := Int.ceil_le.2 (by push_cast; linarith [(abs_le.1 mean).1])
  refine ⟨(y.clip n).addConst (⌈-m⌉ : ℤ), (fy.clip n).addConst _, ?_, ?_,
    ((isIntegerLabel_clip hy n).addConst _).of_le ?_⟩
  · rw [D_addConst]
    exact d.D_clip_le fy n
  · have shift : dist ((y.clip n).addConst (⌈-m⌉ : ℤ)) (y.clip n).ctr ≤ 1 := by
      have e : (y.clip n).addConst (⌈-m⌉ : ℤ) = (y.clip n).ctr.addConst (⌈-m⌉ + m) := by
        rw [Fil.ctr, Fil.addConst_addConst]; congr 1; ring
      rw [e, Fil.dist_addConst_self hm, abs_le]
      constructor <;> linarith [Int.le_ceil (-m), Int.ceil_lt_add_one (-m)]
    have level : dist (y.clip n).ctr (y.clip a).ctr ≤ 1 := by
      refine (Fil.dist_centered_le₂ hm _ _).trans ((dist_clip_clip_le_abs_sub hm y n a).trans ?_)
      rw [NNReal.coe_natCast, abs_le]
      constructor <;> linarith
    linarith [dist_triangle ((y.clip n).addConst (⌈-m⌉ : ℤ)) (y.clip n).ctr (y.clip a).ctr]
  · have : n + n ≤ ⌈2 * (a : ℝ)⌉₊ := by
      exact_mod_cast (show (n : ℝ) + n ≤ ⌈2 * (a : ℝ)⌉₊ by linarith [Nat.le_ceil (2 * (a : ℝ))])
    omega

theorem D_box_le {C : ℝ} (hC : 0 ≤ C) (box : d.BoxLaw C) {r : ℕ} (hr : 1 ≤ r) (fy : A.Fin' y) (fz : A.Fin' z)
    (hy : HarderNarasimhan.IsIntegerLabel y r) (hz : HarderNarasimhan.IsIntegerLabel z r) : d.D (y ⊞₂ z) ≤ d.D y + d.D z + 2 * C * (r : ℝ) ^ 2 := by
  have hr' : (1 : ℝ) ≤ r := by exact_mod_cast hr
  have main := d.Dnu_box (Arith.Twist.triv A) box one_pos hr' fy fz (mesh_iff_intLab.2 hy) (mesh_iff_intLab.2 hz)
  simp only [d.Dnu_triv, div_one] at main
  have log : Real.log (2 * r) ≤ 2 * r := (Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith)
  have := mul_le_mul_of_nonneg_left log (mul_nonneg hC (by linarith : (0 : ℝ) ≤ r))
  linarith
end Heights

end AbcFoundations.Heights.TameOperations
