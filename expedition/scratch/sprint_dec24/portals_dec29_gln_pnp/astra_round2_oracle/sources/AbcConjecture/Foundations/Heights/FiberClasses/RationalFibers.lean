module

public import AbcConjecture.Foundations.Heights.Transfer.Reduction
public import AbcConjecture.Foundations.Heights.FiberClasses.Reduction
import AbcConjecture.Foundations.Heights.TameOperations.Scale
import AbcConjecture.Foundations.Places.Real.Limits.SlimSequences

@[expose] public section

open Filter Topology Asymptotics
open scoped NNReal BigOperators
noncomputable section

namespace AbcFoundations.Heights.FiberClasses
open TameOperations
variable {R : Regime} (S : Setup R) {k : ℕ}

structure Labels (E : ℕ → Arith.IntegerNodeData S.A k) (N : Fin k → ℤ) (H : ℕ) (c : ℝ≥0) : Prop where
  gz : ∀ i v, (E i).gz v = node (N v)
  adm : ∀ v, S.Adm fun i => (E i).z v
  range : ∀ᶠ i in (R.U : Filter ℕ), ((E i).RR : ℝ) ≤ c * S.lam i
  H_eq : ∀ i, (E i).H = H

theorem ceil_le (a : ℝ≥0) :
    ∀ᶠ i in (R.U : Filter ℕ), ((⌈(a : ℝ) * S.lam i⌉₊ : ℕ) : ℝ) ≤ (a + 1) * S.lam i := by
  filter_upwards [one_le_lam S] with i hl
  linarith [Nat.ceil_lt_add_one (show 0 ≤ (a : ℝ) * S.lam i by positivity)]

theorem lam_isBigO_J : (fun i => (S.lam i : ℝ)) =O[(R.U : Filter ℕ)] R.J := by
  refine .of_bound' ?_
  filter_upwards [R.hU S.lam_le, one_le_J R] with i hi hJ
  rw [Real.norm_natCast]
  exact hi.trans ((Real.rpow_le_self_of_one_le hJ (by norm_num)).trans (le_abs_self _))

theorem scale_isLittleO : (fun i => S.lam i * ((S.lam i : ℝ) ^ 2 * R.J i)) =o[(R.U : Filter ℕ)] fun i => R.J i ^ 4 := by
  have sq : (fun i => (S.lam i : ℝ) ^ 2) =O[(R.U : Filter ℕ)] R.J := by
    refine .of_bound' ?_
    filter_upwards [R.hU S.lam_le, one_le_J R] with i hi hJ
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    refine (pow_le_pow_left₀ (Nat.cast_nonneg _) hi 2).trans (le_trans ?_ (le_abs_self _))
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]
    exact Real.rpow_le_self_of_one_le hJ (by norm_num)
  have cube := (isLittleO_pow_pow_atTop_of_lt (by norm_num : 3 < 4)).comp_tendsto (Regime.tendsto_J (R := R))
  exact ((lam_isBigO_J S).mul (sq.mul (isBigO_refl R.J _))).trans_isLittleO
    (cube.congr_left fun i => by simp only [Function.comp]; ring)

theorem ht_isBigO {s₁ s₂ : IntegerSeq} (h₁ : R.Exp s₁) (h₂ : R.Exp s₂) :
    (fun i => ht (s₁ i, s₂ i)) =O[(R.U : Filter ℕ)] R.J := by
  obtain ⟨C₁, h₁⟩ := h₁
  obtain ⟨C₂, h₂⟩ := h₂
  refine .of_bound (max (max C₁ C₂) 0) ?_
  filter_upwards [h₁, h₂, one_le_J R] with i h₁ h₂ hJ
  have pos : 0 ≤ R.J i := by linarith
  rw [ht, Real.norm_of_nonneg (Real.log_natCast_nonneg _), Real.norm_of_nonneg pos]
  have exp : ∀ {x : ℤ} {C : ℝ}, (|x| : ℝ) ≤ Real.exp (C * R.J i) → C ≤ max C₁ C₂ →
      (x.natAbs : ℝ) ≤ Real.exp (max (max C₁ C₂) 0 * R.J i) := fun hx hC => by
    rw [Nat.cast_natAbs, Int.cast_abs]
    exact hx.trans (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right (hC.trans (le_max_left _ _)) pos))
  rcases Nat.eq_zero_or_pos (max (s₁ i).natAbs (s₂ i).natAbs) with zero | positive
  · rw [zero, Nat.cast_zero, Real.log_zero]
    positivity
  · rw [Real.log_le_iff_le_exp (Nat.cast_pos.2 positive), Nat.cast_max]
    exact max_le (exp h₁ (le_max_left _ _)) (exp h₂ (le_max_right _ _))

variable {S} {E : ℕ → Arith.IntegerNodeData S.A k} {N : Fin k → ℤ} {H : ℕ} {c : ℝ≥0} {s₁ s₂ : IntegerSeq}

namespace Labels

theorem RR_isBigO_lam (h : Labels S E N H c) :
    (fun i => ((E i).RR : ℝ)) =O[(R.U : Filter ℕ)] fun i => (S.lam i : ℝ) :=
  .of_bound c (h.range.mono fun i hi => by rwa [Real.norm_natCast, Real.norm_natCast])

theorem height_isBigO (h : Labels S E N H c) (C : ℝ) : (fun i => ∑ v, S.d.D ((E i).z v) +
    C * (E i).RR ^ 2 * Real.log (2 * (E i).H * (E i).RR)) =O[(R.U : Filter ℕ)] fun i => (S.lam i : ℝ) ^ 2 * R.J i := by
  have log : (fun i => Real.log (2 * (E i).H * (E i).RR)) =O[(R.U : Filter ℕ)] R.J := by
    refine IsBigO.trans (.of_bound' (.of_forall fun i => ?_))
      ((h.RR_isBigO_lam.trans (lam_isBigO_J S)).const_mul_left (2 * H))
    have nonneg : 0 ≤ Real.log (2 * H * (E i).RR) := by exact_mod_cast Real.log_natCast_nonneg (2 * H * (E i).RR)
    rw [h.H_eq, Real.norm_of_nonneg nonneg]
    exact (Real.log_le_self (by positivity)).trans (le_abs_self _)
  exact (IsBigO.fun_sum fun v _ => (h.adm v).height).add (((h.RR_isBigO_lam.pow 2).const_mul_left C).mul log)

theorem off (h : Labels S E N H c) {i : ℕ} (h₂ : s₂ i ≠ 0) (h₁ : ∀ v, s₁ i ≠ N v * s₂ i) :
    (E i).Off (qq (s₁ i, s₂ i)) :=
  ⟨fun e => Int.cast_ne_zero.2 h₂ (congrArg Prod.snd e), fun v =>
    (lin_node _ (h.gz i v ▸ (E i).cast v) _ _).trans_ne (Int.cast_ne_zero.2 (sub_ne_zero.2 (h₁ v)))⟩

theorem exists_class (h : Labels S E N H c) (h₁ : R.Exp s₁) (h₂ : R.Exp s₂)
    (hs : ∀ᶠ i in (R.U : Filter ℕ), s₂ i ≠ 0 ∧ IsCoprime (s₁ i) (s₂ i) ∧ ∀ v, s₁ i ≠ N v * s₂ i) :
    ∃ (x : S.X) (y : ℕ → S.A.M.F), S.Rep y x.1 ∧
      ∀ᶠ i in (R.U : Filter ℕ), y i = (E i).fib (qq (s₁ i, s₂ i)) ∧ HarderNarasimhan.IsIntegerLabel (y i) (E i).RR := by
  have off : ∀ᶠ i in (R.U : Filter ℕ), (E i).Off (qq (s₁ i, s₂ i)) := hs.mono fun i hi => h.off hi.1 hi.2.2
  have fin := fun i => Arith.fin_fib (E i).toData (E i).fin (qq (s₁ i, s₂ i))
  have mean : (fun i => ((E i).fib (qq (s₁ i, s₂ i))).mean) =o[(R.U : Filter ℕ)] fun i => (S.lam i : ℝ) :=
    (IsLittleO.fun_sum (s := Finset.univ) fun v _ => (h.adm v).mean).congr'
      (off.mono fun i hi => by simp only [← (E i).hnCurve_fiber_of_off hi, (E i).mean_fib hi.1]) .rfl
  have height : (fun i => S.d.D ((E i).fib (qq (s₁ i, s₂ i)))) =O[(R.U : Filter ℕ)]
      fun i => (S.lam i : ℝ) ^ 2 * R.J i := by
    refine IsBigO.trans (.of_bound' ?_)
      ((h.height_isBigO S.c₀).add ((h.RR_isBigO_lam.pow 2).mul (ht_isBigO h₁ h₂)))
    filter_upwards [hs, off] with i hi hoff
    rw [Real.norm_of_nonneg (S.d.D_nonneg (fin i))]
    exact ((S.hA.fiberHeight (E i) _ hi.2.1 hoff).trans_eq (add_right_comm _ _ _)).trans (le_abs_self _)
  obtain ⟨y, adm, lab, same⟩ := Setup.adm_of_eventually _ (fun i => (E i).RR)
    (off.mono fun i hi => ⟨fin i, (E i).hnCurve_fiber_of_off hi ▸ (E i).intLab_fib hi.1⟩)
    (h.RR_isBigO_lam.trans (lam_isBigO_range S)) mean height
  obtain ⟨x, rep⟩ := adm.exists_rep
    ⟨c, h.range.mono fun i hi => ((lab i).within.nrm_le (Nat.cast_nonneg _) S.A.mass.le).trans hi⟩
  have bdd : x ∈ S.Bdd c :=
    ⟨y, rep, h.range.mono fun i hi => (lab i).mono (Nat.cast_le.1 (hi.trans (Nat.le_ceil _)))⟩
  exact ⟨⟨x, Setup.Bdd.tame bdd⟩, y, rep, same.mono fun i hi => ⟨hi, lab i⟩⟩
end Labels

abbrev slope (s₁ s₂ : IntegerSeq) (p : ℕ × Nat.Primes) : ZMod p.2 := (s₁ p.1 : ZMod p.2) / (s₂ p.1 : ZMod p.2)

abbrev strong (N : Fin k → ℤ) (u : Fin k → S.ResidueFiltrationFamily) (s₁ s₂ : IntegerSeq) : S.ResidueFiltrationFamily := fun p =>
  hS (K := AlgebraicClosure (ZMod p.2)) p.2 (fun v => ptK (N v : ZMod p.2)) (fun v => u v p) (ptK (slope s₁ s₂ p))

theorem cast_ne_zero {u : IntegerSeq} (hu : R.Exp u) (h0 : ∀ᶠ i in (R.U : Filter ℕ), u i ≠ 0) :
    ∀ᶠ p in R.mostP, (u p.1 : ZMod p.2) ≠ 0 :=
  (R.mostPrimes_not_dvd u hu h0).mono fun _ hp e => hp ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 e)

theorem nodes_injective (R : Regime) (hN : Function.Injective N) :
    ∀ᶠ p in R.mostP, Function.Injective fun v => (N v : ZMod p.2) := by
  have apart : ∀ v w, ∀ᶠ p in R.mostP, v ≠ w → ((N v - N w : ℤ) : ZMod p.2) ≠ 0 := fun v w => by
    by_cases e : v = w
    · exact .of_forall fun _ h => absurd e h
    · exact (cast_ne_zero (Regime.exp_const _) (.of_forall fun _ => sub_ne_zero.2 (hN.ne e))).mono fun _ h _ => h
  filter_upwards [eventually_all.2 fun v => eventually_all.2 (apart v)] with p hp v w e
  by_contra hne
  exact hp v w hne (by rw [Int.cast_sub, sub_eq_zero]; exact e)

theorem Labels.red (h : Labels S E N H c) (hN : Function.Injective N) (h₁ : R.Exp s₁) (h₂ : R.Exp s₂)
    (hs : ∀ᶠ i in (R.U : Filter ℕ), s₂ i ≠ 0 ∧ ∀ v, s₁ i ≠ N v * s₂ i) {x : S.X} {y} (rep : S.Rep y x.1)
    (same : ∀ᶠ i in (R.U : Filter ℕ), y i = (E i).fib (qq (s₁ i, s₂ i))) :
    S.Red x (strong N (fun v p => S.A.reduceFiltration p.2 ((E p.1).z v)) s₁ s₂) := by
  choose exc nonneg sum gap using fun i => S.hA.goodReduction (E i)
  have total := ((h.RR_isBigO_lam.const_mul_left 2).mul (h.height_isBigO S.c₀)).trans_isLittleO (scale_isLittleO S)
  have small := R.mostPrimes_le_of_sum_le exc (.of_forall nonneg) (total.eventuallyLE.mono fun i hi s =>
    (sum i s).trans ((le_abs_self _).trans (hi.trans_eq (Real.norm_of_nonneg (by positivity)))))
  have off : ∀ v, ∀ᶠ p in R.mostP, ((s₁ p.1 - N v * s₂ p.1 : ℤ) : ZMod p.2) ≠ 0 := fun v =>
    (cast_ne_zero (h₁.add ((Regime.exp_const (N v)).mul h₂).neg)
      (hs.mono fun i hi => by simpa [← sub_eq_add_neg, sub_eq_zero] using hi.2 v)).mono
      fun p hp => by simpa [sub_eq_add_neg] using hp
  have linear : (fun i => 4 * ((E i).RR : ℝ)) =o[(R.U : Filter ℕ)] fun i => (S.lam i : ℝ) ^ 2 :=
    (h.RR_isBigO_lam.const_mul_left 4).trans_isLittleO
      ((isLittleO_pow_pow_atTop_of_lt one_lt_two).comp_tendsto (lam_top S) |>.congr_left fun i => pow_one _)
  refine (Setup.red_rep rep).congr (IsLittleO.of_pow (n := 2) (IsBigO.trans_isLittleO (.of_bound' ?_)
    (linear.comp_tendsto R.tendsto_fst_mostPrimes)) two_ne_zero)
  filter_upwards [small, eventually_all.2 off, nodes_injective R hN, cast_ne_zero h₂ (hs.mono fun _ hi => hi.1),
    R.tendsto_fst_mostPrimes.eventually same, R.tendsto_fst_mostPrimes.eventually (one_le_J R)] with p small off inj unit same hJ
  have near := dist_red_fib (E p.1) (h.gz p.1) p.2 (fun E' red => (gap p.1 p.2 E' red).2 (s₁ p.1, s₂ p.1)) inj unit off
  have le_one : exc p.1 p.2 ≤ 1 := small.trans ((div_le_one (by positivity)).2 (one_le_pow₀ hJ))
  rw [Pi.pow_apply, Real.norm_of_nonneg (sq_nonneg _), same]
  exact near.trans ((mul_le_of_le_one_right (by positivity) le_one).trans (le_abs_self _))

end AbcFoundations.Heights.FiberClasses
