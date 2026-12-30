module

public import AbcConjecture.Foundations.HarderNarasimhan.TripodContact.Approximation
public import AbcConjecture.Foundations.HarderNarasimhan.TripodContact.LoweringEndomorphisms
import AbcConjecture.Foundations.Preliminaries.DefinableSubmodules.InjectiveImageLength

@[expose] public section

open Polynomial
open scoped BigOperators NNReal
noncomputable section
namespace AbcFoundations.WittJets.CurveFiber
open HarderNarasimhan FiniteLengthSystem HCone AbcFoundations.JetTheory AbcFoundations.JetTheory.TripodContact
variable {K : Type} [Field K] {M : FiniteLengthSystem.{0} K} (G : IntGrading M)

theorem fn_sum_smul {J : Type} (s : Finset J) (a : J → K) (c : J → ℤ → K) :
    G.fn (fun H => ∑ j ∈ s, a j * c j H) = ∑ j ∈ s, a j • G.fn (c j) := G.ext_right fun i => by
  simp only [G.fn_mul_π, Finset.sum_mul, smul_mul_assoc, Finset.sum_smul, smul_smul]

theorem fn_zero : G.fn (fun _ => 0) = 0 := G.ext_right fun i => by rw [G.fn_mul_π, zero_smul, zero_mul]

theorem im_fn_le {c : ℤ → K} {s : Set ℤ} (h : ∀ H ∉ s, c H = 0) : im (G.fn c) ≤ im (G.pr s) := by
  rw [im_le_iff (G.proj_mul_self₂ s), IntGrading.pr, ← G.fn_mul]
  congr 1
  funext H
  by_cases hH : H ∈ s
  · simp [hH]
  · simp [h H hH]

theorem fn_mem_ge {c : ℤ → K} {i : ℤ} (h : ∀ H < i, c H = 0) (v : M.W) : (G.fn c).1 v ∈ el (G.ge i) := by
  rw [G.ge_eq]
  exact im_fn_le G (fun H hH => h H (by simpa using hH)) ⟨fun _ => v, trivial, rfl⟩

theorem fn_mem_lt {c : ℤ → K} {i : ℤ} (h : ∀ H ≥ i, c H = 0) (v : M.W) : (G.fn c).1 v ∈ el (G.lt i) := by
  rw [G.lt_eq]
  exact im_fn_le G (fun H hH => h H (by simpa using hH)) ⟨fun _ => v, trivial, rfl⟩

theorem fn_apply_congr {s : Set ℤ} {v : M.W} (hv : (G.pr s).1 v = v) {c c' : ℤ → K} (h : ∀ H ∈ s, c H = c' H) :
    (G.fn c).1 v = (G.fn c').1 v := by
  have : G.fn c * G.pr s = G.fn c' * G.pr s := by
    rw [IntGrading.pr, ← G.fn_mul, ← G.fn_mul]
    congr 1
    funext H
    by_cases hH : H ∈ s
    · simp [hH, h H hH]
    · simp [hH]
  have := LinearMap.congr_fun (congrArg Subtype.val this) v
  change (G.fn c).1 ((G.pr s).1 v) = (G.fn c').1 ((G.pr s).1 v) at this
  rwa [hv] at this

theorem binomFn_succ (b : ℤ) (n : ℕ) :
    binomFn K (-1) (b + 1) (n + 1) = binomFn K (-1) b n + binomFn K (-1) b (n + 1) := by
  funext i
  simp only [binomFn, Pi.add_apply]
  rw [← Int.cast_add, ← Ring.choose_succ_succ, add_assoc]

theorem lowers_binom {P : ℤ → M.Sub Unit} (anti : Antitone P)
    (h : ∀ n, Lowers P n (G.fn (binomFn K (-1) (-1) n))) (R n : ℕ) : Lowers P n (G.fn (binomFn K (-1) R n)) := by
  induction R generalizing n with
  | zero => exact lowers_pascal G anti h n
  | succ R ih =>
    cases n with
    | zero => rw [binomFn_zero, G.fn_one]; exact Lowers.one
    | succ n =>
      rw [Nat.cast_succ, binomFn_succ, G.fn_add]
      exact ((ih n).mono anti n.le_succ).add (ih (n + 1))

def lv : M.F := G.w.addConst (-(1 / 2))
def lv' : M.F := G.w'.addConst (1 / 2)

theorem level_step₂ (a : ℝ) : (lv G).step a = G.ge ⌈a⌉ := by
  rw [lv, Fil.addConst_step, G.w_step]
  congr 2
  ring

theorem lv'_step (a : ℝ) : (lv' G).step a = G.lt (1 - ⌈a⌉) := by
  rw [lv', Fil.addConst_step, G.w'_step, show a - 1 / 2 - 1 / 2 = a - 1 by ring, Int.ceil_sub_one, neg_sub]

theorem mean_level_add_eq_zero : (lv G).mean + (lv' G).mean = 0 := by
  rw [lv, lv', Fil.mean_addConst, Fil.mean_addConst, G.opp_w.mean]
  ring

theorem isCompl_intPart_step (R : ℕ) (m : ℤ) : IsCompl ((intPart R (lv G)).step m) ((intPart R (lv' G)).step (1 - m)) := by
  rw [show 1 - (m : ℝ) = (1 - m : ℤ) by push_cast; rfl, intPart_step, intPart_step]
  rcases le_or_gt m (-R) with h | h
  · rw [ite_eq_left h, ite_eq_right (by omega), ite_eq_right (by omega)]
    exact isCompl_top_bot
  rcases le_or_gt m R with h' | h'
  · rw [ite_eq_right h.not_ge, ite_eq_left h', ite_eq_right (by omega), ite_eq_left (by omega), level_step₂, lv'_step,
      Int.ceil_intCast, Int.ceil_intCast, sub_sub_cancel]
    exact G.isCompl m
  · rw [ite_eq_right h.not_ge, ite_eq_right h'.not_ge, ite_eq_left (by omega)]
    exact isCompl_bot_top

def lab (b : M.F) (R : ℕ) : TripodIntegerLabels M :=
  ⟨intPart R (lv G), intPart R (lv' G), intPart R b, R, intLab_intPart _ _, intLab_intPart _ _, intLab_intPart _ _,
    isCompl_intPart_step G R⟩

theorem Sec_le_Gam (T : TripodIntegerLabels M) (e : ℕ) : Sec T.A T.A' T.P e T.R ≤ T.data.Gam e := by
  intro f hf
  obtain ⟨h₀, h₁⟩ := mem_Sec.1 hf
  refine FiniteLengthSystem.mem_iInf_of_finite.2 fun v => ?_
  fin_cases v
  · refine ⟨f, (mem_directSumSub _ _).2 fun j => (h₀ j).1, ?_⟩
    change act M.W (formMat 1 e) f = f
    rw [formMat_one, act_one]
  · refine ⟨fun j => f j.rev, (mem_directSumSub _ _).2 fun j => ?_, funext fun i => ?_⟩
    · have := (h₀ j.rev).2
      rwa [show e - 1 - j.rev = j by rw [Fin.val_rev]; omega] at this
    · exact (TripodIntegerLabels.formMat_inf e _ i).trans (by rw [Fin.rev_rev])
  · refine ⟨act M.W (tay K e) f, (mem_directSumSub _ _).2 fun j => ?_, ?_⟩
    · have := h₁ j
      rwa [TripodIntegerLabels.P, Int.cast_sub, Int.cast_natCast, Int.cast_natCast] at this
    · change act M.W (formMat (TripodIntegerLabels.nodes K 2) e) _ = f
      rw [act_act, mul_eq_one_comm.1 (TripodIntegerLabels.tay_mul_formMat e), act_one]

def pol (K : Type) [Field K] (R m : ℕ) (H : ℤ) : K[X] :=
  if H ∈ Set.Icc (-R : ℤ) R then (X - C 1) ^ m * X ^ (R - H).toNat else 0

variable {R m : ℕ} {H : ℤ}

theorem pol_of_mem (h : H ∈ Set.Icc (-R : ℤ) R) : pol K R m H = (X - C 1) ^ m * X ^ (R - H).toNat := ite_eq_left h

theorem coeff_pol_low {i : ℕ} (h : H < R - i) : (pol K R m H).coeff i = 0 := by
  rw [pol]
  split_ifs with hH
  · rw [coeff_mul_X_pow', ite_eq_right (by omega)]
  · rfl

theorem coeff_pol_high {i : ℕ} (h : (R + m : ℤ) - i < H) : (pol K R m H).coeff i = 0 := by
  rw [pol]
  split_ifs with hH
  · refine coeff_eq_zero_of_natDegree_lt (natDegree_mul_le.trans_lt ?_)
    rw [natDegree_pow, natDegree_X_sub_C, natDegree_X_pow]
    have := hH.2
    omega
  · rfl

theorem degree_pol : (pol K R m H).degree < (2 * R + m + 1 : ℕ) := by
  refine (degree_lt_iff_coeff_zero _ _).2 fun i hi => ?_
  by_cases hH : H ∈ Set.Icc (-R : ℤ) R
  · exact coeff_pol_high (by have := hH.1; omega)
  · rw [pol, ite_eq_right hH, coeff_zero]

theorem taylor_pol (h : H ∈ Set.Icc (-R : ℤ) R) (j : ℕ) : (taylor 1 (pol K R m H)).coeff j =
    if m ≤ j then binomFn K (-1) R (j - m) H else 0 := by
  rw [pol_of_mem h, taylor_mul, taylor_pow, map_sub, taylor_X, taylor_C, add_sub_cancel_right, taylor_X_pow,
    coeff_X_pow_mul', C_1, coeff_X_add_one_pow, binomFn,
    show -1 * H + R = ((R - H).toNat : ℕ) by have := h.2; omega, Ring.choose_natCast, Int.cast_natCast]

theorem eval_pol (h : H ∈ Set.Icc (-R : ℤ) R) {t : K} (ht : t ≠ 0) :
    (pol K R m H).eval t = (t - 1) ^ m * t ^ R * t⁻¹ ^ H := by
  rw [pol_of_mem h, eval_mul, eval_pow, eval_pow, eval_sub, eval_X, eval_C, mul_assoc, ← zpow_natCast t (R - H).toNat,
    Int.toNat_of_nonneg (by have := h.2; omega), zpow_sub₀ ht, zpow_natCast, inv_zpow, div_eq_mul_inv]

variable (R m) in
def sec (v : M.W) (i : Fin (2 * R + m + 1)) : M.W := (G.fn fun H => (pol K R m H).coeff i).1 v

theorem sum_smul_sec (v : M.W) (T : K[X] →ₗ[K] K[X]) (r : ℕ) :
    ∑ i : Fin (2 * R + m + 1), (T (X ^ (i : ℕ))).coeff r • sec G R m v i =
      (G.fn fun H => (T (pol K R m H)).coeff r).1 v := by
  simp only [← FrobeniusContact.sum_coeff_op T degree_pol r]
  rw [fn_sum_smul]
  simp [sec]

variable {b : M.F} {v : M.W}

theorem sec_mem (low : ∀ n, Lowers (fun l : ℤ => b.step l) n (G.fn (binomFn K (-1) (-1) n)))
    (hv : (G.pr (Set.Icc (-R : ℤ) R)).1 v = v) (hb : v ∈ el (b.step (R - m : ℤ))) :
    sec G R m v ∈ (Sec (lab G b R).A (lab G b R).A' (lab G b R).P (2 * R + m + 1) R).1 := by
  refine mem_Sec.2 ⟨fun i => ⟨?_, ?_⟩, fun j => ?_⟩
  · refine elements_le_elements ?_ (fn_mem_ge G (i := R - (i : ℕ)) (fun H => coeff_pol_low) v)
    have := le_intPart_step (R := R) (lv G) (m := R - (i : ℕ)) (by omega)
    rwa [level_step₂, Int.ceil_intCast, Int.cast_sub, Int.cast_natCast, Int.cast_natCast] at this
  · refine elements_le_elements ?_ (fn_mem_lt G (i := 1 - (R - (2 * R + m + 1 - 1 - i : ℕ)))
      (fun H hH => coeff_pol_high (by have := i.2; omega)) v)
    have := le_intPart_step (R := R) (lv' G) (m := R - (2 * R + m + 1 - 1 - i : ℕ)) (by omega)
    rwa [lv'_step, Int.ceil_intCast, Int.cast_sub, Int.cast_natCast, Int.cast_natCast] at this
  · have co_eq := sum_smul_sec G (R := R) (m := m) v (taylor 1) j
    simp only [taylor_X_pow, C_1, coeff_X_add_one_pow] at co_eq
    rw [co, co_eq, fn_apply_congr G hv fun H hH => taylor_pol hH j]
    refine elements_le_elements (le_intPart_step b (by omega)) ?_
    split_ifs with hj
    · have anti : Antitone fun l : ℤ => b.step l := fun _ _ h => b.anti (Int.cast_le.2 h)
      have := lowers_binom G anti low R (j - m) (R - m) ⟨fun _ => v, hb, rfl⟩
      rwa [show (R - m - (j - m : ℕ) : ℤ) = R - j by omega] at this
    · rw [fn_zero]
      exact zero_mem _

theorem ev_sec (hv : (G.pr (Set.Icc (-R : ℤ) R)).1 v = v) {t : K} (ht : t ≠ 0) :
    act M.W (evRow (t, 1) _) (sec G R m v) () = ((t - 1) ^ m * t ^ R) • (G.fn fun H => t⁻¹ ^ H).1 v := by
  have := sum_smul_sec G (R := R) (m := m) v (taylor t) 0
  simp only [taylor_coeff_zero, eval_pow, eval_X] at this
  simp only [act_apply, evRow, one_pow, mul_one]
  rw [this, fn_apply_congr G hv (c' := ((t - 1) ^ m * t ^ R) • fun H => t⁻¹ ^ H) fun H hH => eval_pol hH ht,
    G.fn_smul]
  rfl

theorem fn_mem_fib [Infinite K] (low : ∀ n, Lowers (fun l : ℤ => b.step l) n (G.fn (binomFn K (-1) (-1) n)))
    (hv : (G.pr (Set.Icc (-R : ℤ) R)).1 v = v) {l : ℤ} (hl : l ≤ R) (hb : v ∈ el (b.step l)) {t : K} (h₀ : t ≠ 0)
    (h₁ : t ≠ 1) : (G.fn fun H => t⁻¹ ^ H).1 v ∈ el (((lab G b R).data.hn.fib (t, 1)).step l) := by
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, l = R - m := ⟨(R - l).toNat, by omega⟩
  have off : (lab G b R).data.Off (t, 1) := by
    refine ⟨by simp, fun v => ?_⟩
    fin_cases v <;> simp [Data.lin, TripodIntegerLabels.data, TripodIntegerLabels.nodes, h₀, ← sub_eq_add_neg, sub_eq_zero, h₁]
  have idx : (lab G b R).data.idx (R - m : ℤ) = 2 * R + m + 1 := by
    rw [Data.idx, TripodIntegerLabels.data_totalRange_eq, Int.ceil_intCast, show (lab G b R).R = R from rfl]
    omega
  have unit : (t - 1) ^ m * t ^ R ≠ 0 := mul_ne_zero (pow_ne_zero _ (sub_ne_zero.2 h₁)) (pow_ne_zero _ h₀)
  rw [Data.hnCurve_fiber_of_off _ off, Data.fib_step _ off, idx, ← Submodule.smul_mem_iff _ unit, ← ev_sec G hv h₀]
  exact ⟨_, Sec_le_Gam (lab G b R) _ (sec_mem G low hv hb), rfl⟩

end AbcFoundations.WittJets.CurveFiber
