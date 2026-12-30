import Mathlib
import ZilberPink.Modular.Tower.Statement

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ZilberPinkModular.F.DigitStageConstruction

open Filter Topology

theorem digits_ne (B M : ℤ) (hMB : M < B) :
    ∀ (p : ℕ) (γ : Fin p → ℤ), (∀ j, |γ j| ≤ M) → γ ≠ 0 → ∑ j, γ j * B ^ (j : ℕ) ≠ 0 := by
  intro p
  induction p with
  | zero => intro γ _ h; exact absurd (Subsingleton.elim γ 0) h
  | succ p ih =>
    intro γ hb h0 hs
    rw [Fin.sum_univ_succ] at hs
    simp only [Fin.val_zero, pow_zero, mul_one, Fin.val_succ, pow_succ] at hs
    have hrest : ∑ i : Fin p, γ i.succ * (B ^ (i : ℕ) * B) =
        B * ∑ i : Fin p, γ i.succ * B ^ (i : ℕ) := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
    rw [hrest] at hs
    have hM0 : 0 ≤ M := (abs_nonneg _).trans (hb 0)
    have hB0 : 0 < B := by linarith
    have hdvd : B ∣ γ 0 := ⟨-(∑ i : Fin p, γ i.succ * B ^ (i : ℕ)), by rw [mul_neg]; linarith⟩
    have hg0 : γ 0 = 0 := Int.eq_zero_of_abs_lt_dvd hdvd ((hb 0).trans_lt hMB)
    have hr : ∑ i : Fin p, γ i.succ * B ^ (i : ℕ) = 0 := by
      rw [hg0, zero_add] at hs
      rcases mul_eq_zero.mp hs with h | h
      · exact absurd h hB0.ne'
      · exact h
    refine ih (fun i => γ i.succ) (fun i => hb _) ?_ hr
    intro hz
    apply h0
    funext i
    refine Fin.cases ?_ (fun i => ?_) i
    · exact hg0
    · exact congrFun hz i

theorem stage (p M : ℕ) (v : Fin p → ℝ) :
    ∃ i : ℕ, i ≤ (2 * M + 1) ^ p ∧ ∀ γ : Fin p → ℤ, γ ≠ 0 → (∀ j, |γ j| ≤ (M : ℤ)) →
      (M : ℝ) ≤ |∑ j, (γ j : ℝ) * (v j - 3 * M * ((i : ℝ) + 1) * ((M : ℝ) + 1) ^ (j : ℕ))| := by
  by_contra hcon
  push Not at hcon
  have h' : ∀ i : Fin ((2 * M + 1) ^ p + 1), ∃ γ : Fin p → ℤ, γ ≠ 0 ∧ (∀ j, |γ j| ≤ (M : ℤ)) ∧
      |∑ j, (γ j : ℝ) * (v j - 3 * M * (((i : ℕ) : ℝ) + 1) * ((M : ℝ) + 1) ^ (j : ℕ))| < M :=
    fun i => hcon i (Nat.lt_succ_iff.mp i.isLt)
  choose G hG0 hGb hGlt using h'
  have hcard : (Fintype.piFinset fun _ : Fin p => Finset.Icc (-(M : ℤ)) M).card <
      (Finset.univ : Finset (Fin ((2 * M + 1) ^ p + 1))).card := by
    rw [Finset.card_univ, Fintype.card_fin, Fintype.card_piFinset, Finset.prod_const,
      Finset.card_univ, Fintype.card_fin, Int.card_Icc]
    have : ((M : ℤ) + 1 - -(M : ℤ)).toNat = 2 * M + 1 := by omega
    rw [this]; omega
  have hmaps : ∀ a ∈ (Finset.univ : Finset (Fin ((2 * M + 1) ^ p + 1))),
      G a ∈ (Fintype.piFinset fun _ : Fin p => Finset.Icc (-(M : ℤ)) M) := by
    intro a _
    rw [Fintype.mem_piFinset]
    intro j
    rw [Finset.mem_Icc]
    exact abs_le.mp (hGb a j)
  obtain ⟨i, -, i', -, hne, heq⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to hcard hmaps
  have hbi := hGlt i
  have hbi' := hGlt i'
  rw [← heq] at hbi'
  have hsplit : ∀ x : ℝ, ∑ j, ((G i) j : ℝ) * (v j - 3 * M * x * ((M : ℝ) + 1) ^ (j : ℕ)) =
      ∑ j, ((G i) j : ℝ) * v j - 3 * M * x * ∑ j, ((G i) j : ℝ) * ((M : ℝ) + 1) ^ (j : ℕ) := by
    intro x
    simp only [mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]
    congr 1
    exact Finset.sum_congr rfl fun j _ => by ring
  rw [hsplit] at hbi hbi'
  have gz : (∑ j, (G i) j * ((M : ℤ) + 1) ^ (j : ℕ)) ≠ 0 :=
    digits_ne ((M : ℤ) + 1) M (by omega) p (G i) (hGb i) (hG0 i)
  have hg1 : (1 : ℝ) ≤ |∑ j, ((G i) j : ℝ) * ((M : ℝ) + 1) ^ (j : ℕ)| := by
    have hc : ∑ j, ((G i) j : ℝ) * ((M : ℝ) + 1) ^ (j : ℕ) =
        ((∑ j, (G i) j * ((M : ℤ) + 1) ^ (j : ℕ) : ℤ) : ℝ) := by push_cast; rfl
    rw [hc]
    exact_mod_cast Int.one_le_abs gz
  have hii : (1 : ℝ) ≤ |((i : ℕ) : ℝ) - ((i' : ℕ) : ℝ)| := by
    have h1 : (i : ℕ) ≠ (i' : ℕ) := fun h => hne (Fin.ext h)
    have hz : ((i : ℕ) : ℤ) - ((i' : ℕ) : ℤ) ≠ 0 := by omega
    have := Int.one_le_abs hz
    exact_mod_cast this
  have hM : (0 : ℝ) < M := lt_of_le_of_lt (abs_nonneg _) hbi
  set a := ∑ j, ((G i) j : ℝ) * v j
  set g := ∑ j, ((G i) j : ℝ) * ((M : ℝ) + 1) ^ (j : ℕ)
  set d := ((i : ℕ) : ℝ) - ((i' : ℕ) : ℝ)
  have e : 3 * M * d * g = (a - 3 * M * (((i' : ℕ) : ℝ) + 1) * g) -
      (a - 3 * M * (((i : ℕ) : ℝ) + 1) * g) := by simp only [d]; ring
  have key : |3 * M * d * g| < 2 * M := by
    rw [e, abs_lt]
    have h1 := abs_lt.mp hbi
    have h2 := abs_lt.mp hbi'
    constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
  have h3 : |3 * (M : ℝ) * d * g| = 3 * M * |d| * |g| := by
    rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 3),
      abs_of_nonneg hM.le]
  rw [h3] at key
  have h4 : (1 : ℝ) ≤ |d| * |g| := by nlinarith [abs_nonneg d, abs_nonneg g]
  have h5 := mul_le_mul_of_nonneg_left h4 (by positivity : (0 : ℝ) ≤ 3 * M)
  nlinarith

noncomputable def phi (p k : ℕ) : ℝ := 3 * k * ((2 * (k : ℝ) + 1) ^ p + 1) * ((k : ℝ) + 1) ^ p

theorem exists_stage (p : ℕ) (L : ℕ → ℝ) (hL : Tendsto L ZilberPinkModular.F.Hy atTop) :
    ∃ M : ℕ → ℕ, (∀ k0 : ℕ, ∀ᶠ m in ZilberPinkModular.F.Hy, k0 ≤ M m) ∧
      ∀ᶠ m in ZilberPinkModular.F.Hy, phi p (M m) ≤ L m := by
  classical
  refine ⟨fun m => Nat.findGreatest (fun k => (k : ℝ) ≤ L m ∧ phi p k ≤ L m) ⌊L m⌋₊, ?_, ?_⟩
  · intro k0
    filter_upwards [tendsto_atTop.1 hL (max (k0 : ℝ) (phi p k0))] with m hm
    exact Nat.le_findGreatest (Nat.le_floor ((le_max_left _ _).trans hm))
      ⟨(le_max_left _ _).trans hm, (le_max_right _ _).trans hm⟩
  · filter_upwards [tendsto_atTop.1 hL (max (0 : ℝ) (phi p 0))] with m hm
    have h0 : ((0 : ℕ) : ℝ) ≤ L m ∧ phi p 0 ≤ L m :=
      ⟨by simpa using (le_max_left _ _).trans hm, (le_max_right _ _).trans hm⟩
    exact (Nat.findGreatest_spec (P := fun k => (k : ℝ) ≤ L m ∧ phi p k ≤ L m)
      (Nat.zero_le ⌊L m⌋₊) h0).2

end ZilberPinkModular.F.DigitStageConstruction

namespace ZilberPinkModular.F

open Filter Topology

theorem F2_holds : ZilberPinkModular.F.F2 := by
  intro T hT p v
  have hL : Tendsto (fun m => Real.log (T m)) Hy atTop := Real.tendsto_log_atTop.comp hT
  obtain ⟨M, hMge, hMsp⟩ := ZilberPinkModular.F.DigitStageConstruction.exists_stage p _ hL
  choose I hIle hIgood using fun (k : ℕ) (w : Fin p → ℝ) => ZilberPinkModular.F.DigitStageConstruction.stage p k w
  refine ⟨fun m j => 3 * (M m : ℝ) * ((I (M m) (v m) : ℝ) + 1) * ((M m : ℝ) + 1) ^ (j : ℕ),
    ?_, ?_, ?_⟩
  · intro j
    refine tendsto_atTop.2 fun b => ?_
    filter_upwards [hMge ⌈b⌉₊] with m hm
    have hb : b ≤ (M m : ℝ) := (Nat.le_ceil b).trans (by exact_mod_cast hm)
    have hM0 : (0 : ℝ) ≤ M m := Nat.cast_nonneg _
    have h1 : (1 : ℝ) ≤ (I (M m) (v m) : ℝ) + 1 := by
      have := Nat.cast_nonneg (α := ℝ) (I (M m) (v m)); linarith
    have h2 : (1 : ℝ) ≤ ((M m : ℝ) + 1) ^ (j : ℕ) := one_le_pow₀ (by linarith)
    have h3 : 3 * (M m : ℝ) * 1 * 1 ≤
        3 * (M m : ℝ) * ((I (M m) (v m) : ℝ) + 1) * ((M m : ℝ) + 1) ^ (j : ℕ) := by
      apply mul_le_mul (mul_le_mul_of_nonneg_left h1 (by positivity)) h2 zero_le_one
      positivity
    show b ≤ 3 * (M m : ℝ) * ((I (M m) (v m) : ℝ) + 1) * ((M m : ℝ) + 1) ^ (j : ℕ)
    linarith
  · filter_upwards [hMsp] with m hm j
    have hM0 : (0 : ℝ) ≤ M m := Nat.cast_nonneg _
    have hI : (I (M m) (v m) : ℝ) + 1 ≤ (2 * (M m : ℝ) + 1) ^ p + 1 := by
      have : (I (M m) (v m) : ℝ) ≤ (2 * (M m : ℝ) + 1) ^ p := by exact_mod_cast hIle (M m) (v m)
      linarith
    have hpow : ((M m : ℝ) + 1) ^ (j : ℕ) ≤ ((M m : ℝ) + 1) ^ p :=
      pow_le_pow_right₀ (by linarith) j.isLt.le
    have : 3 * (M m : ℝ) * ((I (M m) (v m) : ℝ) + 1) * ((M m : ℝ) + 1) ^ (j : ℕ) ≤
        ZilberPinkModular.F.DigitStageConstruction.phi p (M m) := by
      unfold ZilberPinkModular.F.DigitStageConstruction.phi
      apply mul_le_mul (mul_le_mul_of_nonneg_left hI (by positivity)) hpow (by positivity)
      positivity
    show 3 * (M m : ℝ) * ((I (M m) (v m) : ℝ) + 1) * ((M m : ℝ) + 1) ^ (j : ℕ) ≤ Real.log (T m)
    linarith
  · intro γ hγ
    refine tendsto_atTop.2 fun b => ?_
    filter_upwards [hMge (max (Finset.univ.sup fun j => (γ j).natAbs) ⌈b⌉₊)] with m hm
    have hbd : ∀ j, |γ j| ≤ (M m : ℤ) := by
      intro j
      rw [Int.abs_eq_natAbs]
      exact_mod_cast (Finset.le_sup (f := fun j => (γ j).natAbs) (Finset.mem_univ j)).trans
        ((le_max_left _ _).trans hm)
    have hg := hIgood (M m) (v m) γ hγ hbd
    have hb : b ≤ (M m : ℝ) :=
      (Nat.le_ceil b).trans (by exact_mod_cast (le_max_right _ _).trans hm)
    show b ≤ |∑ j, (γ j : ℝ) *
      (v m j - 3 * (M m : ℝ) * ((I (M m) (v m) : ℝ) + 1) * ((M m : ℝ) + 1) ^ (j : ℕ))|
    linarith

end ZilberPinkModular.F
