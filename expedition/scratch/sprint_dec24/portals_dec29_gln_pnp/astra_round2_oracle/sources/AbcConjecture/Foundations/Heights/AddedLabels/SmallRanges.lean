module

public import AbcConjecture.Foundations.Heights.AddedLabels.RoundedLabels
public import AbcConjecture.Foundations.Heights.Transfer.Reduction

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators
noncomputable section

namespace AbcFoundations.Heights
open HCone

namespace Regime
variable (R : Regime)
def tt (i : ℕ) : ℝ := R.J i ^ (1 / 20 : ℝ)
def rho (i : ℕ) : ℕ := ⌈R.tt i ^ 3⌉₊
theorem tt_ge (c : ℝ) : ∀ᶠ i in (R.U : Filter ℕ), c ≤ R.tt i :=
  ((tendsto_rpow_atTop (by norm_num)).comp tendsto_J).eventually_ge_atTop c
theorem tt_pow : ∀ᶠ i in (R.U : Filter ℕ), R.J i = R.tt i ^ 20 ∧ R.J i ^ (1 / 10 : ℝ) = R.tt i ^ 2 := by
  filter_upwards [tendsto_J.eventually_ge_atTop 0] with i h
  constructor
  · rw [tt, ← Real.rpow_natCast, ← Real.rpow_mul h]; norm_num
  · rw [tt, ← Real.rpow_natCast, ← Real.rpow_mul h]; norm_num
theorem rho_bounds : ∀ᶠ i in (R.U : Filter ℕ), 1 ≤ R.rho i ∧ R.tt i ^ 3 ≤ R.rho i ∧ (R.rho i : ℝ) ≤ 2 * R.tt i ^ 3 := by
  filter_upwards [R.tt_ge 1] with i h
  have h₁ : 1 ≤ R.tt i ^ 3 := one_le_pow₀ h
  exact ⟨Nat.one_le_ceil_iff.2 (by linarith), Nat.le_ceil _,
    (Nat.ceil_lt_add_one (by linarith)).le.trans (by linarith)⟩
end Regime

theorem mul_pow_le_pow {c t : ℝ} {a b : ℕ} (hc : c ≤ t) (ht : 1 ≤ t) (hab : a < b) : c * t ^ a ≤ t ^ b :=
  calc c * t ^ a ≤ t * t ^ a := by gcongr
    _ = t ^ (a + 1) := by ring
    _ ≤ t ^ b := pow_le_pow_right₀ ht hab

theorem threeNodeHeightBound_le_pow {A : Arith} {d : Degree A} {C t : ℝ} (hC : 0 ≤ C) {y : Fin 3 → A.M.F} {ρ : ℕ} (ht : 13 ≤ t)
    (hCt : 5 * C ≤ t) (hρ : (ρ : ℝ) ≤ 4 * t ^ 3) (hD : ∀ v, d.D (y v) ≤ t ^ 24) : threeNodeHeightBound d C y ρ ≤ t ^ 60 := by
  have t1 : 1 ≤ t := by linarith
  have r : (3 * ρ + 1 : ℝ) ≤ t ^ 4 := by
    have := mul_pow_le_pow ht t1 (by norm_num : 3 < 4)
    linarith [one_le_pow₀ (n := 3) t1]
  have lg : Real.log (2 * (3 * ρ + 1)) ≤ 2 * t ^ 4 :=
    (Real.log_le_self (by positivity)).trans (by linarith)
  have lg0 : 0 ≤ Real.log (2 * (3 * ρ + 1)) := Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) ρ])
  have inner : ∑ v, d.D (y v) + (3 * ρ + 1) ^ 2 * Real.log (2 * (3 * ρ + 1)) ≤ 5 * t ^ 24 := by
    have : (3 * ρ + 1) ^ 2 * Real.log (2 * (3 * ρ + 1)) ≤ (t ^ 4) ^ 2 * (2 * t ^ 4) := by gcongr
    have := pow_le_pow_right₀ t1 (by norm_num : 12 ≤ 24)
    rw [Fin.sum_univ_three]
    linarith [hD 0, hD 1, hD 2]
  calc threeNodeHeightBound d C y ρ ≤ C * (3 * ρ + 1) ^ 2 * (5 * t ^ 24) := mul_le_mul_of_nonneg_left inner (by positivity)
    _ ≤ C * (t ^ 4) ^ 2 * (5 * t ^ 24) := by gcongr
    _ = 5 * C * t ^ 32 := by ring
    _ ≤ t ^ 60 := mul_pow_le_pow hCt t1 (by norm_num)

namespace Setup
variable {R : Regime} (S : Setup R)
theorem lam_bounds : ∀ᶠ i in (R.U : Filter ℕ), Real.log (R.J i) ≤ S.lam i ∧ (S.lam i : ℝ) ≤ R.tt i :=
  (S.lam_ge.and S.lam_le).filter_mono R.hU
theorem tendsto_lam : Tendsto (fun i => (S.lam i : ℝ)) (R.U : Filter ℕ) atTop :=
  (tendsto_natCast_atTop_atTop.comp S.lam_top).mono_left R.hU

def Mild (k : ℕ) (y : ℕ → S.A.M.F) : Prop :=
  ∀ᶠ i in (R.U : Filter ℕ), S.A.Fin' (y i) ∧ HarderNarasimhan.IsIntegerLabel (y i) (k * R.rho i) ∧ S.d.D (y i) ≤ R.tt i ^ (22 + k)
variable {S} {y z : ℕ → S.A.M.F}

theorem mild_of_adm (h : S.Adm y) : S.Mild 1 y := by
  obtain ⟨ρ, hρ, hO⟩ := h.range
  obtain ⟨c, hc⟩ := hO.bound
  obtain ⟨c', hc'⟩ := h.height.bound
  filter_upwards [hc, hc', R.tt_ge c, R.tt_ge (max c' 0), R.tt_ge 1, R.tt_pow, R.rho_bounds, S.lam_bounds] with
    i hc hc' tc tc' t1 ⟨e₁, e₂⟩ ⟨_, r, _⟩ ⟨_, hl⟩
  refine ⟨h.fin i, (hρ i).mono ?_, ?_⟩
  · rw [e₂, Real.norm_natCast, Real.norm_of_nonneg (by positivity)] at hc
    have := hc.trans ((mul_pow_le_pow tc t1 (by norm_num)).trans r)
    rw [one_mul]
    exact_mod_cast this
  · rw [e₁, Real.norm_of_nonneg (r := _ * _) (by positivity)] at hc'
    calc S.d.D (y i) ≤ c' * (S.lam i ^ 2 * R.tt i ^ 20) := (le_abs_self _).trans hc'
      _ ≤ max c' 0 * (R.tt i ^ 2 * R.tt i ^ 20) := by gcongr; exact le_max_left _ _
      _ = max c' 0 * R.tt i ^ 22 := by ring
      _ ≤ _ := mul_pow_le_pow tc' t1 (by norm_num)

theorem Mild.box (h : S.Mild 1 y) (h' : S.Mild 1 z) : S.Mild 2 fun i => y i ⊞₂ z i := by
  filter_upwards [h, h', R.tt_ge (2 + 8 * S.c₀), R.tt_ge 1, R.rho_bounds] with i ⟨f, r, hD⟩ ⟨f', r', hD'⟩ tc t1
    ⟨r₁, _, r₂⟩
  rw [one_mul] at r r'
  refine ⟨f.box f', two_mul (R.rho i) ▸ r.box r', ?_⟩
  have box := S.d.Dnu_box (Arith.Twist.triv S.A) S.hA.box one_pos (by exact_mod_cast r₁) f f'
    (mesh_iff_intLab.2 r) (mesh_iff_intLab.2 r')
  simp only [Degree.Dnu_triv, div_one] at box
  have c0 := S.hA.nonneg
  have lg : Real.log (2 * R.rho i) ≤ 4 * R.tt i ^ 3 := (Real.log_le_self (by positivity)).trans (by linarith)
  calc S.d.D (y i ⊞₂ z i) ≤ R.tt i ^ 23 + R.tt i ^ 23 + S.c₀ * (2 * R.tt i ^ 3) * (4 * R.tt i ^ 3) := by
        refine box.trans (add_le_add (add_le_add hD hD') ?_)
        refine (mul_le_mul_of_nonneg_left lg (by positivity)).trans ?_
        gcongr
    _ = 2 * R.tt i ^ 23 + 8 * S.c₀ * R.tt i ^ 6 := by ring
    _ ≤ 2 * R.tt i ^ 23 + 8 * S.c₀ * R.tt i ^ 23 := by gcongr; norm_num
    _ = (2 + 8 * S.c₀) * R.tt i ^ 23 := by ring
    _ ≤ _ := mul_pow_le_pow tc t1 (by norm_num)

theorem red_box_near (h : ∀ᶠ i in (R.U : Filter ℕ), S.A.Fin' (y i) ∧ HarderNarasimhan.IsIntegerLabel (y i) (3 * R.rho i) ∧
      S.d.D (y i) ≤ R.tt i ^ 60)
    (h' : ∀ᶠ i in (R.U : Filter ℕ), S.A.Fin' (z i) ∧ HarderNarasimhan.IsIntegerLabel (z i) (3 * R.rho i) ∧ S.d.D (z i) ≤ R.tt i ^ 60) :
    ∀ᶠ p in R.mostP, dist (S.A.reduceFiltration p.2 (y p.1 ⊞₂ z p.1)) (S.A.reduceFiltration p.2 (y p.1) ⊞₂ S.A.reduceFiltration p.2 (z p.1)) ≤ 1 := by
  refine (col_small (ρ := fun i => 3 * R.rho i) ?_).mono fun p hp => hp.2
  filter_upwards [h, h', R.tt_ge 6, R.tt_pow, R.rho_bounds] with i ⟨f, r, hD⟩ ⟨f', r', hD'⟩ t6 ⟨e, _⟩ ⟨r₁, _, r₂⟩
  have e' : R.J i ^ 3 = R.tt i ^ 60 := by rw [e]; ring
  refine ⟨f, f', r, r', by omega, ?_, e' ▸ hD, e' ▸ hD'⟩
  have := mul_pow_le_pow t6 (by linarith) (by norm_num : 3 < 20)
  push_cast
  linarith

theorem Mild.weak (h : S.Mild 1 y) : ∀ᶠ i in (R.U : Filter ℕ), S.A.Fin' (y i) ∧ HarderNarasimhan.IsIntegerLabel (y i) (3 * R.rho i) ∧
    S.d.D (y i) ≤ R.tt i ^ 60 := by
  filter_upwards [h, R.tt_ge 1] with i ⟨f, r, hD⟩ t1
  exact ⟨f, r.mono (by omega), hD.trans (pow_le_pow_right₀ t1 (by norm_num))⟩

theorem threeNodeFiber_height_and_reduction {k : ℕ} (hk : k ≤ 2) {y : Fin 3 → ℕ → S.A.M.F} (h : ∀ v, S.Mild k (y v)) :
    (∀ᶠ i in (R.U : Filter ℕ), S.A.Fin' (threeNodeFiber S.A (y · i)) ∧ HarderNarasimhan.IsIntegerLabel (threeNodeFiber S.A (y · i)) (3 * (k * R.rho i)) ∧
      S.d.D (threeNodeFiber S.A (y · i)) ≤ R.tt i ^ 60) ∧
    ∀ᶠ p in R.mostP, dist (S.A.reduceFiltration p.2 (threeNodeFiber S.A (y · p.1))) (triP S.A p.2 fun v => S.A.reduceFiltration p.2 (y v p.1)) ≤ 1 := by
  have range : ∀ᶠ i in (R.U : Filter ℕ), ((k * R.rho i : ℕ) : ℝ) ≤ 4 * R.tt i ^ 3 := by
    filter_upwards [R.rho_bounds] with i ⟨_, _, r⟩
    have : (k : ℝ) * R.rho i ≤ 2 * R.rho i := by gcongr; exact_mod_cast hk
    push_cast
    linarith
  have β : ∀ᶠ i in (R.U : Filter ℕ), threeNodeHeightBound S.d S.c₀ (y · i) (k * R.rho i) ≤ R.tt i ^ 60 := by
    filter_upwards [eventually_all.2 h, range, R.tt_ge 13, R.tt_ge (5 * S.c₀)] with i h r t₁ t₂
    exact threeNodeHeightBound_le_pow S.hA.nonneg t₁ t₂ r fun v => (h v).2.2.trans (pow_le_pow_right₀ (by linarith) (by omega))
  have node := (eventually_all.2 h).mono fun i h => threeNodeFiber_bounds S.hA (fun v => (h v).1) fun v => (h v).2.1
  refine ⟨?_, ?_⟩
  · filter_upwards [node, β] with i h β using ⟨h.1, h.2.1, h.2.2.1.trans β⟩
  obtain ⟨err, herr⟩ := (node.mono fun i h => h.2.2.2).choice
  have small := R.mostPrimes_le_of_sum_le err (herr.mono fun i h => h.1) (by
    filter_upwards [herr, β, R.tt_ge 1, R.tt_pow] with i h β t1 ⟨e, _⟩ s
    rw [e, ← pow_mul]
    exact (h.2.1 s).trans (β.trans (pow_le_pow_right₀ t1 (by norm_num))))
  filter_upwards [small, R.tendsto_fst_mostPrimes.eventually (herr.and (range.and ((R.tt_ge 48).and R.tt_pow)))] with
    p hp ⟨h, r, t, e, _⟩
  have tp : 0 < R.tt p.1 := by linarith
  refine pow_le_one_iff_of_nonneg dist_nonneg two_ne_zero |>.1 ((h.2.2 p.2).trans ?_)
  calc 12 * ((k * R.rho p.1 : ℕ) : ℝ) * err p.1 p.2 ≤ 12 * (4 * R.tt p.1 ^ 3) * (1 / R.J p.1 ^ 2) := by
        gcongr; exact h.1 _
    _ = 48 * R.tt p.1 ^ 3 / R.tt p.1 ^ 40 := by rw [e]; ring
    _ ≤ 1 := (div_le_one (by positivity)).2 (mul_pow_le_pow t (by linarith) (by norm_num))

variable (S) in
theorem const_littleO (c : ℝ) : (fun _ => c) =o[R.mostP] fun p => (S.lam p.1 : ℝ) :=
  isLittleO_const_left.2 (.inr (tendsto_norm_atTop_atTop.comp (S.tendsto_lam.comp R.tendsto_fst_mostPrimes)))
theorem near_of_le_one {w w' : S.ResidueFiltrationFamily} (h : ∀ᶠ p in R.mostP, dist (w p) (w' p) ≤ 1) : S.Near w w' :=
  (IsBigO.of_bound 1 (h.mono fun p hp => by simpa using hp)).trans_isLittleO (S.const_littleO 1)

theorem tri_eq (y : Fin 3 → S.A.M.F) : S.tri (y 0) (y 1) (y 2) = threeNodeFiber S.A y := by
  rw [tri]
  congr
  funext v
  fin_cases v <;> rfl
end Setup

end AbcFoundations.Heights
