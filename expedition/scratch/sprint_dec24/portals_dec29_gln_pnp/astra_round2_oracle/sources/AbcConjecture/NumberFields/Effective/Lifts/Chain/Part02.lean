module
public import AbcConjecture.Foundations.JetTheory.Lifts.Induction.BaseCase
public import AbcConjecture.Foundations.JetTheory.Lifts.RationalCurve
public import AbcConjecture.NumberFields.Effective.Lifts.Scale
public import AbcConjecture.NumberFields.Effective.Lifts.Chain.Basic
public import AbcConjecture.NumberFields.Effective.Lifts.Chain.NumericalBounds
public import AbcConjecture.NumberFields.Effective.Lifts.Chain.Part01
public import AbcConjecture.NumberFields.Effective.Lifts.Statement
public import AbcConjecture.NumberFields.Effective.Lifts.Step
public import AbcConjecture.Foundations.JetTheory.Lifts.Induction.Periodicity

@[expose] public section
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AbcFoundations.JetTheory.Chain
variable [AbcNumberFields.Lifts.LiftLevel]
open HCone
variable {A : Arith} {d : Degree A} {C : ℝ} {n C₀ : ℕ} (hA : HeightLaws d C) (h₀ : 10 ≤ C₀)
include h₀
theorem _root_.AbcNumberFields.Lifts.per
    [AbcNumberFields.Lifts.Bd (n : ℝ)] : ∀ᶠ s : Sc in AbcNumberFields.Lifts.adm, ∀ (𝒮 : Fam A n C₀ s) (j : ℕ), j < n → ∀ (B : BoxAtLevel s n C₀ j) (G y : A.M.F)
    (R D D' ε ε' ς e : ℝ), Seed d 𝒮 B G ε' D' → State d 𝒮 B y R D ε → Moves B y G ς e →
    Most (ε + ε' + ς) fun p => ∃ yo, Sh (𝒮 p).T j (ε * s.lam) yo ∧
      Per (𝒮 p).T s j (e + 2 * ε * s.lam + 4 * ε' * s.lam) (s.sz n C₀ (ex n j)) yo ∧
      dist (A.reduceFiltration p.1 y) ((𝒮 p).inc (yo B.X)) ≤ ε * s.lam := by
  filter_upwards [AbcNumberFields.Lifts.ev_large,
    AbcNumberFields.Lifts.ev_hat_name n h₀] with s hs hat 𝒮 j hj B G y R D D' ε ε' ς e hG hy move
  refine ((hy.shadow.and hG.lift).and move).mono le_rfl ?_
  rintro p ⟨⟨⟨yo, sh, -, near⟩, lift⟩, move⟩
  obtain ⟨E, hE⟩ := hat _ B.lY (one_le_ex n j) p
  have weight := mul_le_mul_of_nonneg_right hs.windowUpper_le_two_mul (dist_nonneg.trans (lift E hE))
  exact ⟨yo, sh, (per_prime (𝒮 p) (s.two_le_sz n C₀ _) (s.two_le_sz n C₀ _) B hj.le sh.eqv near lift move).mono
    (by linarith), near⟩
include hA
theorem _root_.AbcNumberFields.Lifts.iterate (b : ℕ) (hb : 0 < b)
    [AbcNumberFields.Lifts.Bd (n : ℝ)] [AbcNumberFields.Lifts.Bd (C₀ : ℝ)] [AbcNumberFields.Lifts.Bd (C : ℝ)] (hal0 : 9 * b + 18 ≤ AbcNumberFields.Lifts.LiftLevel.al) : ∃ a : ℕ, a = 12 * b + 21 ∧ (∀ c : ℕ, 2 * c + 900 ≤ AbcNumberFields.Lifts.LiftLevel.be → ∃ C' : ℕ, C' = 2 * c + 899 ∧ (∀ᶠ s : Sc in AbcNumberFields.Lifts.adm, ∀ (𝒮 : Fam A n C₀ s) (j : ℕ),
    j < n → ∀ (B : BoxAtLevel s n C₀ j) (G : A.M.F), Seed d 𝒮 B G (s.er a) (s.lam ^ c) →
    ∃ y, State d 𝒮 B y (s.lam ^ 3) (s.lam ^ C') (s.er b) ∧ Moves B y G (s.er b) (3 * (s.er b * s.lam) + 1))) := by
  obtain ⟨a₁, eqn1, hone⟩ := AbcNumberFields.Lifts.one (n := n) hA h₀ (b + (2 * b + 3)) (AbcNumberFields.Lifts.lv (by intro _ _; omega))
  obtain ⟨a₂, eqn2, hstep⟩ := AbcNumberFields.Lifts.g_step (n := n) hA h₀ (b + (2 * b + 3)) (AbcNumberFields.Lifts.lv (by intro _ _; omega))
  refine ⟨a₁ + a₂, by omega, fun c hbe0 => ?_⟩
  obtain ⟨C₁, eqn3, hone⟩ := hone c (AbcNumberFields.Lifts.lv (by intro _ _; omega))
  obtain ⟨C₂, eqn4, hstep⟩ := hstep c (AbcNumberFields.Lifts.lv (by intro _ _; omega))
  refine ⟨C₁ + C₂ + 2, by omega, ?_⟩
  filter_upwards [AbcNumberFields.Lifts.ev_large,
    hone,
    hstep,
    AbcNumberFields.Lifts.ev_lam 1 (2 * b + 3) (AbcNumberFields.Lifts.T_num (by norm_num)) (AbcNumberFields.Lifts.lv (by intro _ _; omega)),
    AbcNumberFields.Lifts.ev_J 1 (C₁ + C₂ + 2) (AbcNumberFields.Lifts.T_num (by norm_num)) (AbcNumberFields.Lifts.lv (by intro _ _; omega))]
    with s hs hone hstep hlam hJ 𝒮 j hj B G hG
  clear hal0 hbe0 eqn1 eqn2 eqn3 eqn4
  set ε := s.er (b + (2 * b + 3)) with hε
  have hl := hs.lam_pos
  have ht := hs.t
  have hε0 : 0 < ε := hs.error_pos₂ _
  set M := ⌊2 * s.t ^ (2 * b + 2)⌋₊ + 1 with hM
  have hpow : 1 ≤ s.t ^ (2 * b + 2) := one_le_pow₀ (by linarith)
  have M_gt : 2 * s.t ^ (2 * b + 2) < M := by rw [hM]; push_cast; exact Nat.lt_floor_add_one _
  have M_le : (M : ℝ) ≤ s.t ^ (2 * b + 3) := by
    have := Nat.floor_le (a := 2 * s.t ^ (2 * b + 2)) (by linarith)
    rw [hM, pow_succ s.t (2 * b + 2)]
    push_cast
    nlinarith
  have bounds : ∀ i < M, s.lam ^ 2 + i * (4 * s.lam * s.t) ≤ s.lam ^ 3 ∧
      s.lam ^ C₁ + i * s.lam ^ C₂ ≤ s.lam ^ (C₁ + C₂ + 2) ∧ (i + 1) * ε ≤ s.er b := by
    intro i hi
    have hi₁ : (i : ℝ) + 1 ≤ s.t ^ (2 * b + 3) := le_trans (by exact_mod_cast hi) M_le
    have hi₂ : (i : ℝ) ≤ s.lam := by linarith
    refine ⟨?_, ?_, (mul_le_mul_of_nonneg_right hi₁ hε0.le).trans_eq (hs.pow_mul_error_add _ _)⟩
    · have h₁ : (i : ℝ) * (4 * s.lam * s.t) ≤ s.lam * (4 * s.lam * s.t) := by gcongr
      have h₂ : s.lam ^ 2 * (100 * s.t) ≤ s.lam ^ 2 * s.lam := by gcongr; nlinarith [hs.lam]
      linarith [hs.pow_lt (show 2 < 3 by omega), hs.one_le_pow 3]
    · have h₁ : (i : ℝ) * s.lam ^ C₂ ≤ s.lam ^ (C₂ + 1) := by rw [pow_succ']; gcongr
      linarith [hs.pow_add_le (show C₁ < C₁ + C₂ + 2 by omega) (show C₂ + 1 < C₁ + C₂ + 2 by omega)]
  have sq : s.er b ^ 2 = s.er (2 * b) := by rw [Sc.er, Sc.er, ← pow_mul, mul_comm]
  refine (exists_good_step (M := M) (N := fun y => nrm y ^ 2) (N₀ := (s.t * s.lam) ^ 2)
    (κ := s.er (2 * b) * s.lam ^ 2 / 2)
    (St := fun i y => State d 𝒮 B y (s.lam ^ 2 + i * (4 * s.lam * s.t)) (s.lam ^ C₁ + i * s.lam ^ C₂) ((i + 1) * ε))
    (Good := fun y => Moves B y G (s.er b) (3 * (s.er b * s.lam) + 1))
    (by have := hs.error_pos₂ (2 * b); positivity) (fun _ => sq_nonneg _) ?_ ?_ ?_).elim
    fun i ⟨hi, y, hy, move⟩ => ⟨y, state_mono hs hy (bounds i hi).1 (bounds i hi).2.1 (bounds i hi).2.2, move⟩
  · have h₁ : s.t ^ (2 * b + 2) * s.er (2 * b) = s.t ^ 2 := by
      have := hs.pow_mul_error_add (2 * b) 0
      rw [zero_add, Sc.er, Sc.er, pow_zero] at this
      rw [pow_add, mul_right_comm, Sc.er, this, one_mul]
    have h₂ := mul_lt_mul_of_pos_right M_gt (half_pos (mul_pos (hs.error_pos₂ (2 * b)) (pow_pos hl 2)))
    refine lt_of_eq_of_lt ?_ h₂
    rw [mul_pow, ← h₁]
    ring
  · obtain ⟨y, hy, hnrm⟩ := hone 𝒮 j hj B G (seed_mono hG (hs.error_antitone (by omega)))
    exact ⟨y, by simpa using hy, pow_le_pow_left₀ (nrm_nonneg _) hnrm 2⟩
  · intro i hi y hy hnrm
    obtain ⟨hR, hD, he⟩ := bounds i hi
    have hnrm' : nrm y ≤ s.t * s.lam := (abs_le_of_sq_le_sq' hnrm (by positivity)).2
    obtain ⟨y', Ψ, hΨ, hy', fall, move⟩ := hstep 𝒮 j hj B G y _ _ _ (seed_mono hG (hs.error_antitone (by omega))) hy hR
      (by linarith) (by linarith [hs.hundred_mul_error_le_one hb]) (by nlinarith)
    rcases le_or_gt Ψ ((s.er b * s.lam) ^ 2) with small | large
    · have : √Ψ ≤ s.er b * s.lam := Real.sqrt_le_iff.2 ⟨(mul_pos (hs.error_pos₂ b) hl).le, small⟩
      exact .inl (Most.mono move (hs.error_antitone (by omega)) fun _ hp => hp.trans (by linarith))
    · refine .inr ⟨y', state_mono hs hy' ?_ ?_ ?_, ?_⟩
      iterate 3 exact le_of_eq (by push_cast; ring)
      rw [mul_pow, sq] at large
      linarith [mul_le_mul_of_nonneg_right (hs.hundred_mul_error_le_of_lt (show 2 * b < b + (2 * b + 3) by omega)) (sq_nonneg s.lam),
        mul_pos hε0 (pow_pos hl 2)]
theorem _root_.AbcNumberFields.Lifts.two {j : ℕ} (hj : j < n) (a' : ℕ)
    [AbcNumberFields.Lifts.Bd (n : ℝ)] [AbcNumberFields.Lifts.Bd (C₀ : ℝ)] [AbcNumberFields.Lifts.Bd (C : ℝ)] (hal0 : 9 * a' + 27 ≤ AbcNumberFields.Lifts.LiftLevel.al) :
    ∃ a : ℕ, a = 13 * a' + 34 ∧ (∀ c : ℕ, 2 * c + 900 ≤ AbcNumberFields.Lifts.LiftLevel.be → ∃ C' : ℕ, C' = 2 * c + 899 ∧ (AbcNumberFields.Lifts.SmallLifts d n C₀ j a c → AbcNumberFields.Lifts.Two d n C₀ j a' C')) := by
  obtain ⟨a, eqn1, hit⟩ := AbcNumberFields.Lifts.iterate (n := n) hA h₀ (a' + 1) a'.succ_pos (AbcNumberFields.Lifts.lv (by intro _ _; omega))
  refine ⟨a + (a' + 1), by omega, fun c hbe0 => ?_⟩
  obtain ⟨C', eqn2, hit⟩ := hit c (AbcNumberFields.Lifts.lv (by intro _ _; omega))
  refine ⟨C', by omega, fun h => ?_⟩
  filter_upwards [AbcNumberFields.Lifts.ev_large,
    AbcNumberFields.Lifts.seed (n := n) h₀ h,
    hit,
    AbcNumberFields.Lifts.per (d := d) (n := n) h₀,
    AbcNumberFields.Lifts.ev_one_le (a' + 1) (AbcNumberFields.Lifts.lv (by intro _ _; omega))]
    with s hs hseed hit hper one 𝒮
  clear hal0 hbe0 eqn1 eqn2
  obtain ⟨B, G, hG⟩ := hseed 𝒮
  obtain ⟨y, hy, move⟩ := hit 𝒮 j hj B G (seed_mono hG (hs.error_antitone (by omega)))
  have small := mul_le_mul_of_nonneg_right (hs.hundred_mul_error_succ_le a') hs.lam_pos.le
  refine ⟨B.lX, y, hy.rat, (hper 𝒮 j hj B G y _ _ _ _ _ _ _ (seed_mono hG (hs.error_antitone (show a' + 1 ≤ _ by omega)))
    hy move).mono (by linarith [hs.hundred_mul_error_succ_le a', hs.error_pos₂ (a' + 1)]) fun p ⟨yo, sh, hp, near⟩ =>
      ⟨yo, sh.mono (by linarith), hp.mono (by linarith), near.trans (by linarith)⟩⟩
end AbcFoundations.JetTheory.Chain
