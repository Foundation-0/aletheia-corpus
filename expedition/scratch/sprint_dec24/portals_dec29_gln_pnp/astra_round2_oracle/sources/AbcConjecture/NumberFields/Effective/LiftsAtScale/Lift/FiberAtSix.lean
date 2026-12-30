module
public import AbcConjecture.Foundations.JetTheory.Lifts.CutAtOnePrime
import AbcConjecture.Foundations.Places.MergeDefects
import AbcConjecture.Foundations.Preliminaries.Filtrations.Centering
public import AbcConjecture.NumberFields.Effective.LiftsAtScale.Scale
public import AbcConjecture.NumberFields.Effective.LiftsAtScale.CutAtPrime
public import AbcConjecture.Foundations.JetTheory.Lifts.Averaging.FiberAtSix

@[expose] public section
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AbcFoundations.JetTheory.Lift
variable [AbcNumberFields.LiftsT.LiftLevelAtScale]
open HCone
section Data
variable {K : Type} [Field K] {M : FiniteLengthSystem.{0} K}
variable {hc : Function.Injective fun i => ((n3 i : ℤ) : K)} {z : Fin 3 → M.F} {ρ : ℕ} {h : ∀ v, HarderNarasimhan.IsIntegerLabel (z v) ρ}
end Data
variable {A : Arith} {d : Degree A} {C : ℝ} {C₀ : ℕ}
section Exact
variable {z : Fin 3 → A.M.F} {ρ : ℕ} (h : ∀ v, HarderNarasimhan.IsIntegerLabel (z v) ρ) (fin : ∀ v, A.Fin' (z v))
end Exact
theorem _root_.AbcNumberFields.LiftsT.ev_seven_le (h₀ : 10 ≤ C₀) : ∀ᶠ s : Sc in AbcNumberFields.LiftsT.adm, ∀ p : PrimeWindow₂ C₀ s.J, 7 ≤ p.1.1 := by
  filter_upwards [AbcNumberFields.LiftsT.ev_J_ge 7 (AbcNumberFields.LiftsT.T_num (by norm_num))] with s hJ p
  exact_mod_cast (hJ.trans (le_self_pow₀ (by linarith) (by omega))).trans p.2.1
theorem _root_.AbcNumberFields.LiftsT.op_six (hA : HeightLaws d C) (h₀ : 10 ≤ C₀) (c : ℕ)
    [AbcNumberFields.LiftsT.Bd (C : ℝ)] (hbe0 : 3 * c + 8 ≤ AbcNumberFields.LiftsT.LiftLevelAtScale.be) : ∃ C' : ℕ, C' = 3 * c + 4 ∧ (∀ᶠ s : Sc in AbcNumberFields.LiftsT.adm, ∀ (y : Fin 3 → A.M.F) (R D : ℝ),
    (∀ v, IsRat d (y v) R D) → R ≤ s.lam ^ c → D ≤ s.J →
    ∃ w, IsRat d w (3 * R + 15) (3 * D + s.lam ^ C') ∧ nrm w ≤ ∑ v, nrm (y v) + 6 ∧
      Most (s.ti c) fun p : PrimeWindow₂ C₀ s.J => ∀ yb : Fin 3 → (A.res p.1).M.F,
        dist (A.reduceFiltration p.1 w) (hZ (K := AlgebraicClosure (ZMod p.1)) p.1 (fun v => (n3 v : ℤ)) yb 6) ≤
          ∑ v, dist (A.reduceFiltration p.1 (y v)) (yb v) + 13) := by
  refine ⟨3 * (c + 1) + 1, by omega, ?_⟩
  filter_upwards [AbcNumberFields.LiftsT.op_fib hA h₀ (c + 2) (AbcNumberFields.LiftsT.lv (by intro _ _; omega)),
    AbcNumberFields.LiftsT.ev_seven_le h₀,
    AbcNumberFields.LiftsT.ev_lam_ge 18 (AbcNumberFields.LiftsT.T_num (by norm_num)),
    AbcNumberFields.LiftsT.ev_lam_ge (6 + 6 * C) (AbcNumberFields.LiftsT.T_66 C),
    AbcNumberFields.LiftsT.ev_J_ge 3 (AbcNumberFields.LiftsT.T_num (by norm_num)),
    AbcNumberFields.LiftsT.eventually_er_ti_pos_antitone_atScale]
    with s fib seven hl hlC hJ ⟨_, _, _, anti⟩ y R D hy hR hD
  clear hbe0
  have R0 : 0 ≤ R := (nrm_nonneg _).trans ((hy 0).range.nrm_le A.mass).1
  have h1 : 1 ≤ s.lam ^ c := one_le_pow₀ (by linarith)
  set ρ := ⌈R⌉₊ + 2 with hρ
  have ρle : (ρ : ℝ) ≤ R + 3 := by
    rw [hρ]
    push_cast
    linarith [Nat.ceil_lt_add_one R0]
  choose z fin mesh ht near mean using fun v => (hy v).round hA (R' := ρ) one_pos (by
    rw [hρ]
    push_cast
    linarith [Nat.le_ceil R])
  have int : ∀ v, HarderNarasimhan.IsIntegerLabel (z v) ρ := fun v => mesh_iff_intLab.1 (mesh v)
  obtain ⟨range, meanE, nrmE⟩ := six_exact int fin
  have RR := integralDataThreeNodes_RR int fin
  have RRle : ((3 * ρ : ℕ) : ℝ) ≤ s.lam ^ (c + 1) := by
    push_cast
    rw [pow_succ]
    nlinarith
  have up : 18 * s.lam ^ (c + 1) ≤ s.lam ^ (c + 2) := by
    rw [pow_succ _ (c + 1), mul_comm]
    gcongr
  have sumD : ∑ v, d.D (z v) ≤ 3 * D := by
    rw [Fin.sum_univ_three]
    linarith [ht 0, ht 1, ht 2]
  have htE := D_six hA int fin (one_le_pow₀ (by linarith)) RRle
  set E := integralDataThreeNodes z ρ int fin
  have hmean : |(E.fib (qq (6, 1))).mean| ≤ 6 := by
    rw [meanE]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    rw [Fin.sum_univ_three]
    linarith [mean 0, mean 1, mean 2]
  have rat := IsRat.ctr hA (Arith.fin_fib E.toData fin (qq (6, 1))) range
  refine ⟨_, rat.mono (by push_cast; linarith) (htE.trans (add_le_add sumD ?_)), ?_, ?_⟩
  · rw [← pow_mul, mul_comm (c + 1), pow_succ, mul_comm]
    gcongr
  · refine (Fil.norm_centered_le (L := A.M.Sub Unit) A.mass _).trans (nrmE.trans ?_)
    have : ∀ v, nrm (z v) ≤ nrm (y v) + 2 := fun v => by
      linarith [dist_triangle (z v) (y v) 0, near v, show nrm (z v) = dist (z v) 0 from rfl,
        show nrm (y v) = dist (y v) 0 from rfl]
    simp only [Fin.sum_univ_three]
    linarith [this 0, this 1, this 2]
  · have pow0 : 0 ≤ s.lam ^ (c + 1) := by positivity
    have log : Real.log (2 * E.H * E.RR) ≤ s.lam ^ (c + 2) := by
      refine (Real.log_le_self (by positivity)).trans ?_
      rw [RR, show E.H = 3 from rfl]
      push_cast at RRle ⊢
      linarith
    have htJ : ∑ v, d.D (E.z v) ≤ s.J ^ 4 := sumD.trans (by nlinarith [pow_le_pow_left₀ (by norm_num) hJ 3])
    refine (fib E (by rw [RR]; linarith) log htJ).mono (anti (by omega)) fun p hp yb => ?_
    obtain ⟨E', red, off', e⟩ := exists_red_six p.1 (seven p) int fin
    have h₁ : dist (A.reduceFiltration p.1 (E.fib (qq (6, 1))).ctr) (A.reduceFiltration p.1 (E.fib (qq (6, 1)))) ≤ 6 :=
      (lipschitz_dist_reduction_le _ _ _).trans ((dist_center_self_eq_abs_mean (L := A.M.Sub Unit) A.mass _).trans_le hmean)
    have h₂ := (hp E' red (6, 1) off').trans (anti (Nat.zero_le _))
    have h₃ := lipschitz_dist_integerNodeFiber_le p.1 (threeNodes_injective_algebraicClosure (seven p)) (fun v => A.reduceFiltration p.1 (z v)) yb 6
    have h₄ : ∀ v, dist (A.reduceFiltration p.1 (z v)) (yb v) ≤ 2 + dist (A.reduceFiltration p.1 (y v)) (yb v) := fun v =>
      (dist_triangle _ (A.reduceFiltration p.1 (y v)) _).trans (by linarith [lipschitz_dist_reduction_le p.1 (z v) (y v), near v])
    rw [e, Sc.ti, pow_zero] at h₂
    refine (dist_triangle4 _ _ _ _).trans ((add_le_add_three h₁ h₂ h₃).trans ?_)
    simp only [Fin.sum_univ_three]
    linarith [h₄ 0, h₄ 1, h₄ 2]
end AbcFoundations.JetTheory.Lift
