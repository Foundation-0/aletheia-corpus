module

public import AbcConjecture.Foundations.WittJets.LengthDimension.CellOperators

@[expose] public section

open Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators
noncomputable section
namespace AbcFoundations.WittJets.AutomorphicFormDictionary.TriangularImage
open FiniteLengthSystem PP

variable {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ}

omit [DecidableEq ι] in
theorem bdeg_one_eq_sum_div_pow (p : ℕ) (a : WittPolynomials.Mon dep) : WittPolynomials.generatorDegree₂ p 1 a = ∑ β, (a β : ℝ) / (p : ℝ) ^ β.1.2 := by
  rw [WittPolynomials.generatorDegree₂, Finsupp.weight_eq_sum]
  exact Finset.sum_congr rfl fun β _ => by rw [nsmul_eq_mul, Pi.one_apply, mul_one_div]

omit [DecidableEq ι] in
theorem mem_pts {p : ℕ} {N : ℝ} {a : WittPolynomials.Mon dep} :
    a ∈ pts (fun β : WittPolynomials.Var dep => (p : ℝ) ^ β.1.2) 0 0 N ↔ WittPolynomials.generatorDegree₂ p 1 a < N := by
  rw [bdeg_one_eq_sum_div_pow]
  refine ⟨fun h => h.2.1, fun h => ⟨fun β => by positivity, h, ?_⟩⟩
  simp

theorem reg_zero {B : Type} [Fintype B] {c : ℝ} (hc : 0 ≤ c) (N : ℝ) : Reg (0 : B → ℝ) c N = Spx B N := by
  ext x
  simp [Spx, Reg, hc]

variable (S : BlockActionData dep)

theorem one_le_pow (β : WittPolynomials.Var dep) : (1 : ℝ) ≤ (S.p : ℝ) ^ β.1.2 :=
  one_le_pow₀ (Nat.one_le_cast.2 S.hp.out.pos)

theorem ε_le_one : S.P.ε ≤ 1 := by
  have h := S.ok.ε_le
  have hb : (0 : ℝ) ≤ Fintype.card (WittPolynomials.Var dep) * S.P.ε := mul_nonneg (Nat.cast_nonneg _) S.ok.ε_pos.le
  nlinarith [S.ok.ε_pos]

theorem bε_le : Fintype.card (WittPolynomials.Var dep) * S.P.ε ≤ 1 / 100 := by
  nlinarith [S.ok.ε_le, S.ok.ε_pos]

theorem mul_volume_simplex_le : S.P.r * volume.real (Spx (WittPolynomials.Var dep) S.P.N) ≤ 2 * S.X.l0 S.P := by
  have h := (abs_le.1 S.l0_near).1
  have h₀ : 0 ≤ S.P.r * volume.real (Spx (WittPolynomials.Var dep) S.P.N) := mul_nonneg S.ok.r_pos.le measureReal_nonneg
  have h₁ := mul_le_mul_of_nonneg_right (bε_le S) h₀
  nlinarith

theorem count_all (dep : ι → ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ S : BlockActionData dep,
    S.BlockPowerProduct * volume.real (Spx (WittPolynomials.Var dep) S.P.N) ≤
        (pts (fun β : WittPolynomials.Var dep => (S.p : ℝ) ^ β.1.2) 0 0 S.P.N).ncard ∧
      ((pts (fun β : WittPolynomials.Var dep => (S.p : ℝ) ^ β.1.2) 0 0 S.P.N).ncard : ℝ) ≤
        S.BlockPowerProduct * ((1 + C * S.P.ε) * volume.real (Spx (WittPolynomials.Var dep) S.P.N)) := by
  obtain ⟨C, hC, lip⟩ := vol_lip (WittPolynomials.Var dep)
  set b : ℝ := ((Fintype.card (WittPolynomials.Var dep) : ℕ) : ℝ)
  have hb0 : 0 ≤ b := Nat.cast_nonneg _
  refine ⟨C * b, mul_nonneg hC hb0, fun S => ⟨vol_le_count (one_le_pow S) (fun _ => le_rfl) 0 _, ?_⟩⟩
  have hN := S.N_pos
  have hΔ : 8 ≤ S.P.ε * S.P.N := S.ok.Δ_eq ▸ S.Δ_ge
  have hbN : b / S.P.N ≤ b * S.P.ε := by
    rw [div_le_iff₀ hN]
    nlinarith
  have hbN' : b ≤ S.P.N := by
    have := (div_le_iff₀ hN).1 (hbN.trans (bε_le S))
    linarith
  refine (count_le_vol (one_le_pow S) (τ := 0) (fun _ => ⟨le_rfl, zero_le_one⟩) 0 _).trans ?_
  rw [reg_zero (by positivity)]
  refine mul_le_mul_of_nonneg_left ((lip _ _ hN hb0 hbN').1.trans ?_) S.blockPowerProduct_pos.le
  rw [mul_assoc]
  gcongr

theorem count_low (dep : ι → ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ S : BlockActionData dep, ∃ V' : ℝ,
    S.BlockPowerProduct * V' ≤ (pts (fun β : WittPolynomials.Var dep => (S.p : ℝ) ^ β.1.2) 0 0
        (S.P.N - 4 * Fintype.card (WittPolynomials.Var dep) * S.P.Δ)).ncard ∧ 0 ≤ V' ∧
      V' ≤ volume.real (Spx (WittPolynomials.Var dep) S.P.N) ∧ (1 - C * S.P.ε) * volume.real (Spx (WittPolynomials.Var dep) S.P.N) ≤ V' := by
  obtain ⟨C, hC, lip⟩ := vol_lip (WittPolynomials.Var dep)
  set b : ℝ := ((Fintype.card (WittPolynomials.Var dep) : ℕ) : ℝ)
  have hb0 : 0 ≤ b := Nat.cast_nonneg _
  refine ⟨C * (8 * b), by positivity, fun S => ?_⟩
  set s := 4 * b * S.P.Δ with hs
  have hN := S.N_pos
  have hε := S.ok.ε_pos
  have hs' : s = 4 * (b * S.P.ε) * S.P.N := by rw [hs, S.ok.Δ_eq]; ring
  have hs0 : 0 ≤ s := by rw [hs']; positivity
  have hsN : s ≤ S.P.N / 2 := by rw [hs']; nlinarith [bε_le S]
  have hN' : 0 < S.P.N - s := by linarith
  have hle : volume.real (Spx (WittPolynomials.Var dep) (S.P.N - s)) ≤ volume.real (Spx (WittPolynomials.Var dep) S.P.N) :=
    vol_reg_mono le_rfl (by linarith)
  refine ⟨volume.real (Spx (WittPolynomials.Var dep) (S.P.N - s)), vol_le_count (one_le_pow S) (fun _ => le_rfl) 0 _,
    measureReal_nonneg, hle, ?_⟩
  have h := (lip _ s hN' hs0 (by linarith)).1
  rw [sub_add_cancel] at h
  have hq : s / (S.P.N - s) ≤ 8 * b * S.P.ε := by
    rw [div_le_iff₀ hN']
    have : 8 * b * S.P.ε * (S.P.N / 2) ≤ 8 * b * S.P.ε * (S.P.N - s) := by gcongr; linarith
    linarith
  have h' : C * (s / (S.P.N - s)) * volume.real (Spx (WittPolynomials.Var dep) (S.P.N - s)) ≤
      C * (8 * b * S.P.ε) * volume.real (Spx (WittPolynomials.Var dep) S.P.N) := by gcongr
  linarith

end AbcFoundations.WittJets.AutomorphicFormDictionary.TriangularImage
