module
public import AbcConjecture.Foundations.JetTheory.Lifts.RationalFiltrations
public import AbcConjecture.NumberFields.Effective.LiftsAtScale.Scale
public import AbcConjecture.NumberFields.Effective.LiftsAtScale.Operations
public import AbcConjecture.Foundations.JetTheory.Lifts.Averaging.RandomTranslates

@[expose] public section
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AbcFoundations.JetTheory.Lift
variable [AbcNumberFields.LiftsT.LiftLevelAtScale]
open HCone Hadamard
section Cone
variable {X : Type} [MetricSpace X] [HCone X] [Hadamard X] [MulAction Ren X] [IsIsometricSMul Ren X]
  [SMulCommClass Ren ℝ≥0 X]
end Cone
variable {A : Arith} {d : Degree A} {C : ℝ} {C₀ : ℕ}
private theorem three_mul_div_le {l R N : ℝ} {c : ℕ} (hl : 3 ≤ l) (h0 : 0 ≤ R) (hR : R ≤ l ^ c)
    (hN : l ^ (5 * c + 1) ≤ N) : 3 * (R ^ 2 / N) / l⁻¹ ^ c ≤ (l⁻¹ ^ c) ^ 2 := by
  have hl0 : 0 < l := by linarith
  have hN0 : 0 < N := lt_of_lt_of_le (by positivity) hN
  calc 3 * (R ^ 2 / N) / l⁻¹ ^ c ≤ l * ((l ^ c) ^ 2 / l ^ (5 * c + 1)) / l⁻¹ ^ c := by gcongr
    _ = (l⁻¹ ^ c) ^ 2 := by
      simp only [inv_pow]
      field_simp
      ring
theorem _root_.AbcNumberFields.LiftsT.op_mean (hA : HeightLaws d C) (h₀ : 10 ≤ C₀) (c : ℕ)
    [AbcNumberFields.LiftsT.Bd (C : ℝ)] (hbe0 : 30 * c + 19 ≤ AbcNumberFields.LiftsT.LiftLevelAtScale.be) : ∃ C' : ℕ, C' = 30 * c + 17 ∧ (∀ᶠ s : Sc in AbcNumberFields.LiftsT.adm, ∀ (S : Subgroup Ren) [Finite S]
    (v : A.M.F) (R B : ℝ), IsRat d v R B → R ≤ s.lam ^ c → B ≤ 2 * s.J ^ 2 →
    ∃ w, IsRat d w (R + 1) (B + s.lam ^ C') ∧ dist w (prS S v) ≤ 2 * s.ti c ∧
      Most (2 * s.ti c) fun p : PrimeWindow₂ C₀ s.J => dist (A.reduceFiltration p.1 w) (prS S (A.reduceFiltration p.1 v)) ≤ 2 * s.ti c) := by
  obtain ⟨C', eqn1, hC'⟩ := AbcNumberFields.LiftsT.eventually_exists_isRat_dist_mean_le_atScale hA h₀ (5 * c + 2) (AbcNumberFields.LiftsT.lv (by intro _ _; omega))
  refine ⟨C', by omega, ?_⟩
  filter_upwards [hC',
    AbcNumberFields.LiftsT.ev_lam_ge 3 (AbcNumberFields.LiftsT.T_num (by norm_num)),
    AbcNumberFields.LiftsT.eventually_er_ti_pos_antitone_atScale] with s mean hl ⟨_, _, pos, anti⟩ S _ v R B hv hR hB
  clear hbe0 eqn1
  have := Fintype.ofFinite S
  have h1 : 1 ≤ s.lam := by linarith
  set N := ⌈s.lam ^ (5 * c + 1)⌉₊
  have low : s.lam ^ (5 * c + 1) ≤ N := Nat.le_ceil _
  have hN : 0 < N := Nat.ceil_pos.2 (by positivity)
  have up : (N : ℝ) ≤ s.lam ^ (5 * c + 2) := by
    have : (N : ℝ) < s.lam ^ (5 * c + 1) + 1 := Nat.ceil_lt_add_one (by positivity)
    have : 1 ≤ s.lam ^ (5 * c + 1) := one_le_pow₀ h1
    rw [pow_succ s.lam (5 * c + 1)]
    nlinarith
  have hv0 : nrm v ≤ R := (hv.range.nrm_le A.mass).1
  have small := three_mul_div_le hl ((nrm_nonneg v).trans hv0) hR low
  have τ1 : s.ti c ≤ 1 := by simpa [Sc.ti] using anti (Nat.zero_le c)
  have τle : s.ti (5 * c + 2) ≤ s.ti c := anti (by omega)
  obtain ⟨θ, hθ, hθP⟩ := Most.choice (C₀ := C₀) (J := s.J) (ε' := 0)
    (fun θ : Fin N → S => dist (sN (translates θ v) N) (prS S v) ^ 2)
    (fun θ p => dist (sN (translates θ (A.reduceFiltration p.1 v)) N) (prS S (A.reduceFiltration p.1 v)) ^ 2)
    (fun _ => sq_nonneg _) (fun _ _ => sq_nonneg _) (expect_mean S hv0 hN) (pos c)
    (Most.of_forall le_rfl fun p => expect_mean S ((mean_reduction_and_norm_reduction p.1 v).2.trans_le hv0) hN)
  have rat : ∀ i < N, IsRat d (translates θ v i) R B := fun i hi => by
    rw [translates, dite_eq_left hi]
    exact hv.g hA _
  obtain ⟨w, hw, near, nearP⟩ := mean _ N R B hN rat up (hR.trans (pow_le_pow_right₀ h1 (by omega))) hB
  refine ⟨w, hw, ?_, (nearP.and hθP).mono (by linarith) fun p ⟨h₁, h₂⟩ => ?_⟩
  · have : dist (sN (translates θ v) N) (prS S v) ≤ s.ti c :=
      (sq_le_sq₀ dist_nonneg (pos c).le).1 (hθ.trans ((le_div_self (by positivity) (pos c) τ1).trans small))
    linarith [dist_triangle w (sN (translates θ v) N) (prS S v)]
  · simp only [reduction_translates] at h₁
    have := (sq_le_sq₀ dist_nonneg (pos c).le).1 (h₂.trans small)
    linarith [dist_triangle (A.reduceFiltration p.1 w) (sN (translates θ (A.reduceFiltration p.1 v)) N) (prS S (A.reduceFiltration p.1 v))]
end AbcFoundations.JetTheory.Lift
