module

public import AbcConjecture.Foundations.JetTheory.Bands.BandFibers.ProfileLevels
public import AbcConjecture.Foundations.JetTheory.Bands.GradedFiberProperties

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace AbcFoundations.JetTheory.BandFibers
open HCone Hadamard Member FlatFamily

variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K]
variable {M : FiniteLengthSystem.{0} K} {a : Act (FinitaryGL p) M} {Y G W Y₁ Y₂ : Member a} {Φ : Fib Y 0}

theorem exists_cast {ε : ℝ} (h : Y₁ = Y₂) (Φ : Fib Y₁ ε) : ∃ Ψ : Fib Y₂ ε, Ψ.sig = Φ.sig ∧ Ψ.bl = Φ.bl := by
  subst h
  exact ⟨Φ, rfl, rfl⟩
theorem keeps_of_pos {n n' : M.F} (h : Fil.Opp n n') (hn : Y.KeepsAt 0 n) (hn' : Y.KeepsAt 0 n')
    (hs : ∀ s, Fil.Keeps n n' (Y.F (vecAt s))) (h₁ : Φ.Pos 0 n) (h₂ : Φ.Pos 0 n') : Fil.Keeps n n' Φ.H₀ := by
  have sum : ∑ s, ip (Y.F (vecAt s)) n + ∑ s, ip (Y.F (vecAt s)) n' = 0 := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_eq_zero fun s _ => h.par (hs s)
  exact h.keeps_of_le (by linarith [h₁ hn, h₂ hn'])
theorem keepsAt_two (hc : Compat G Y) (h₁ : Φ.Pos 0 (G.f 2)) (h₂ : Φ.Pos 0 (G.h 2)) : G.KeepsAt 2 Φ.H₀ :=
  keeps_of_pos (opp_at G 2) (keepsAt_f' hc 0 2) (keepsAt_h' hc 0 2)
    (fun s => hc.symm.keepsF (finForm_eStar 2) (by simp) (vecAt_ne_zero s) (.inl (by
      induction s using OnePoint.rec <;> simp [vecAt]))) h₁ h₂
theorem V_keeps (hc : Compat G Y) (h₁ : Φ.Pos 0 G.V) (h₂ : Φ.Pos 0 G.V') : Fil.Keeps G.V G.V' Φ.H₀ :=
  keeps_of_pos G.opp_V ((opp_at Y 0).keeps_box (keepsAt_f' hc 0 0) (keepsAt_f' hc 0 1))
    ((opp_at Y 0).keeps_box (keepsAt_h' hc 0 0) (keepsAt_h' hc 0 1)) (fun s => (hc.symm.V_keeps_leg s).2.1) h₁ h₂
omit [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K] in
theorem keepsAt_one {z : M.F} (h₀ : G.KeepsAt 0 z) (hV : Fil.Keeps G.V G.V' z) : G.KeepsAt 1 z := by
  have o := opp_at G 0
  have h₁ := o.inner_box_of_keeps (keepsAt_f' G.compatible_self 0 1) h₀
  have h₂ := o.symm.inner_box_of_keeps (keepsAt_h' G.compatible_self 0 1).symm h₀.symm
  have h₃ : ip z G.V + ip z G.V' = 0 := G.opp_V.par hV
  rw [V, V', box_comm, box_comm (G.h 0), h₁, h₂] at h₃
  exact (opp_at G 1).keeps_of_le (by linarith [o.inner_eq_neg_inner h₀])
omit [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K] in
theorem defect_of_keepsAt {i : ℕ} {z : M.F} (h : G.KeepsAt i z) : defect (G.f i) (G.h i) z ≤ 0 :=
  (neg_eq_zero.2 ((opp_at G i).par h)).le

theorem second_diff_le [IsAlgClosed K] (hM : M.mass = 1) (h₁ : IsSum Y W Y₁) (h₂ : IsSum W Y₂ Y)
    (v₁ : Φ.Var 0 Y₁) (v₂ : Φ.Var 0 Y₂) : Y₁.S ^ 2 + Y₂.S ^ 2 - 2 * Y.S ^ 2 ≤
      -(2 * (p + 1)) * defect (W.f 0) (W.h 0) Φ.H₀ + 4 * ((p + 1) * nrm (W.f 0)) ^ 2 := by
  have o := opp_at Y 0
  have cW := h₁.1.symm
  have e₂ : Y₂.f 0 ⊞₂ Y.h 0 = W.h 0 := by rw [h₂.diff.1, box_comm (Y.f 0), o.box_cancel (keepsAt_h' cW 0 0)]
  have w₁ := v₁ (keepsAt_f' (h₁.compat Y.compatible_self cW) 0 0)
  have w₂ := v₂ (keepsAt_f' (h₂.compat_of_isSum_right cW Y.compatible_self) 0 0)
  have n₁ : nrm (Y₁.f 0) ^ 2 = _ := h₁.2.1 ▸ nrm_box_sq (Y.f 0) (W.f 0)
  have n₂ : nrm (Y₂.f 0) ^ 2 = _ := h₂.diff.1 ▸ nrm_box_sq (Y.f 0) (W.h 0)
  rw [(opp_at W 0).inner_eq_neg_inner (keepsAt_f' h₁.1 0 0), (opp_at W 0).nrm_eq] at n₂
  rw [← h₁.diff.1, theta_eq hM, theta_eq hM, n₁] at w₁
  rw [e₂, theta_eq hM, theta_eq hM, n₂, (opp_at W 0).nrm_eq] at w₂
  rw [defect]
  nlinarith [sq_nonneg (((p : ℝ) + 1) * nrm (W.f 0))]

theorem nonpos_of_second_diff {u : ℝ≥0 → ℝ} {c D : ℝ} (hu : Tendsto (fun ε => u ε / ε) (𝓝[>] 0) (𝓝 0))
    (h : ∀ᶠ ε in 𝓝[>] (0 : ℝ≥0), u ε ≤ -(ε * c) + ε ^ 2 * D) : c ≤ 0 := by
  have lim : Tendsto (fun ε : ℝ≥0 => -c + ε * D) (𝓝[>] 0) (𝓝 (-c + (0 : ℝ≥0) * D)) :=
    Tendsto.mono_left (Continuous.tendsto (by fun_prop) _) nhdsWithin_le_nhds
  have le := le_of_tendsto_of_tendsto hu lim (by
    filter_upwards [h, self_mem_nhdsWithin] with ε h₁ h₂
    have h₃ : (0 : ℝ) < ε := h₂
    rw [div_le_iff₀ h₃]
    linarith)
  simpa using le

end AbcFoundations.JetTheory.BandFibers
