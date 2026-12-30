module

public import AbcConjecture.Foundations.JetTheory.Bands.Plane
public import AbcConjecture.Foundations.JetTheory.Bands.FiniteLevelFibers
import AbcConjecture.Foundations.JetTheory.Bands.GradedFibers.Frame
import AbcConjecture.Foundations.JetTheory.Bands.GradedFibers.Curve
import AbcConjecture.Foundations.JetTheory.Bands.FlatFamily.SmallFrames

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace AbcFoundations.JetTheory.FiberCuts
open HCone Hadamard
open HarderNarasimhan
variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K]
variable {M N : FiniteLengthSystem.{0} K} {a : Act (FinitaryGL p) M} {b : Act (FinitaryGL p) N}
open Member FinFib FlatFamily

section Members
omit [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K]
variable {X G : Member a}
theorem comm₂ (X : Member a) : Comm₂ (X.f 0) (X.h 0) (X.f 1) (X.h 1) :=
  ⟨X.opp, opp_at X 1, l_keeps_f X 1, l_keeps_h X 1⟩
theorem keepsAt_zero (h : Compat G X) (i : ℕ) : X.KeepsAt 0 (G.f i) ∧ X.KeepsAt 0 (G.h i) := by
  rcases eq_or_ne i 0 with rfl | hi
  · exact ⟨h.1, h.2.1⟩
  · exact ⟨h.keepsF (finForm_eStar 0) (by simp) (e_ne_zero i) (.inl (by simp [hi.symm])), h.keepsAt_h X hi⟩
theorem keepsAt_V (h : Compat G X) : X.KeepsAt 0 G.V ∧ X.KeepsAt 0 G.V' :=
  ⟨X.opp.keeps_box h.1 h.2.2.1, X.opp.keeps_box h.2.1 h.2.2.2⟩
theorem defect_one_le (G : Member a) (y : M.F) :
    defect (G.f 1) (G.h 1) y ≤ defect (G.f 0) (G.h 0) y + defect G.V G.V' y := by
  rw [f_one_eq, h_one_eq, defect, defect, defect]
  linarith [coneInner_box_superadditive y (G.h 0) G.V, coneInner_box_superadditive y (G.f 0) G.V']
theorem carries_V {d : EDegen a b} {X' : Member b} (h : d.Carries X X') :
    d.fil X.V = X'.V ∧ d.fil X.V' = X'.V' := by
  have f (i) : d.toDegen.fil (X.f i) = X'.f i := (h.F (e_ne_zero i)).symm
  have g (i) : d.toDegen.fil (X.h i) = X'.h i := (h.H (finForm_eStar i)).symm
  constructor
  · rw [V, V, EDegen.fil, degen_box _ (by rw [f, f, X.inner_F_F_eq_zero, X'.inner_F_F_eq_zero]), f, f]
  · rw [V', V', EDegen.fil, degen_box _ (by rw [g, g, X.inner_H_H_eq_zero, X'.inner_H_H_eq_zero]), g, g]
end Members

theorem V_keeps_fib (X : Member a) (t : OnePoint K) : Fil.Keeps X.V X.V' ((cAll X.leg).fib t) := by
  rw [cAll_eq, hC_fib]
  exact hInf_keeps p _ _ t X.opp_V (forall_mem_rationalNodes fun s => by
    rw [onRat_rat]; exact (X.compatible_self.V_keeps_leg s).1)

variable {X G : Member a} {ε : ℝ} {Φ : Fib X ε}
theorem pos_mono {η η' : ℝ} {Z : M.F} (h : Φ.Pos η Z) (le : η ≤ η') : Φ.Pos η' Z := fun hZ =>
  (sub_le_sub_left (mul_le_mul_of_nonneg_right le (nrm_nonneg Z)) _).trans (h hZ)
theorem stable_mono {η η' : ℝ} (h : Φ.Stable η) (le : η ≤ η') : Φ.Stable η' := fun N φ hφ n n' hn hk =>
  (sub_le_sub_left (mul_le_mul_of_nonneg_right le (nrm_nonneg n)) _).trans (h N φ hφ n n' hn hk)
theorem nrm_H₀_le (Φ : Fib X ε) : nrm Φ.H₀ ≤ nrm X.lineStar + ε := by linarith [(abs_le.1 Φ.norm).2]
theorem nrm_b_le (Φ : Fib X ε) : nrm Φ.b ≤ nrm Φ.H₀ := Φ.exch.norm_tailBarycenter_le
theorem norm_planeBarycenter_le (Φ : Fib X ε) : nrm Φ.bl ≤ nrm X.lineStar + ε + (p + 1) / 2 * nrm (X.f 0) := by
  have h := dist_box Φ.b ((((p : ℝ≥0) + 1) / 2) • X.h 0) 0 0
  rw [box_zero, ← nrm, ← nrm, ← nrm, nrm_smul, X.opp.nrm_eq] at h
  push_cast at h
  rw [Fib.bl]
  linarith [nrm_b_le Φ, nrm_H₀_le Φ]

section Pos
variable (hΦ : ∀ Z, Φ.Pos 0 Z)
include hΦ
theorem defect_nonpos {n n' : M.F} (hn : Fil.Opp n n') (h : X.KeepsAt 0 n ∧ X.KeepsAt 0 n')
    (star : ∀ s, Fil.Keeps n n' (X.F (vecAt s))) : defect n n' Φ.H₀ ≤ 0 := by
  have sum : ∑ s, ip (X.F (vecAt s)) n + ∑ s, ip (X.F (vecAt s)) n' = 0 := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_eq_zero fun s _ => (hn.keeps_iff _).1 (star s)
  rw [defect]
  linarith [hΦ n h.1, hΦ n' h.2]
theorem defect_two (hc : Compat X G) : defect (G.f 2) (G.h 2) Φ.H₀ ≤ 0 :=
  defect_nonpos hΦ (opp_at G 2) (keepsAt_zero hc.symm 2) fun s =>
    hc.keepsF (finForm_eStar 2) (by simp) (vecAt_ne_zero s) (.inl (by cases s <;> simp [vecAt]))
theorem defect_V (hc : Compat X G) : defect G.V G.V' Φ.H₀ ≤ 0 :=
  defect_nonpos hΦ G.opp_V (keepsAt_V hc.symm) fun s => (hc.V_keeps_leg s).2.1
end Pos

theorem keepsAt_swap_dual_planeBarycenter {Ψ : Fib X.dual ε} (hΨ : ∀ Z, Ψ.Pos 0 Z) (hc : Compat X G) :
    G.KeepsAt 0 (a.fil (finitarySwap p 0 1) Ψ.bl) := by
  have h := act_keeps a (finitarySwap p 0 1) (Ψ.keeps_b_far hc.dual (defect_two hΨ hc.dual) 0).2
  rw [dual_f, dual_h, swap_f, swap_h, zero_add, Equiv.swap_apply_right] at h
  exact h.symm

end AbcFoundations.JetTheory.FiberCuts
