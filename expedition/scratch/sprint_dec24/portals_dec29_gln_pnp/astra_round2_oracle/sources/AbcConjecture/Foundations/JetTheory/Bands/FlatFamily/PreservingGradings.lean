module

public import AbcConjecture.Foundations.JetTheory.Bands.GradedFiberProperties
public import AbcConjecture.Foundations.JetTheory.Bands.FlatFamily.SmallFrames

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace AbcFoundations.JetTheory.FlatFamily
open HCone Hadamard

variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K]
variable {M : FiniteLengthSystem.{0} K} {a : Act (FinitaryGL p) M} {X G : Member a} {ε : ℝ} (Φ : Fib X ε)

omit [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K] in
theorem keepsAt_of_defect {i : ℕ} {z : M.F} (h : defect (G.f i) (G.h i) z ≤ 0) : G.KeepsAt i z :=
  (opp_at G i).keeps_of_le (neg_nonpos.1 h)
theorem H_move {g : FinitaryGL p} {j : Vec p} (hg : g.1 (e p 0) = j) : a.fil (reidx p shE g) Φ.H₀ = Φ.H j := by
  rw [Φ.H_g _ _ (e_ne_zero 0), hg]
theorem inner_fiber_eq_of_fixed {z : M.F} (hz : ∀ g, a.fil (reidx p shE g) z = z) {j : Vec p} (hj : j ≠ 0) :
    ip (Φ.H j) z = ip Φ.H₀ z := by
  obtain ⟨g, hg⟩ := exists_move hj
  rw [← H_move Φ hg, ← inner_act_act a (reidx p shE g) Φ.H₀ z, hz]
theorem nrm_H {j : Vec p} (hj : j ≠ 0) : nrm (Φ.H j) = nrm Φ.H₀ := by
  obtain ⟨g, hg⟩ := exists_move hj
  rw [← H_move Φ hg, act_nrm]
theorem inner_fiber_barycenter {j : Vec p} (hj : j ≠ 0) : ip (Φ.H j) Φ.b = nrm Φ.b ^ 2 :=
  (inner_fiber_eq_of_fixed Φ Φ.b_fixed hj).trans (Φ.exch.inner_tailBarycenter 0)
theorem inner_barycenter_eq_inner_fiber {z z' : M.F} (hz : ∀ g, a.fil (reidx p shE g) z = z) (hz' : ∀ g, a.fil (reidx p shE g) z' = z')
    (le : ip Φ.b z + ip Φ.b z' ≤ 0) (h : ip Φ.H₀ z + ip Φ.H₀ z' = 0) : ip Φ.b z = ip Φ.H₀ z := by
  have h₁ : ip Φ.H₀ z ≤ ip Φ.b z :=
    Φ.exch.le_inner_tailBarycenter (Eventually.of_forall fun n => (inner_fiber_eq_of_fixed Φ hz (e_ne_zero n)).ge)
  have h₂ : ip Φ.H₀ z' ≤ ip Φ.b z' :=
    Φ.exch.le_inner_tailBarycenter (Eventually.of_forall fun n => (inner_fiber_eq_of_fixed Φ hz' (e_ne_zero n)).ge)
  linarith
theorem mean_b : Φ.b.mean = Φ.H₀.mean := by
  have h : ∀ n, (Φ.H (e p n)).mean = Φ.H₀.mean := fun n => by
    obtain ⟨g, hg⟩ := exists_move (e_ne_zero (p := p) n)
    rw [← H_move Φ hg, act_mean]
  have key : ∀ c : ℝ, c * Φ.H₀.mean ≤ c * Φ.b.mean := fun c => by
    rw [← Fil.inner_const_left c Φ.b, coneInner_comm]
    exact Φ.exch.le_inner_tailBarycenter (Eventually.of_forall fun n => by rw [coneInner_comm, Fil.inner_const_left, h n])
  linarith [key 1, key (-1)]

theorem keeps_H_zero (h : G.KeepsAt 0 Φ.H₀) {j : Vec p} (hj : j ≠ 0) : G.KeepsAt 0 (Φ.H j) := by
  obtain ⟨g, hg⟩ := exists_move hj
  have := act_keeps a (reidx p shE g) h
  rwa [sh_f_zero, sh_h_zero, H_move Φ hg] at this
theorem keeps_b_zero (h : G.KeepsAt 0 Φ.H₀) : G.KeepsAt 0 Φ.b :=
  Φ.exch.tailBarycenter_mem (cconv_keeps (opp_at G 0)) (Eventually.of_forall fun n => keeps_H_zero Φ h (e_ne_zero n))
theorem inner_barycenter_f_zero (h : G.KeepsAt 0 Φ.H₀) : ip Φ.b (G.f 0) = ip Φ.H₀ (G.f 0) :=
  inner_barycenter_eq_inner_fiber Φ (sh_f_zero G) (sh_h_zero G) ((opp_at G 0).ip_add_ip_nonpos _) ((opp_at G 0).par h)

section Far
variable (h : G.KeepsAt 2 Φ.H₀)
include h
theorem keeps_H_far' {j v : Vec p} {ψ : Form p} (hj : j ≠ 0) (hψ : FinForm p ψ) (h0 : ψ j = 0) (hv : ψ v ≠ 0) :
    Fil.Keeps (G.F (upV shE v)) (G.H (upF shE ψ)) (Φ.H j) ∧ ip (Φ.H j) (G.H (upF shE ψ)) = ip Φ.H₀ (G.h 2) := by
  obtain ⟨g, hg₀, hg₁, hg₂⟩ := exists_frame₂ (v := (ψ v)⁻¹ • v) hj hψ h0 (by simp [hv])
  have h₁ := act_keeps a (reidx p shE g) h
  have h₂ := inner_act_act a (reidx p shE g) Φ.H₀ (G.h 2)
  rw [sh_h G g 1, hg₂, H_move Φ hg₀] at h₁ h₂
  rw [sh_f G g 1, hg₁, F_up_norm G hv] at h₁
  exact ⟨h₁, h₂⟩
theorem inner_baseFiber_far : ip Φ.H₀ (G.h 2) = 0 := by
  have key := fun i : ℕ => keeps_H_far' Φ h (v := e p (i + 1)) (e_ne_zero 0) (finForm_eStar (i + 1)) (by simp)
    (by simp)
  simp only [up_e, extendForm_dualBasis] at key
  exact inner_eq_zero_of_frame G (shE.trans shE) (fun i => (key i).1) fun i => (key i).2
theorem keeps_H_far {j v : Vec p} {ψ : Form p} (hj : j ≠ 0) (hψ : FinForm p ψ) (h0 : ψ j = 0) (hv : ψ v ≠ 0) :
    Fil.Keeps (G.F (upV shE v)) (G.H (upF shE ψ)) (Φ.H j) ∧ ip (Φ.H j) (G.H (upF shE ψ)) = 0 :=
  (keeps_H_far' Φ h hj hψ h0 hv).imp_right fun h₁ => h₁.trans (inner_baseFiber_far Φ h)
theorem keeps_b_up {v : Vec p} {ψ : Form p} (hψ : FinForm p ψ) (hv : ψ v ≠ 0) :
    Fil.Keeps (G.F (upV shE v)) (G.H (upF shE ψ)) Φ.b := by
  refine Φ.exch.tailBarycenter_mem (cconv_keeps (opp_up G hψ hv)) ?_
  filter_upwards [hψ.2] with n hn
  exact (keeps_H_far Φ h (e_ne_zero n) hψ hn hv).1
theorem keeps_b_succ (i : ℕ) : G.KeepsAt (i + 1) Φ.b := by
  simpa using keeps_b_up Φ h (v := e p i) (finForm_eStar i) (by simp)
theorem inner_barycenter_up_eq_zero {v : Vec p} {ψ : Form p} (hψ : FinForm p ψ) (hv : ψ v ≠ 0) :
    ip Φ.b (G.F (upV shE v)) = 0 ∧ ip Φ.b (G.H (upF shE ψ)) = 0 := by
  have move : ∀ {v : Vec p} {ψ : Form p}, FinForm p ψ → ψ v ≠ 0 → ip Φ.b (G.H (upF shE ψ)) = ip Φ.b (G.h 1) :=
    fun {v ψ} hψ hv => by
      obtain ⟨g, -, hg⟩ := exists_frame₁ (v := (ψ v)⁻¹ • v) hψ (by simp [hv])
      rw [← inner_act_act a (reidx p shE g) Φ.b (G.h 1), Φ.b_fixed, sh_h G g 0, hg]
  have h₁ : ip Φ.b (G.h 1) = 0 := inner_eq_zero_of_frame G shE (keeps_b_succ Φ h) fun i => by
    simpa using move (v := e p i) (finForm_eStar i) (by simp)
  have h₂ := (opp_up G hψ hv).inner_eq_neg_inner (keeps_b_up Φ h hψ hv)
  rw [move hψ hv, h₁] at h₂ ⊢
  exact ⟨neg_eq_zero.1 h₂.symm, rfl⟩
theorem inner_barycenter_succ_eq_zero (i : ℕ) : ip Φ.b (G.f (i + 1)) = 0 ∧ ip Φ.b (G.h (i + 1)) = 0 := by
  simpa using inner_barycenter_up_eq_zero Φ h (v := e p i) (finForm_eStar i) (by simp)
end Far

end AbcFoundations.JetTheory.FlatFamily
