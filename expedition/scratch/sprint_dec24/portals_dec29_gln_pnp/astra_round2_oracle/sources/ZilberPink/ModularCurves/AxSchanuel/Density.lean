import Mathlib
import ZilberPink.ModularCurves.AxSchanuel.GoodArcs
import ZilberPink.ModularCurves.JInvariant.Surjectivity

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ZilberPinkModularCurves.I.DenseArcs

open Metric Topology Filter
open scoped MatrixGroups

def Uset {n : ℕ} (X : Setup n) (i : Fin n) : Set ℂ :=
  ⋃ (α : ℂ → Fin n → ℂ) (_ : IsArc X.C α ∧ Good X.α0 α), (fun u => α u i) '' UpperHalfPlaneSet₅

theorem open_not_countable {O : Set ℂ} (hO : IsOpen O) (hne : O.Nonempty) : ¬ O.Countable := by
  intro hc
  obtain ⟨x, hx1, hx2⟩ := (hc.dense_compl ℂ).inter_open_nonempty O hO hne
  exact hx2 hx1

theorem arc_coord_contOn {n : ℕ} (γ : Fin n → SL(2, ℤ)) (P : Piece n) (i : Fin n) :
    ContinuousOn (fun u => arcOf γ P u i) UpperHalfPlaneSet₅ :=
  fun u hu => ((differentiableAt_pi.1 (arc_diffAt γ P hu) i).continuousAt).continuousWithinAt

theorem mobius_one_apply₂ (w : ℂ) : moebiusActionComplex 1 w = w := by simp [moebiusActionComplex]

theorem I2_local (hP4a : ZilberPinkModularCurves.P.P4a) {n : ℕ} (X : Setup n) {i : Fin n} (hi : i ∈ X.C.S)
    {z0 : ℂ} (hz0 : z0 ∈ UpperHalfPlaneSet₅) (hK : z0 ∈ closure (Uset X i)) :
    ∃ ρ > 0, ball z0 ρ ⊆ closure (Uset X i) := by
  obtain ⟨ρ, hρ, 𝓑, hfin, hover, hcov, hsurj⟩ := hP4a n X.C i hi z0 hz0
  obtain ⟨b, hbU, hb⟩ := Metric.mem_closure_iff.1 hK ρ hρ
  have hbU' : b ∈ ⋃ (α : ℂ → Fin n → ℂ) (_ : IsArc X.C α ∧ Good X.α0 α),
      (fun u => α u i) '' UpperHalfPlaneSet₅ := hbU
  obtain ⟨α, ⟨hα, hgood⟩, hbα⟩ := Set.mem_iUnion₂.1 hbU'
  obtain ⟨u1, hu1, rfl⟩ := hbα
  obtain ⟨γ, P, hP, rfl⟩ := hα
  set N : Set ℂ := UpperHalfPlaneSet₅ ∩ (fun u => arcOf γ P u i) ⁻¹' ball z0 ρ with hN
  have hNo : IsOpen N :=
    (arc_coord_contOn γ P i).isOpen_inter_preimage ZilberPinkModularCurves.A.TaylorAndDominanceEstimates.hc_open isOpen_ball
  have hu1N : u1 ∈ N := ⟨hu1, by rw [Set.mem_preimage, mem_ball, dist_comm]; exact hb⟩
  have hFib := coord_fibre γ P hP hi z0
  set O : Set ℂ := N \ {u | u ∈ UpperHalfPlaneSet₅ ∧ arcOf γ P u i = z0} with hO
  have hOunc : ¬ O.Countable := by
    intro hc
    apply open_not_countable hNo ⟨u1, hu1N⟩
    refine (hc.union hFib).mono ?_
    intro u hu
    by_cases h : u ∈ {u | u ∈ UpperHalfPlaneSet₅ ∧ arcOf γ P u i = z0}
    · exact Or.inr h
    · exact Or.inl ⟨hu, h⟩
  have hpt : ∀ u ∈ O, ∃ β ∈ 𝓑, ∃ u' ∈ R, ∃ γ' : Fin n → SL(2, ℤ), γ' i = 1 ∧
      arcOf γ P u = act γ' (β.β u') := by
    intro u hu
    have huH : u ∈ UpperHalfPlaneSet₅ := hu.1.1
    have hne : arcOf γ P u i ≠ z0 := fun h => hu.2 ⟨huH, h⟩
    have hball : dist (arcOf γ P u i) z0 < ρ := hu.1.2
    apply hcov
    · exact Set.mem_univ_pi.1 (arc_mem γ P huH)
    · show modularJTuple₂ (act γ (P.β u)) ∈ X.C.V
      rw [ZilberPinkModularCurves.P.LocalBranches.jInvariantTuple_act ZilberPinkModularCurves.J.J1_holds γ
        (fun k => ZilberPinkModularCurves.P.LocalBranches.beta_mem_Hc P huH k)]
      exact hP.1 u huH
    · exact norm_pos_iff.2 (sub_ne_zero.2 hne)
    · rw [← dist_eq_norm]; exact hball
  have : Countable 𝓑 := hfin.countable.to_subtype
  have : Countable (Matrix (Fin 2) (Fin 2) ℤ) := inferInstanceAs (Countable (Fin 2 → Fin 2 → ℤ))
  have : Countable SL(2, ℤ) := Subtype.countable
  let A : (𝓑 × (Fin n → SL(2, ℤ))) → ℂ → Fin n → ℂ := fun m => arcOf m.2 m.1.1
  have hA : ∀ m, IsArc X.C (A m) := fun m => ⟨m.2, m.1.1, hover _ m.1.2, rfl⟩
  have hloc : ∀ u ∈ O, ∃ m : 𝓑 × (Fin n → SL(2, ℤ)), m.2 i = 1 ∧
      ∃ v ∈ UpperHalfPlaneSet₅, A m v = arcOf γ P u := by
    intro u hu
    obtain ⟨β, hβ, u', hu', γ', hγ', heq⟩ := hpt u hu
    exact ⟨(⟨β, hβ⟩, γ'), hγ', u', R_subset_Hc hu', heq.symm⟩
  obtain ⟨u0, hu0⟩ : O.Nonempty :=
    Set.nonempty_iff_ne_empty.2 fun h => hOunc (h ▸ Set.countable_empty)
  obtain ⟨m0, -⟩ := hloc u0 hu0
  have hex : ∀ u, ∃ m : 𝓑 × (Fin n → SL(2, ℤ)), u ∈ O →
      (m.2 i = 1 ∧ ∃ v ∈ UpperHalfPlaneSet₅, A m v = arcOf γ P u) := by
    intro u
    by_cases h : u ∈ O
    · obtain ⟨m, hm⟩ := hloc u h
      exact ⟨m, fun _ => hm⟩
    · exact ⟨m0, fun h' => absurd h' h⟩
  choose pick hpick using hex
  have hc := ZilberPinkModularCurves.I.I1c_holds n X.C X.α0 (arcOf γ P) ⟨i, hi⟩ ⟨γ, P, hP, rfl⟩ hgood
    (𝓑 × (Fin n → SL(2, ℤ))) A hA ∅ O pick Set.countable_empty (fun u hu => hu.1.1)
    (fun u hu _ => (hpick u hu).2)
  obtain ⟨u, huO, hgu⟩ : ∃ u ∈ O, Good X.α0 (A (pick u)) := by
    by_contra h
    push Not at h
    have hsub : O ⊆ {u | u ∈ O ∧ (arcOf γ P u ∈ (∅ : Set (Fin n → ℂ)) ∨
        ¬ Good X.α0 (A (pick u)))} := fun u hu => ⟨hu, Or.inr (h u hu)⟩
    exact hOunc (hc.mono hsub)
  refine ⟨ρ, hρ, fun w hw => ?_⟩
  by_cases hw0 : w = z0
  · rw [hw0]; exact hK
  · obtain ⟨v, hv, hvw⟩ := hsurj (pick u).1.1 (pick u).1.2 w (norm_pos_iff.2 (sub_ne_zero.2 hw0))
      (by rw [← dist_eq_norm]; exact hw)
    apply subset_closure
    show w ∈ ⋃ (α : ℂ → Fin n → ℂ) (_ : IsArc X.C α ∧ Good X.α0 α), (fun u => α u i) '' UpperHalfPlaneSet₅
    refine Set.mem_iUnion₂.2 ⟨A (pick u), ⟨hA _, hgu⟩, v, hv, ?_⟩
    show moebiusActionComplex ((pick u).2 i) ((pick u).1.1.β v i) = w
    rw [(hpick u huO).1, hvw]
    exact mobius_one_apply₂ w

theorem mem_interior_of (hP4a : ZilberPinkModularCurves.P.P4a) {n : ℕ} (X : Setup n) {i : Fin n} (hi : i ∈ X.C.S)
    {z : ℂ} (hz : z ∈ UpperHalfPlaneSet₅) (hK : z ∈ closure (Uset X i)) : z ∈ interior (closure (Uset X i)) := by
  obtain ⟨ρ, hρ, hball⟩ := I2_local hP4a X hi hz hK
  exact mem_interior.2 ⟨ball z ρ, hball, isOpen_ball, mem_ball_self hρ⟩

end ZilberPinkModularCurves.I.DenseArcs

namespace ZilberPinkModularCurves.I

open ZilberPinkModularCurves.I.DenseArcs

theorem density_of_pointNeighbourhood (hP4a : ZilberPinkModularCurves.P.P4a) : I2 := by
  intro n X i hi
  show UpperHalfPlaneSet₅ ⊆ closure (Uset X i)
  have hsub : closure (interior (closure (Uset X i))) ∩ UpperHalfPlaneSet₅ ⊆ interior (closure (Uset X i)) := by
    rintro z ⟨hz, hzH⟩
    exact mem_interior_of hP4a X hi hzH
      (closure_minimal interior_subset isClosed_closure hz)
  have hI : Complex.I ∈ UpperHalfPlaneSet₅ := by
    show 0 < Complex.I.im
    simp
  have hzH : X.α0.β Complex.I i ∈ UpperHalfPlaneSet₅ := ZilberPinkModularCurves.P.LocalBranches.beta_mem_Hc _ hI i
  have hzU : X.α0.β Complex.I i ∈ Uset X i := by
    show _ ∈ ⋃ (α : ℂ → Fin n → ℂ) (_ : IsArc X.C α ∧ Good X.α0 α), (fun u => α u i) '' UpperHalfPlaneSet₅
    exact Set.mem_iUnion₂.2
      ⟨X.α0.β, ⟨isArc_self X.C X.α0 X.hover, good_self X.α0⟩, Complex.I, hI, rfl⟩
  have hne : (UpperHalfPlaneSet₅ ∩ interior (closure (Uset X i))).Nonempty :=
    ⟨_, hzH, mem_interior_of hP4a X hi hzH (subset_closure hzU)⟩
  exact (ZilberPinkModularCurves.A.TaylorAndDominanceEstimates.hc_preconnected.subset_of_closure_inter_subset isOpen_interior hne
    hsub).trans interior_subset

end ZilberPinkModularCurves.I
