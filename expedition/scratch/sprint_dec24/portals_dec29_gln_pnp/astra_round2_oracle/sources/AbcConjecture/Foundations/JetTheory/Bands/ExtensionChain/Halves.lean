module

public import AbcConjecture.Foundations.JetTheory.Bands.Degenerations
import AbcConjecture.Foundations.JetTheory.Bands.FlatFamily.SmallFrames
import AbcConjecture.Foundations.Preliminaries.Filtrations.StepAdditivity

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace AbcFoundations.JetTheory.OnObject
open HCone Hadamard

variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] {M N : FiniteLengthSystem.{0} K} {a : Act (FinitaryGL p) M} {b : Act (FinitaryGL p) N}
open Member FlatFamily

theorem inner_nonneg_of_mean_zero_of_steps {L : Type*} [RkLat L] {x y : Fil L} (hx : x.mean = 0)
    (h : ∀ t, 0 ≤ ip (Fil.ind (y.step t)) x) : 0 ≤ ip y x := by
  rw [Fil.inner_eq_integral_steps₂]
  exact integral_nonneg fun t => by simpa only [hx, ite_self, sub_zero, Pi.zero_apply] using h t

theorem exists_half_map (Q : Half a) (i : EquivariantHom a b) : ∃ Q' : Half b, ∀ v, Q'.F v = i.fil (Q.F v) :=
  ⟨{ F v := i.fil (Q.F v)
     F_g g d hd := by rw [← i.fil_act, Q.F_g g d hd]
     F_smul c d hc := by rw [Q.F_smul c d hc]
     mean := (mean_mapFiltration₂ _ _ _).trans Q.mean
     inner_F_F_eq_zero := (inner_mapFiltration₂ _ _ _ _).trans Q.inner_F_F_eq_zero
     flatF := by simp only [EquivariantHom.fil, ← mapFiltration_box₂, Q.flatF] }, fun _ => rfl⟩

theorem exists_fix_eStar_one {v : Vec p} {ψ : Form p} (hv : eStar p 1 v = 0) (hψ : FinForm p ψ) (h : ψ v = 1) :
    ∃ g : FinitaryGL p, g.1 (e p 0) = v ∧ coact g (eStar p 0) = ψ ∧ coact g (eStar p 1) = eStar p 1 := by
  obtain ⟨g, hg⟩ := FinitaryGL.exists_frame ![v, e p 1 - ψ (e p 1) • v] ![ψ, eStar p 1]
    (by simp [Fin.forall_fin_two, hψ, finForm_eStar]) (by simp [Fin.forall_fin_two, h, hv])
  exact ⟨g, (hg 0).1, (hg 0).2, (hg 1).2⟩

theorem keeps_of_fixed (X : Member a) {z : M.F} (hz : ∀ g, coact g (eStar p 1) = eStar p 1 → a.fil g z = z)
    (h : X.KeepsAt 0 z) {v ψ} (hv : eStar p 1 v = 0) (hψ : FinForm p ψ) (h' : ψ v ≠ 0) :
    Fil.Keeps (X.F v) (X.H ψ) z := by
  obtain ⟨g, h₀, h₁, h₂⟩ := exists_fix_eStar_one (v := (ψ v)⁻¹ • v) (by simp [hv]) hψ (by simp [h'])
  have := act_keeps a g h
  rwa [hz g h₂, X.F_g g _ (e_ne_zero 0), X.H_g g _ (finForm_eStar 0), h₀, X.F_smul _ _ (inv_ne_zero h'),
    show eStar p 0 ∘ₗ _ = ψ from h₁] at this

theorem half_fixed (Q : Half a) (g : FinitaryGL p) (hg : coact g (eStar p 1) = eStar p 1) :
    (a.comp (tau p)).fil g (Q.F (e p 1)) = Q.F (e p 1) := by
  rw [Act.comp_fil, Q.F_g _ _ (e_ne_zero 1), ← toVec_eStar, tau_toVec g (finForm_eStar 1), hg]

end AbcFoundations.JetTheory.OnObject
