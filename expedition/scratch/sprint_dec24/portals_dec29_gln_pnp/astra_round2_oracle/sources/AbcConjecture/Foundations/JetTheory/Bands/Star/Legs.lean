module

public import AbcConjecture.Foundations.JetTheory.Bands.MemberOperations

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace AbcFoundations.JetTheory
open HCone Hadamard
variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] {M : FiniteLengthSystem.{0} K} {a : Act (FinitaryGL p) M}

theorem card_nodes : Fintype.card (OnePoint (ZMod p)) = p + 1 :=
  Fintype.card_option.trans (congrArg (· + 1) (ZMod.card p))
theorem exists_two_other (s : OnePoint (ZMod p)) : ∃ t u, s ≠ t ∧ s ≠ u ∧ t ≠ u := by
  classical
  obtain ⟨t, ht, u, hu, h⟩ := Finset.one_lt_card.1 (show 1 < (Finset.univ.erase s).card by
    have := (Fact.out : p.Prime).two_le
    rw [Finset.card_erase_of_mem (Finset.mem_univ s), Finset.card_univ, card_nodes]; omega)
  exact ⟨t, u, (Finset.ne_of_mem_erase ht).symm, (Finset.ne_of_mem_erase hu).symm, h⟩
theorem Act.dist_fil {G : Type} [Group G] (a : Act G M) (g : G) (x y : M.F) :
    dist (a.fil g x) (a.fil g y) = dist x y := (isometry_mapFiltration₃ _ _).dist_eq x y

namespace Member
variable {X Y : Member a}
theorem fil_leg (X : Member a) (g : FinitaryGL p) (s) :
    a.fil g (X.leg s) = (1 / 2 : ℝ≥0) • (X.F (g.1 (vecAt s)) ⊞₂ X.H (coact g (formAt s))) := by
  rw [← X.F_g g _ (vecAt_ne_zero s), ← X.H_g g _ (finForm_formAt s), leg, Act.fil, mapFiltration_smul₃, mapFiltration_box₂]
  rfl
theorem exists_move_leg (s s' : OnePoint (ZMod p)) :
    ∃ g : FinitaryGL p, ∀ X : Member a, a.fil g (X.leg s) = X.leg s' := by
  obtain ⟨t, u, h₁, h₂, h₃⟩ := exists_two_other s
  obtain ⟨t', u', h₁', h₂', h₃'⟩ := exists_two_other s'
  obtain ⟨g, -, π, hs, -, -, -, -, h⟩ := FinitaryGL.exists_nodes h₁ h₂ h₃ h₁' h₂' h₃'
  obtain ⟨⟨r, hr, e⟩, r', hr', e'⟩ := h s
  exact ⟨g, fun X => by rw [fil_leg, e, e', X.F_smul r _ hr, X.H_smul r' _ hr', hs, leg]⟩
theorem dist_leg (X Y : Member a) (s s') : dist (X.leg s) (Y.leg s) = dist (X.leg s') (Y.leg s') := by
  obtain ⟨g, h⟩ := exists_move_leg (a := a) s s'
  rw [← h, ← h, Act.dist_fil]
theorem nrm_leg_sq (X : Member a) (s) : nrm (X.leg s) ^ 2 = nrm (X.f 0) ^ 2 / 2 := by
  classical
  rw [← coneInner_self, X.compatible_self.inner_leg_leg_eq_ite, ite_eq_left rfl, ipL, coneInner_self]
theorem nrm_leg (X : Member a) (s s') : nrm (X.leg s) = nrm (X.leg s') :=
  (sq_eq_sq₀ (nrm_nonneg _) (nrm_nonneg _)).1 (by rw [nrm_leg_sq, nrm_leg_sq])
theorem Compat.inner_leg_leg_eq_half (h : Compat X Y) (s) : ip (X.leg s) (Y.leg s) = ipL X Y / 2 := by
  classical
  rw [h.inner_leg_leg_eq_ite, ite_eq_left rfl]
theorem Compat.inner_leg_leg_eq_zero (h : Compat X Y) (h0 : ipL X Y = 0) (s t) : ip (X.leg s) (Y.leg t) = 0 := by
  classical
  rw [h.inner_leg_leg_eq_ite, h0]
  simp
theorem nrm_V_sq (X : Member a) : nrm X.V ^ 2 = 2 * nrm (X.f 0) ^ 2 := by
  rw [V, nrm_box_sq, X.inner_F_F_eq_zero, X.nrm_F (e_ne_zero 1)]
  ring
theorem inner_leg_half_V_eq_zero (X : Member a) (s) : ip (X.leg s) ((1 / 2 : ℝ≥0) • X.V) = 0 := by
  have h := nrm_box_sq (X.leg s) ((1 / 2 : ℝ≥0) • X.V)
  rw [(X.leg_box_V s).1, X.nrm_F (vecAt_ne_zero s), nrm_leg_sq, nrm_smul, mul_pow, nrm_V_sq] at h
  push_cast at h
  linarith
theorem dist_leg_le (X Y : Member a) (s) :
    dist (X.leg s) (Y.leg s) ≤ (dist (X.f 0) (Y.f 0) + dist (X.h 0) (Y.h 0)) / 2 := by
  have h₁ : dist (X.f 1) (Y.f 1) = dist (X.f 0) (Y.f 0) := by
    have e : (finitarySwap p 0 1).1 (e p 0) = e p 1 := by simp [finitarySwap]
    rw [f, f, ← e, ← X.F_g _ _ (e_ne_zero 0), ← Y.F_g _ _ (e_ne_zero 0), Act.dist_fil]
  have h₂ := dist_box (X.f 1) (X.h 0) (Y.f 1) (Y.h 0)
  rw [dist_leg X Y s OnePoint.infty, leg, leg, HCone.dist_smul]
  change _ * dist (X.f 1 ⊞₂ X.h 0) (Y.f 1 ⊞₂ Y.h 0) ≤ _
  push_cast
  linarith
theorem exists_leg_res (ι : ℕ ↪ ℕ) : ∃ g : FinitaryGL p, ∀ (X : Member a) s, (X.res ι).leg s = a.fil g (X.leg s) := by
  obtain ⟨g, hg⟩ := FinitaryGL.exists_frame (p := p) (n := 2) (fun i => e p (ι i)) (fun i => eStar p (ι i))
    (fun i => finForm_eStar _) fun i j => by simp [Fin.val_inj]
  have h₀ := hg 0
  have h₁ := hg 1
  simp only [Fin.val_zero, Fin.val_one] at h₀ h₁
  have hv : ∀ s, g.1 (vecAt s) = upV ι (vecAt s) := by
    rintro (_ | s)
    · exact h₁.1.trans (up_e ι 1).symm
    · change g.1 (e p 0 + s • e p 1) = upV ι (e p 0 + s • e p 1)
      rw [map_add, map_add, _root_.map_smul, _root_.map_smul, h₀.1, h₁.1, up_e, up_e]
  have hφ : ∀ s, coact g (formAt s) = upF ι (formAt s) := by
    rintro (_ | s)
    · exact h₀.2.trans (extendForm_dualBasis ι 0).symm
    · change coact g (s • eStar p 0 - eStar p 1) = upF ι (s • eStar p 0 - eStar p 1)
      rw [← extendForm_dualBasis] at h₀ h₁
      rw [coact, upF, LinearMap.sub_comp, LinearMap.sub_comp, LinearMap.smul_comp, LinearMap.smul_comp]
      exact congrArg₂ (s • · - ·) h₀.2 h₁.2
  exact ⟨g, fun X s => by rw [fil_leg, hv, hφ]; rfl⟩
end Member

end AbcFoundations.JetTheory
