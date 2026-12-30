module

public import AbcConjecture.Foundations.JetTheory.Bands.Star.Legs
public import AbcConjecture.Foundations.Preliminaries.ConeSums.FourPointSums

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace AbcFoundations.JetTheory.MemberOrder
open HCone Hadamard Member
variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] {M : FiniteLengthSystem.{0} K} {a : Act (FinitaryGL p) M} {X Y Z : Member a}

theorem zero_ne_infty : ((0 : ZMod p) : OnePoint (ZMod p)) ≠ OnePoint.infty := OnePoint.coe_ne_infty _
theorem zero_ne_one' : ((0 : ZMod p) : OnePoint (ZMod p)) ≠ (1 : ZMod p) := OnePoint.coe_injective.ne zero_ne_one
theorem infty_ne_one : OnePoint.infty ≠ ((1 : ZMod p) : OnePoint (ZMod p)) := OnePoint.infty_ne_coe _
theorem vecAt_zero : vecAt ((0 : ZMod p) : OnePoint (ZMod p)) = e p 0 := by
  change e p 0 + (0 : ZMod p) • e p 1 = _
  rw [_root_.zero_smul, add_zero]
theorem vecAt_one : vecAt ((1 : ZMod p) : OnePoint (ZMod p)) = e p 0 + e p 1 := by
  change e p 0 + (1 : ZMod p) • e p 1 = _
  rw [_root_.one_smul]
theorem formAt_one : formAt ((1 : ZMod p) : OnePoint (ZMod p)) = eStar p 0 - eStar p 1 := by
  change (1 : ZMod p) • eStar p 0 - eStar p 1 = _
  rw [_root_.one_smul]
theorem H_formAt_zero (X : Member a) : X.H (formAt ((0 : ZMod p) : OnePoint (ZMod p))) = X.h 1 := by
  change X.H ((0 : ZMod p) • eStar p 0 - eStar p 1) = _
  rw [_root_.zero_smul, zero_sub, ← neg_one_smul (ZMod p), X.H_smul _ _ (neg_ne_zero.2 one_ne_zero)]

theorem exists_move_three {s t u s' t' u' : OnePoint (ZMod p)} (h₁ : s ≠ t) (h₂ : s ≠ u) (h₃ : t ≠ u)
    (h₁' : s' ≠ t') (h₂' : s' ≠ u') (h₃' : t' ≠ u') : ∃ g : FinitaryGL p, ∀ X : Member a,
      a.fil g (X.leg s) = X.leg s' ∧ a.fil g (X.leg t) = X.leg t' ∧ a.fil g (X.leg u) = X.leg u' := by
  obtain ⟨g, -, π, hs, ht, hu, -, -, h⟩ := FinitaryGL.exists_nodes h₁ h₂ h₃ h₁' h₂' h₃'
  have move : ∀ (X : Member a) c, a.fil g (X.leg c) = X.leg (π c) := fun X c => by
    obtain ⟨⟨r, hr, e⟩, r', hr', e'⟩ := h c
    rw [fil_leg, e, e', X.F_smul r _ hr, X.H_smul r' _ hr', leg]
  exact ⟨g, fun X => by simp only [move, hs, ht, hu, and_self]⟩
theorem fil_box (g : FinitaryGL p) (x y : M.F) : a.fil g (x ⊞₂ y) = a.fil g x ⊞₂ a.fil g y := mapFiltration_box₂ _ _ x y
theorem inner_fil_fil_finitaryGL (g : FinitaryGL p) (x y : M.F) : ip (a.fil g x) (a.fil g y) = ip x y := inner_mapFiltration₂ _ _ x y

theorem inner_leg_leg_of_ne (h : Compat X Y) {s t} (hst : s ≠ t) : ip (X.leg s) (Y.leg t) = -ipL X Y / 2 := by
  classical
  rw [h.inner_leg_leg_eq_ite, ite_eq_right hst]
theorem par_leg (h : Compat X Y) {s t} (hst : s ≠ t) : Par (Y.leg s) (Y.leg t) (X.leg s) :=
  (Y.leg_opp hst).keeps_iff_par.1 (h.keeps_leg hst).1
theorem par_leg' (h : Compat X Y) {s t} (hst : s ≠ t) : Par (Y.leg s) (Y.leg t) (X.leg t) :=
  (Y.leg_opp hst).keeps_iff_par.1 (h.keeps_leg hst).2
theorem diff_box_leg (h : Compat Z X) {s t} (hst : s ≠ t) : Z.leg s ⊞₂ X.leg t ⊞₂ X.leg s = Z.leg s :=
  Par.cancel (X.leg_opp hst.symm) (par_leg h hst).symm
theorem inner_leg_box_leg (h : Compat Z X) {s t} (hst : s ≠ t) :
    ip (Z.leg s ⊞₂ X.leg t) (X.leg s) = (ipL Z X - ipL X X) / 2 := by
  rw [coneInner_comm, Par.inner_box_of_parallel (X.leg_opp hst.symm) (par_leg h hst).symm (par_leg X.compatible_self hst).symm,
    inner_leg_leg_of_ne X.compatible_self hst, coneInner_comm, h.inner_leg_leg_eq_half]
  ring

def FreeLeg (Z X : Member a) : Prop := ∀ s t u, s ≠ t → s ≠ u → Z.leg s ⊞₂ X.leg t = Z.leg s ⊞₂ X.leg u

theorem leg_box_leg_eq_of_le_memberInner (h : Compat Z X) {s t u} (hst : s ≠ t) (hsu : s ≠ u)
    (hN : -ip (X.leg u) (Z.leg s ⊞₂ X.leg t) ≤ (ipL Z X - ipL X X) / 2) :
    Z.leg s ⊞₂ X.leg t = Z.leg s ⊞₂ X.leg u := by
  have opp := X.leg_opp hsu
  refine opp.cancel ((opp.keeps_iff _).2 (le_antisymm (opp.ip_add_ip_nonpos _) ?_))
    (opp.keeps_box (h.keeps_leg hsu).1 opp.keeps_right) ?_
  · rw [inner_leg_box_leg h hst, coneInner_comm]
    linarith
  · rw [diff_box_leg h hst, diff_box_leg h hsu]

theorem FreeLeg.dual (h : FreeLeg Z X) : FreeLeg Z.dual X.dual := by
  obtain ⟨γ, hγ⟩ := exists_leg_dual (K := K) (p := p)
  intro s t u hst hsu
  simp only [hγ]
  exact h _ _ _ ((MulAction.injective γ).ne hst) ((MulAction.injective γ).ne hsu)

end AbcFoundations.JetTheory.MemberOrder
