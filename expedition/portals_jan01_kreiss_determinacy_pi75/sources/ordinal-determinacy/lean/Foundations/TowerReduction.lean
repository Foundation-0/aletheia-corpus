import Foundations.CanonicalModel
import Foundations.Preservation
import Foundations.SupercompactGames

/-! Conditional reduction of the two frozen search interfaces. The
remaining assertion about towers is stated explicitly. The carrier,
the language, the fixed ordinal-set images, all the inner-model
closures and the parameter definitions are derived. -/
namespace UniversalDet.Foundations.Berkeley
noncomputable section
open ZFSet Search.Code Search.Code.Small Successor Forcing
variable {M : Z} {δ : Ord} {s : OrdinaryTower M δ}

def InvarianceAt (s : OrdinaryTower M δ) :=
  Cross.AllHereditary s ∧
  (∀ a ∈ M, a.IsOrdinal → Fixed s a) ∧
  (∀ k, N (s.images k).target = N (extension M (s.filters k))) ∧
  ∀ k, ∃ H, FullCollapse M δ H ∧ N (extension M (s.filters k)) = N H

def InvariantSupply (M : Z) :=
  ∀ δ : Ord, SupercompactIn M δ → ∃ s : OrdinaryTower M δ, InvarianceAt s

def TowerTheorem :=
  ∀ W : Z, ModelsZFC W → (W : Set Z).Countable → UnboundedSupercompacts W → InvariantSupply W

theorem InvarianceAt.comparison (h : InvarianceAt s) : Comparison s := by
  intro k
  obtain ⟨H,t,w⟩ := h.2.2.2 k
  exact ⟨_,t,(h.2.2.1 k).trans w⟩

theorem InvariantSupply.hereditary (h : InvariantSupply M) : Cross.Supply M := by
  intro κ sc
  obtain ⟨t,k⟩ := h _ sc
  exact ⟨_,k.1⟩

theorem canonical_of_supply (m : ModelsZFC M) (cnt : (M : Set Z).Countable)
    (unb : UnboundedSupercompacts M) (h : InvariantSupply M) :
    Canonical M N language := by
  obtain ⟨κ,_,sc⟩ := unb Ordinal.omega0 m.1.omega_mem
  obtain ⟨t,k⟩ := h κ sc
  exact canonical_model m cnt unb h.hereditary sc t k.1.reps k.2.1 k.comparison

theorem at_tower (m : ModelsZFC M) (cnt : (M : Set Z).Countable)
    (unb : UnboundedSupercompacts M) (h : TowerTheorem)
    (sc : SupercompactIn M δ) (v : InvarianceAt s) : PaperAt s N language where
  independent := fun _ a => fixed_inner m cnt unb (h _ m cnt unb).hereditary sc s v.1.reps
    v.2.1 v.comparison a
  target := fun k => describes (target_model m (s.images k)).1
  tower := by
    intro k
    have m' := s.base.zfc (s.gen k) m.2
    have c' := extension_countable cnt (s.filters k)
    have u' := unbounded_preserved s.base (s.gen k) unb
    exact (canonical_of_supply m' c' u' (h _ m' c' u')).toInner
  same := v.2.2.1
  common := by
    intro k
    obtain ⟨H,t,e⟩ := v.2.2.2 k
    exact ⟨_,t,describes (full_collapse_zf m.1 sc.2.1.1 t),e⟩

theorem towers (m : ModelsZFC M) (cnt : (M : Set Z).Countable)
    (unb : UnboundedSupercompacts M) (h : TowerTheorem) :
    ∀ δ, SupercompactIn M δ → ∃ s : OrdinaryTower M δ, PaperAt s N language := by
  intro δ sc
  obtain ⟨s,k⟩ := h _ m cnt unb _ sc
  exact ⟨s,at_tower m cnt unb h sc k⟩

theorem search (m : ModelsZFC M) (cnt : (M : Set Z).Countable)
    (large : UnboundedExtendibles M) (h : TowerTheorem) : Search.Code.Berkeley M N language := by
  have unb := unbounded_supercompacts m.1 large
  exact ⟨canonical_of_supply m cnt unb (h _ m cnt unb),fun _ e =>
    towers m cnt unb h _ (supercompact_of_extendible m.1 e)⟩

open Companion Construction UniversalDet.Bound in
theorem games_of_towers_and_projection (m : ModelsZFC M) (cnt : (M : Set Z).Countable)
    (unb : UnboundedSupercompacts M) (h : TowerTheorem)
    (p : ∀ δ, SupercompactIn M δ → OneSide M δ) :
    Uniform (N M).carrier M ∧ AllGroundGames (N M).carrier M ∧
      Comparisons (N M).carrier M ∧ Tests (N M).carrier M :=
  games_of_comparison_and_projection m cnt unb (canonical_of_supply m cnt unb (h _ m cnt unb))
    (towers m cnt unb h) p

end
end UniversalDet.Foundations.Berkeley
