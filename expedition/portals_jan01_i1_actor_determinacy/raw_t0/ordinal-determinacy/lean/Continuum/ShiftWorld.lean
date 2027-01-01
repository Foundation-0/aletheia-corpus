import Continuum.ShiftLinked

namespace CanonicalContinuum.Flat.Shift
noncomputable section
open UniversalDet UniversalDet.Iteration UniversalDet.Iteration.Frame ZFSet Order
local notation "Ord" => UniversalDet.Ord
open UniversalDet.Forcing UniversalDet.Search.Code UniversalDet.Limit
open UniversalDet.Limit.Family (carrier relation)
open CanonicalContinuum.Long (Restores)
variable {M V U G H X P R D F B : Z} {φ ψ : Form (Fin 1)}
variable {α β γ δ ε τ ρ κ i j k : Ord}
local notation "S₀" => stages φ M
local notation "W₀" => extension M G

def world (φ : Form (Fin 1)) (M G : Z) (i : Ord) :=
  extension M (G ∩ (stages φ M i).P)

/- Adapt the restriction calculation in Long.prefix_filter. -/
theorem prefix_filter (w : Restores (pres φ) U M G P R) (k : i.toZFSet ∈ M) :
    Forcing.Generic M (S₀ i).P (S₀ i).R (G ∩ (S₀ i).P) ∧ G ∩ (S₀ i).P ∈ W₀ := by
  have s := system φ w.basis w.count
  obtain ⟨rfl,rfl⟩ := s.same w.present.union (Limit.laws w.present.order)
  have u := w.present
  have g := (s.projection k).generic u.trans u.sep u.order
    (show M ⊆ U from fun _ h => u.trans _ u.ground h) u.generic
  obtain ⟨β,l,A,_,_,v,_⟩ := w.cuts _ k
  have x : G ∩ (S₀ i).P = (G ∩ A) ∩ (S₀ i).P := by
    ext p
    simp only [mem_inter]
    exact ⟨fun h => ⟨⟨h.1,s.before v l h.2⟩,h.2⟩,fun h => ⟨h.1.1,h.2⟩⟩
  refine ⟨g,?_⟩
  rw [x]
  exact w.zfc.1.intersection (Successor.filter_in u v)
    (u.sub (s.fields k).1)


variable (w : Restores (pres φ) U M G P R)
include w

theorem world_model (h : i.toZFSet ∈ M) : ModelsZF (world φ M G i) :=
  (built_at φ w.basis w.count h).valid.ctx.base.zf (prefix_filter w h).1

theorem world_in (h : i.toZFSet ∈ M) : world φ M G i ⊆ W₀ :=
  evaluations_subset (eval_extension _ _) w.zfc.1 w.present.sub (prefix_filter w h).2

theorem world_up (h : i.toZFSet ∈ M) : M ⊆ world φ M G i :=
  (built_at φ w.basis w.count h).valid.ctx.base.ground (prefix_filter w h).1

theorem restrict (h : k.toZFSet ∈ M) (l : i < k) :
    (G ∩ (S₀ k).P) ∩ (S₀ i).P = G ∩ (S₀ i).P := by
  have a := (system φ w.basis w.count).nested i k l h
  ext x
  rw [mem_inter,mem_inter,mem_inter]
  exact ⟨fun z => ⟨z.1.1,z.2⟩,fun z => ⟨⟨z.1,a.proj.sub z.2⟩,z.2⟩⟩

theorem appears (h : i.toZFSet ∈ M) (x : X ∈ W₀) :
    ∃ j > i, j.toZFSet ∈ M ∧ X ∈ world φ M G j := by
  have s := system φ w.basis w.count
  obtain ⟨rfl,rfl⟩ := s.same w.present.union (Limit.laws w.present.order)
  obtain ⟨z,y,rfl⟩ := (eval_extension _ _ _).mp x
  have r : (max i z.rank).toZFSet ∈ M := by
    rcases le_total i z.rank with a|a
    · rw [max_eq_right a]; exact w.basis.model.rankOrdinal y
    rw [max_eq_left a]; exact h
  obtain ⟨j,l,_,_,_,d,_⟩ := w.cuts _ r
  have agree (p) (a : p ∈ rankIn M j) : p ∈ G ↔ p ∈ G ∩ (S₀ j).P := by
    rw [mem_inter,and_iff_left_of_imp]
    exact fun k => s.below d.high (w.present.generic.cond _ k) (rankIn_iff.mp a).2
  exact ⟨j,(max_lt_iff.mp l).1,d.high,(eval_extension _ _ _).mpr ⟨z,y,
    (val_restrict (rankIn_trans w.basis.model.trans j) agree _
      (rankIn_iff.mpr ⟨y,(max_lt_iff.mp l).2⟩)).symm⟩⟩

end
end CanonicalContinuum.Flat.Shift
