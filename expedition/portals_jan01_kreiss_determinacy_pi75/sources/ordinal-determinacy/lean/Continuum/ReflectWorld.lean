import Continuum.ImageCut

/- Reflect to the parameter-free inner world before restricting the graph. -/
namespace CanonicalContinuum.Reuse
noncomputable section
open UniversalDet ZFSet UniversalDet.Forcing UniversalDet.Iteration UniversalDet.Limit
local notation "Ord" => UniversalDet.Ord
variable {s : Forcing.Presentation} {M N U D W P R A S t X Y z G H : Z}
    {B : Ord → Prop} {α η δ b jmp d : Ord} {j : Z → Z}
local notation "V₁" => extension D G

open UniversalDet.Foundations UniversalDet.Foundations.Preserve

variable {ι : Type} {n : ℕ} {ρ ν β κ : Ord}

open UniversalDet.Search.Code
variable {L : Language} {E : Expanded} {K : Z} {high : Bool}

theorem restrict_map (h : Search.Code.Describes L M E)
    (g : Search.Code.Describes L N ⟨K,E.predicate⟩)
    (e : Elementary (fun _ => False) M N j) :
    Elementary E.predicate E.carrier K j := by
  constructor
  · intro x k
    have w := h.sub k
    exact (g.inside _ (e.maps w)).mp ((e.2 1 L.inside (fun _ => x)
      (fun _ => w)).mp ((h.inside x w).mpr k))
  intro n φ v u
  have a : InModel M v := fun i => h.sub (u i)
  exact (Language.holds_restrict h φ v a).symm.trans
    ((e.2 n (L.restrict φ) v a).trans
      (Language.holds_restrict g φ _ (fun i => e.maps (a i))))

theorem sub_cut (h : Search.Code.Describes L W E)
    (e : Elementary (fun _ => False) (rankIn W b) W id) :
    Search.Code.Describes L (rankIn W b) ⟨rankIn E.carrier b,E.predicate⟩ := by
  refine ⟨fun _ k => rankIn_iff.mpr ⟨h.sub (rankIn_iff.mp k).1,(rankIn_iff.mp k).2⟩,?_,?_⟩
  · intro x k
    exact (e.2 1 L.inside (fun _ => x) (fun _ => k)).trans
      ((h.inside x (rankIn_iff.mp k).1).trans
        ⟨fun y => rankIn_iff.mpr ⟨y,(rankIn_iff.mp k).2⟩,fun y => (rankIn_iff.mp y).1⟩)
  intro x k
  exact (e.2 1 L.flagged (fun _ => x) (fun _ => k)).trans
    (h.flagged x (rankIn_iff.mp k).1)

theorem inner (h : Search.Code.Describes L W E)
    (i : Elementary (fun _ => False) (rankIn W b) W id)
    (e : Elementary (fun _ => False) (rankIn W b) W j) :
    Elementary E.predicate (rankIn E.carrier b) E.carrier j :=
  restrict_map (K := E.carrier) (sub_cut h i) h e

theorem list_definition (m : ModelsZF W) (p : Long.widthAt W high ρ) :
    ∃ L, Search.Code.Describes L W (Long.bare (Long.listModel W ρ)) := by
  obtain ⟨φ,t⟩ := Long.width_definition high
  exact ⟨⟨φ,.pred 0⟩,Long.subset,t _ m _ p,fun _ _ => Iff.rfl⟩

end
end CanonicalContinuum.Reuse
