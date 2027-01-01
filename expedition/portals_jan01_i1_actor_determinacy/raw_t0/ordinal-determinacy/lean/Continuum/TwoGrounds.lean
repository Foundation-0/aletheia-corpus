import Continuum.LadderInput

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

variable {τ : Ord}

structure Prepared (W K : Z) (ρ τ : Ord) : Prop extends LadderInput W K ρ τ where
  count : (K : Set Z).Countable
  basis : Basis K
  ranks : RankLinks K.rank K (Adequate W K)

theorem prepare (w : Referee.ListsFrom (Long.listModel W ρ) W ρ)
    (cnt : (W : Set Z).Countable) (h : Supply W) (p : Long.widthAt W high ρ)
    (u : τ.toZFSet ∈ W)
    (g : ∀ i : Ord, i.toZFSet ∈ W →
      Long.Graphs W (Berkeley.N W).carrier (Long.listModel W ρ) ρ τ i) :
    Prepared W (Long.listModel W ρ) ρ τ := by
  have k : LadderInput W (Long.listModel W ρ) ρ τ :=
    ⟨lists_world w p,h,w.sub w.width,u,g⟩
  exact ⟨k,cnt.mono (fun _ z => w.sub z),⟨w.ground,w.dc,k.seed⟩,k.links⟩

theorem two_grounds (v : ModelsZFC W) (cnt : (W : Set Z).Countable) (h : Supply W)
    (a : Limit.Packing.Next W Ordinal.omega0 α) (b : Limit.Packing.Next W α β) :
    ∃ τ, Prepared W (Long.listModel W α) α τ ∧ Prepared W (Long.listModel W β) β τ := by
  have m : UnboundedExtendibles W := by
    intro i x
    obtain ⟨δ,k,y,_⟩ := h _ x
    exact ⟨δ,k,y.2⟩
  obtain ⟨τ,u,z⟩ := Long.both_graphs v cnt m a b
  obtain ⟨w,r⟩ := Long.list_models v a b
  exact ⟨τ,prepare w cnt h (high := false) ⟨α,β,a,b,rfl⟩ u (fun i k => (z i k).1),
    prepare r cnt h (high := true) ⟨α,β,a,b,rfl⟩ u (fun i k => (z i k).2)⟩

end
end CanonicalContinuum.Reuse
