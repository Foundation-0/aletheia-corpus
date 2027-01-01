import Continuum.CollapseClosed
namespace CanonicalContinuum.Collapse
open ZFSet UniversalDet UniversalDet.Forcing UniversalDet.Iteration UniversalDet.Search.Code
open UniversalDet.Search.Code.Collapse UniversalDet.Limit.Packing
open CanonicalContinuum.Definition CanonicalContinuum.Matrix
noncomputable section
variable {B M V P R G D I X Y H L F W A S T K p q r x y z i j a b : Z}
variable {ι δ α κ : UniversalDet.Ord}
local notation "L₁" => ι.toZFSet
local notation "D₁" => δ.toZFSet

local notation "P₀" => conditions B L₁ D₁
local notation "R₀" => reverse P₀

open CanonicalContinuum.Cone
variable {f : Z → Z} {C k : Z}

structure Exchange (B L S : Z) : Prop where
  internal : S ∈ B
  acts : IsFunc L L S
  symm : ∀ i j, pair i j ∈ S → pair j i ∈ S

def Switch (A F i j : Z) :=
  (i ∈ A ∧ pair i j ∈ F) ∨ (j ∈ A ∧ pair j i ∈ F) ∨
  (i = j ∧ i ∉ A ∧ ∀ x ∈ A, pair x i ∉ F)

def swapGraph (L A F : Z) := filterPairs (prod L L) (Switch A F)
local notation "Φ" => graphOn L f
local notation "S₀" => swapGraph L A Φ

theorem switch_iff : pair i j ∈ S₀ ↔ (i ∈ L ∧ j ∈ L) ∧ Switch A Φ i j := by
  rw [swapGraph,pair_filterPairs,pair_mem_prod]

theorem symmetric (h : Switch A F i j) : Switch A F j i := by
  rcases h with v|v|⟨rfl,a,b⟩
  · exact .inr (.inl v)
  · exact .inl v
  exact .inr (.inr ⟨rfl,a,b⟩)

namespace Switch
variable (d : Listing B L C f) (a₀ : A ∈ L) (sep : ∀ j ∈ C, j ∉ A)
include d a₀ sep

theorem unique (v : Switch A Φ i j) (w : Switch A Φ i k) : j = k := by
  have h (y) (b : y ∈ A) := d.ord.isTransitive _ a₀ b
  have no (x y) (u : x ∈ A) (r : pair x y ∈ Φ) : y ∉ A :=
    sep _ ((pair_graphOn.mp r).2.symm ▸ d.maps _ (h _ u))
  rcases v with ⟨b,p⟩|⟨b,p⟩|⟨rfl,b,p⟩ <;>
    rcases w with ⟨c,q⟩|⟨c,q⟩|⟨rfl,c,q⟩
  · exact (pair_graphOn.mp p).2.trans (pair_graphOn.mp q).2.symm
  · exact (no _ _ c q b).elim
  · exact (c b).elim
  · exact (no _ _ b p c).elim
  · exact d.inj (h _ b) (h _ c) ((pair_graphOn.mp p).2.symm.trans (pair_graphOn.mp q).2)
  · exact (q _ b p).elim
  · exact (b c).elim
  · exact (p _ c q).elim
  · rfl

theorem exchange : Exchange B L S₀ := by
  have m := d.model
  have e : Expressible (fun _ (v : Option (Option (Option (Fin 2))) → Z) =>
    Switch (v (some (some (some 0)))) (v (some (some (some 1)))) (v (some none)) (v none)) := by
    unfold Switch
    firstOrder
  have p : InModel B ![A,Φ] := by
    intro x; fin_cases x; exact m.trans _ d.dom a₀; exact d.graph
  have u : S₀ ∈ B := by
    obtain ⟨φ,t⟩ := e
    have b := m.product d.dom d.dom
    apply m.filter b _ _ p φ
    exact fun _ v _ w _ l => t _ m.trans (fun _ => False) _
      (((p.cons (m.trans _ b l)).cons v).cons w)
  have total (x) (hx : x ∈ L) : ∃ y ∈ L, Switch A Φ x y := by
    by_cases b : x ∈ A
    · exact ⟨_,d.mem hx,.inl ⟨b,pair_graphOn.mpr ⟨hx,rfl⟩⟩⟩
    by_cases c : ∃ y ∈ A, pair y x ∈ Φ
    · obtain ⟨y,i,j⟩ := c
      exact ⟨_,d.ord.isTransitive _ a₀ i,.inr (.inl ⟨i,j⟩)⟩
    exact ⟨_,hx,.inr (.inr ⟨rfl,b,fun _ i j => c ⟨_,i,j⟩⟩)⟩
  refine ⟨u,⟨by unfold swapGraph filterPairs; exact sep_subset,?_⟩,?_⟩
  · intro x hx
    obtain ⟨y,a,q⟩ := total x hx
    exact ⟨_,switch_iff.mpr ⟨⟨hx,a⟩,q⟩,fun _ k => unique d a₀ sep (switch_iff.mp k).2 q⟩
  intro i j h
  obtain ⟨⟨a,b⟩,k⟩ := switch_iff.mp h
  exact switch_iff.mpr ⟨⟨b,a⟩,symmetric k⟩

end Switch

theorem exchange_away (m : ModelsZFC B) (l : Omega.Big B ι) (u : A ∈ L₁) :
    ∃ S, Exchange B L₁ S ∧ ∀ i ∈ A, ∀ j, pair i j ∈ S → j ∉ A := by
  obtain ⟨α,h,rfl⟩ := Ordinal.mem_toZFSet_iff.mp u
  obtain ⟨f,d⟩ := listing m l (l.tail m.1 h)
  have a := Ordinal.toZFSet_mem_toZFSet_iff.mpr h
  have s (y) (b : y ∈ Omega.tail ι α) := mem_asymm (mem_sep.mp b).2
  have e := Switch.exchange d a s
  refine ⟨_,e,?_⟩
  intro i v j w
  have hi := d.ord.isTransitive _ a v
  have k := d.maps _ hi
  have p := d.mem hi
  have r := (switch_iff (A := α.toZFSet) (f := f)).mpr ⟨⟨hi,p⟩,.inl ⟨v,pair_graphOn.mpr ⟨hi,rfl⟩⟩⟩
  exact (isFunc_unique e.acts w r).symm ▸ s _ k

end
end CanonicalContinuum.Collapse
