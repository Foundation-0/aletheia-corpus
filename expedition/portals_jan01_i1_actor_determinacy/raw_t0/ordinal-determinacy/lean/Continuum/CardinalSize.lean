import Continuum.FreshList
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


/-- The least ordinal admitting an internal partial enumeration. -/
structure Size (B X : Z) (δ : UniversalDet.Ord) : Prop where
  mem : δ.toZFSet ∈ B
  cover : Lists B δ.toZFSet X
  least : ∀ β < δ, ¬ Lists B β.toZFSet X

theorem reverse_list (m : ModelsZF B) (a : I ∈ B) (b : X ∈ B) (r : F ∈ B)
    (g : IsFunc I X F) (u : One I F) : Lists B X I := by
  let H := filterPairs (prod X I) fun x i => pair i x ∈ F
  have e : Expressible (fun _ (v : Option (Option (Option (Fin 1))) → Z) =>
      pair (v none) (v (some none)) ∈ v (some (some (some 0)))) := by firstOrder
  have t := m.product b a
  have q : InModel B (fun _ : Fin 1 => F) := fun _ => r
  have h : H ∈ B := by
    obtain ⟨φ,p⟩ := e
    apply m.filter t _ _ q φ
    exact fun _ j _ k _ w => p _ m.trans (fun _ => False) _ (((q.cons (m.trans _ t w)).cons j).cons k)
  refine ⟨H,h,?_,?_⟩
  · intro x i j w z
    have l := pair_filterPairs.mp w
    have s := pair_filterPairs.mp z
    exact u _ (pair_mem_prod.mp l.1).2 _ (pair_mem_prod.mp s.1).2 _ l.2 s.2
  intro i hi
  obtain ⟨y,v,k⟩ := (isFunc_iff.mp g).2.2 _ hi
  exact ⟨_,v,pair_filterPairs.mpr ⟨pair_mem_prod.mpr ⟨v,hi⟩,k⟩⟩

theorem size_exists (m : ModelsZFC B) (b : X ∈ B) (n : X.Nonempty) :
    ∃ δ, Size B X δ := by
  have a : ∃ δ : UniversalDet.Ord, δ.toZFSet ∈ B ∧ Lists B δ.toZFSet X := by
    obtain ⟨β,h,l⟩ := larger m.1 b
    by_contra v
    have k (i) (u : i ∈ β.toZFSet) : ¬ Lists B i X := by
      obtain ⟨γ,_,rfl⟩ := Ordinal.mem_toZFSet_iff.mp u
      exact fun r => v ⟨_,m.1.trans _ h u,r⟩
    have e : UniqueValues (∅ : Z) := fun _ _ _ s => (notMem_empty _ s).elim
    obtain ⟨F,r,g,u,_⟩ := build_list m h b n (isOrdinal_toZFSet _) m.1.empty e k
    exact l (reverse_list m.1 h b r g u)
  obtain ⟨δ,⟨h,l⟩,k⟩ := (wellFounded_lt : WellFounded ((· < ·) : UniversalDet.Ord → _ → Prop)).has_min
    {δ | δ.toZFSet ∈ B ∧ Lists B δ.toZFSet X} a
  exact ⟨δ,h,l,fun β t v => k β ⟨low m.1 h t,v⟩ t⟩

namespace Size
variable (d : Size B X δ)
include d

theorem cardinal (m : ModelsZF B) (a : X ∈ B) : CardinalIn B δ := by
  refine ⟨d.mem,?_⟩
  intro β h
  rintro ⟨F,k,g,c⟩
  have v : Lists B β.toZFSet D₁ := ⟨F,k,isFunc_unique g,c⟩
  exact d.least _ h (v.chain d.cover m (low m d.mem h) d.mem a)

theorem bijection (m : ModelsZFC B) (a : X ∈ B) (n : X.Nonempty) :
    ∃ F ∈ B, Approx.Surjects D₁ X F ∧ One D₁ F := by
  obtain ⟨f,h,u,s⟩ := d.cover
  have b (i) (hi : i ∈ D₁) : ¬ Lists B i X := by
    obtain ⟨β,l,rfl⟩ := Ordinal.mem_toZFSet_iff.mp hi
    exact d.least _ l
  obtain ⟨F,k,g,v,w⟩ := build_list m d.mem a n (isOrdinal_toZFSet _) h u b
  exact ⟨_,k,⟨g,w s⟩,v⟩

end Size
end
end CanonicalContinuum.Collapse
