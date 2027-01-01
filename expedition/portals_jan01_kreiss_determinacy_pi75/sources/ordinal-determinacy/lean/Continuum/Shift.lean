import Continuum.Swap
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

def shift (L D S p : Z) := filterPairs (prod L D) fun i y =>
  ∃ j ∈ L, pair j i ∈ S ∧ pair j y ∈ p

theorem shift_iff :
    pair i y ∈ shift L D S p ↔ (i ∈ L ∧ y ∈ D) ∧ ∃ j ∈ L, pair j i ∈ S ∧ pair j y ∈ p := by
  rw [shift,pair_filterPairs,pair_mem_prod]

theorem shift_sub : shift L D S p ⊆ prod L D := by unfold shift filterPairs; exact sep_subset

theorem shift_mono (u : p ⊆ q) : shift L D S p ⊆ shift L D S q := by
  intro z h
  obtain ⟨i,_,y,_,rfl⟩ := mem_prod.mp (shift_sub h)
  obtain ⟨v,j,b,r,k⟩ := shift_iff.mp h
  exact shift_iff.mpr ⟨v,_,b,r,u k⟩

namespace Exchange
variable (s : Exchange B L S)
include s
local notation "τ" => shift L D S

theorem internal_shift (m : ModelsZF B) (l : L ∈ B) (d : D ∈ B) (k : p ∈ B) : τ p ∈ B := by
  have e : Expressible (fun _ (v : Option (Option (Option (Fin 3))) → Z) =>
      ∃ j ∈ v (some (some (some 0))),
        pair j (v (some none)) ∈ v (some (some (some 1))) ∧
        pair j (v none) ∈ v (some (some (some 2)))) := by firstOrder
  have t : InModel B ![L,S,p] := by
    intro i; fin_cases i; exact l; exact s.internal; exact k
  have b := m.product l d
  obtain ⟨φ,h⟩ := e
  apply m.filter b _ _ t φ
  exact fun _ u _ v _ w => h _ m.trans (fun _ => False) _ (((t.cons (m.trans _ b w)).cons u).cons v)

theorem functional (v : UniqueValues p) : UniqueValues (τ p) := by
  intro i x y a b
  obtain ⟨_,j,_,w,h⟩ := shift_iff.mp a
  obtain ⟨_,k,_,u,z⟩ := shift_iff.mp b
  obtain rfl := isFunc_unique s.acts (s.symm _ _ w) (s.symm _ _ u)
  exact v h z

theorem twice (h : p ⊆ prod L D) : τ (τ p) = p := by
  ext z
  constructor
  · intro k
    obtain ⟨i,_,y,_,rfl⟩ := mem_prod.mp (shift_sub k)
    obtain ⟨_,j,_,w,v⟩ := shift_iff.mp k
    obtain ⟨_,r,_,b,q⟩ := shift_iff.mp v
    obtain rfl := isFunc_unique s.acts w (s.symm _ _ b)
    exact q
  intro k
  obtain ⟨i,hi,y,hy,rfl⟩ := mem_prod.mp (h k)
  obtain ⟨j,hj,u⟩ := (isFunc_iff.mp s.acts).2.2 _ hi
  exact shift_iff.mpr ⟨⟨hi,hy⟩,_,hj,s.symm _ _ u,shift_iff.mpr ⟨⟨hj,hy⟩,_,hi,u,k⟩⟩

theorem order (h : p ⊆ prod L D) (k : q ⊆ prod L D) : τ p ⊆ τ q ↔ p ⊆ q := by
  refine ⟨fun e => ?_,shift_mono⟩
  have v := shift_mono (S := S) (L := L) (D := D) e
  rwa [s.twice h,s.twice k] at v

end Exchange

namespace Context
variable (c : Context B ι δ) (s : Exchange B ι.toZFSet S)
include c s
local notation "σ" => shift L₁ D₁ S

theorem mapped (h : p ∈ P₀) : σ p ∈ P₀ := by
  obtain ⟨⟨_,b⟩,v,a,k,r⟩ := mem.mp h
  have m := c.model.1
  refine mem.mpr ⟨⟨shift_sub,s.internal_shift m c.row c.target b⟩,s.functional v,?_⟩
  obtain ⟨α,l,rfl⟩ := Ordinal.mem_toZFSet_iff.mp k
  have w := take_mem m (c.regular.low m l) s.internal
  obtain ⟨β,hb,u⟩ := c.regular.reg _ l _ w
    (take_function s.acts ((isOrdinal_toZFSet ι).isTransitive _ k))
  have d := (c.regular.limit m).succ_lt hb
  refine ⟨_,Ordinal.toZFSet_mem_toZFSet_iff.mpr d,?_⟩
  intro i hi y hy t
  obtain ⟨_,j,hj,q,f⟩ := shift_iff.mp t
  have a := r _ hj _ hy f
  have st := u _ a _ (take_pair.mpr ⟨q,a⟩)
  have le := (((isOrdinal_toZFSet ι).mem hi).subset_iff_eq_or_mem (isOrdinal_toZFSet β)).mp st
  rw [Order.succ_eq_add_one,Ordinal.toZFSet_add_one,mem_insert_iff]
  exact le

end Context
end
end CanonicalContinuum.Collapse
