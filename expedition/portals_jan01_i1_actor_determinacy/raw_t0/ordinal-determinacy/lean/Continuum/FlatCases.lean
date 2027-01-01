import Continuum.FlatOrder
namespace CanonicalContinuum.Flat
noncomputable section
open UniversalDet ZFSet UniversalDet.Iteration UniversalDet.Forcing
open UniversalDet.Search.Code UniversalDet.Search.Code.Collapse
open UniversalDet.Limit.Packing
local notation "Ord" => UniversalDet.Ord
variable {M V K D I J P Q R S A X Y U W G H L F p q r s t a b x y z : Z}
variable {γ ε δ α β η τ : Ord} {ι : Type}
local notation "Γ" => γ.toZFSet
local notation "Δ" => δ.toZFSet
local notation "E₀" => ε.toZFSet


theorem collapse (g : Columns.Ground M γ δ) (l : Order.IsSuccLimit δ) :
    order M γ δ = Columns.order M γ δ := by
  ext p
  rw [Ground.mem g,g.mem]
  refine and_congr_right fun _ => and_congr_right fun _ => and_congr_right fun _ => ?_
  constructor
  · intro f x h
    obtain ⟨a,c,b,k,z,r,e,u⟩ := f x h
    exact ⟨a,c,b,k,z,r,e,(rule_limit l k).mp u⟩
  intro f x h
  obtain ⟨a,c,b,k,z,r,e,u⟩ := f x h
  exact ⟨a,c,b,k,z,r,e,(rule_limit l k).mpr u⟩

theorem binary (g : Columns.Ground M γ (ε+1)) (l : Ordinal.omega0 ≤ ε) :
    order M γ (ε+1) = Binary.conditions M Γ E₀ := by
  ext p
  rw [Ground.mem g,Binary.member]
  constructor
  · intro h
    refine ⟨h.1,?_,h.2.1,h.small g⟩
    intro t ht
    obtain ⟨a,v,b,_,z,_,rfl,r⟩ := h.2.2.2 _ ht
    obtain ⟨k,t⟩ := (rule_succ l).mp r
    exact pair_mem_prod.mpr ⟨pair_mem_prod.mpr ⟨v,k⟩,t⟩
  rintro ⟨hp,h,u,m⟩
  refine ⟨hp,u,Columns.domain_small g.model g.row hp m,?_⟩
  intro t ht
  obtain ⟨x,y,z,k,rfl⟩ := mem_prod.mp (h ht)
  obtain ⟨a,i,b,j,rfl⟩ := mem_prod.mp y
  exact ⟨a,i,b,by rw [Ordinal.toZFSet_add_one]; exact mem_insert_of_mem _ j,
    z,g.model.trans _ (natZ_mem g.model 2) k,rfl,(rule_succ l).mpr ⟨j,k⟩⟩

theorem empty_order (g : Columns.Ground M γ 0) (h : 0 < γ) :
    order M γ 0 = {∅} := by
  ext p
  rw [Ground.mem g,mem_singleton]
  constructor
  · intro k
    ext x
    refine iff_of_false ?_ (notMem_empty _)
    intro a
    obtain ⟨_,_,b,t,_⟩ := k.2.2.2 _ a
    rw [Ordinal.toZFSet_zero] at t
    exact notMem_empty _ t
  rintro rfl
  refine ⟨g.model.empty,fun {_ _ _} h => (notMem_empty _ h).elim,
    ⟨0,h,_,g.model.empty,fun {_ _ _} h => (notMem_empty _ h).elim,?_⟩,
    fun _ a => (notMem_empty _ a).elim⟩
  rintro u ⟨x,t⟩
  exact (notMem_empty _ t).elim

end
end CanonicalContinuum.Flat
