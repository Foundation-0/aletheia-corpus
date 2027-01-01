import Continuum.High
import Foundations.InternalLift
import Foundations.Extendible
import UniversalDet.IterationWitness
namespace CanonicalContinuum.High
open ZFSet UniversalDet UniversalDet.Forcing UniversalDet.Iteration UniversalDet.Search.Code
open CanonicalContinuum.Coding CanonicalContinuum.Matrix
noncomputable section
variable {B M N V P R G D I X Y H L F W A S T K p q r x y z i : Z}
variable {δ α β κ η ζ : UniversalDet.Ord} {j : Z → Z}
local notation "K₀" => κ.toZFSet
open UniversalDet.Foundations UniversalDet.Foundations.Preserve
local notation "E₀" => extension M G

theorem high_lift (b : Base M P R) (g : Generic M P R G)
    (d : ExtendibleIn M κ) (p : P.rank < κ) (r : R.rank < κ)
    (h : κ < α) (c : ExtendibleIn M α) :
    ModelsZF (rankIn E₀ α) ∧ Limit.LiftedWitness E₀ κ α := by
  have s := Magidor.cut b.model (supercompact_of_extendible b.model c)
  have hp := rankIn_iff.mpr ⟨b.order.conditions,p.trans h⟩
  have hr := rankIn_iff.mpr ⟨b.order.order,r.trans h⟩
  obtain ⟨ζ,j,hζ,hj,e,w⟩ := d.2.2 α h c.2.1.1
  have t := rankIn_trans b.model.trans ζ
  have o : j omegaZ = omegaZ := w.1 _ d.1
  have v := e.zf_up s t (o ▸ e.maps s.omega_mem)
  have f := fixes s v e h w.1
  have fp := f P b.order.conditions p
  have fr := f R b.order.order r
  obtain ⟨b₁,g₁⟩ := Preserve.restrict b g s low hp hr
  obtain ⟨b₂,g₂⟩ := Preserve.restrict b g v low (fp ▸ e.maps hp) (fr ▸ e.maps hr)
  have a : SameOrder (rankIn M α) (rankIn M ζ) P R G j :=
    ⟨b₁,b₂,g₁,g₂,e,fp,fr,fun _ k => f _ (b.point k) ((rank_lt_of_mem k).trans p)⟩
  obtain ⟨l,hl,u,_,q⟩ := lift_internal b g c.2.1.1 hζ a hj
  have k : κ.toZFSet ∈ rankIn M α :=
    rankIn_iff.mpr ⟨d.2.1.1,(Ordinal.rank_toZFSet _).trans_lt h⟩
  refine ⟨cut_zf b g s hp hr,ζ,l,b.ground g hζ,hl,u,?_,?_⟩
  · intro ξ i
    exact (q _ (s.trans _ k (Ordinal.toZFSet_mem_toZFSet_iff.mpr i))).trans (w.1 _ i)
  rw [q κ k]
  exact w.2

theorem witnesses (b : Base M P R) (g : Generic M P R G) (large : UnboundedExtendibles M)
    (d : ExtendibleIn M κ) (p : P.rank < κ) (r : R.rank < κ)
    (h : κ < η) (u : η.toZFSet ∈ E₀) : Limit.LiftedWitness E₀ κ η := by
  obtain ⟨α,l,c⟩ := large _ (Successor.old_ordinal b u)
  obtain ⟨s,ζ,j,_,hj,e,w⟩ := high_lift b g d p r (h.trans l) c
  have y := rankIn_iff.mpr ⟨u,(Ordinal.rank_toZFSet _).trans_lt l⟩
  have k := s.trans _ y (Ordinal.toZFSet_mem_toZFSet_iff.mpr h)
  have o := maps_ordinal e s.trans (rankIn_trans (b.zf g).trans ζ) k (isOrdinal_toZFSet _)
  exact restrict_witness (b.zf g) s y hj e
    ⟨w.1,o.mem_trans (Ordinal.toZFSet_mem_toZFSet_iff.mpr l) w.2⟩

theorem preserved (b : Base M P R) (g : Generic M P R G) (large : UnboundedExtendibles M)
    (d : ExtendibleIn M κ) (p : P.rank < κ) (r : R.rank < κ) : ExtendibleIn E₀ κ := by
  have k := b.ground g d.2.1.1
  have lift := fun η => @witnesses M P R G κ η b g large d p r
  refine ⟨d.1,⟨k,?_⟩,lift⟩
  rintro α h ⟨F,hF,f,v⟩
  apply no_cofinal_of_jumps (b.zf g) k lift h hF
  refine ⟨f,?_⟩
  intro x hx
  obtain ⟨ξ,i,rfl⟩ := Ordinal.mem_toZFSet_iff.mp hx
  have t := Ordinal.toZFSet_mem_toZFSet_iff.mpr ((d.2.1.limit b.model d.1.le).succ_lt i)
  obtain ⟨y,hy,z⟩ := v _ t
  exact ⟨_,hy,_,t,z,Ordinal.toZFSet_mem_toZFSet_iff.mpr (Order.lt_succ _)⟩
end
end CanonicalContinuum.High
