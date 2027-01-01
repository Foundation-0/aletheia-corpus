import Continuum.MixedDetection
namespace CanonicalContinuum.Long
noncomputable section
open ZFSet UniversalDet UniversalDet.Search.Code UniversalDet.Search.Code.Small
open UniversalDet.Forcing UniversalDet.Iteration UniversalDet.Successor
variable {s₀ s₁ : Presentation} {U D G H P R Q T X A Y S : Z} {δ α β η : UniversalDet.Ord}
open UniversalDet.Foundations UniversalDet.Foundations.Berkeley

theorem Restores.algebra (w : Restores s₀ U D G P R) (η : UniversalDet.Ord) :
    Measure.Algebra (N (extension D G)).carrier η.toZFSet (sets (extension D G) η.toZFSet) := by
  have m := w.zfc
  have cnt := extension_countable w.count G
  have high := unbounded_supercompacts m.1 w.large
  have supply := Concrete.tower_theorem _ m cnt high
  obtain ⟨δ,_,sc⟩ := high _ (m.1.rankOrdinal m.1.empty)
  obtain ⟨s,k⟩ := supply δ sc
  exact algebra_at m cnt high supply.hereditary sc s k.1.reps k.2.1 k.comparison η

namespace Linked
variable (c : Linked s₀ s₁ U D G P R H Q T)
local notation "L₁" => extension D G
local notation "L₂" => extension D H
local notation "I₀" => η.toZFSet
include c

theorem carry (h : I₀ ∈ D) (s : S ∈ sets L₁ I₀) : S ∈ sets L₂ I₀ ∧ S ∈ D := by
  obtain ⟨hs,sub⟩ := (c.left.algebra η S).mp s
  obtain ⟨β,l,e,_⟩ := c.simultaneous η h
  have he := c.left.present.ordinals (e.large c.left.present.generic).2.1.1
  obtain ⟨δ,k,r,q⟩ := c.simultaneous β he
  have ne : β.toZFSet.Nonempty := ⟨_,Ordinal.toZFSet_mem_toZFSet_iff.mpr l⟩
  have low : β.toZFSet.rank < δ := by rwa [Ordinal.rank_toZFSet]
  have upper : S ⊆ β.toZFSet := fun _ x =>
    (isOrdinal_toZFSet β).isTransitive _ (Ordinal.toZFSet_mem_toZFSet_iff.mpr l) (sub x)
  obtain ⟨a⟩ := Mixed.assemble c r q he (isOrdinal_toZFSet _) ne low
  obtain ⟨b⟩ := Mixed.assemble c.symm q r he (isOrdinal_toZFSet _) ne low
  have lr : S.rank ≤ β.toZFSet.rank := rank_le_iff.mpr fun _ x => rank_lt_of_mem (upper x)
  obtain ⟨d,t⟩ := a.capture b ⟨hs,fun _ x => (isOrdinal_toZFSet _).mem (sub x)⟩
    upper (lr.trans_lt low)
  exact ⟨(c.right.algebra η S).mpr ⟨d,sub⟩,t⟩

theorem letters (h : I₀ ∈ D) : sets L₁ I₀ = sets L₂ I₀ :=
  ZFSet.ext fun _ => ⟨fun s => (c.carry h s).1,fun s => (c.symm.carry h s).1⟩

theorem in_ground (h : I₀ ∈ D) : sets L₁ I₀ ∈ D :=
  c.meet (sets_in c.left.zfc.1 (c.left.present.sub h))
    (by rw [c.letters h]; exact sets_in c.right.zfc.1 (c.right.present.sub h))

theorem club (hx : X ∈ D) (ha : A ∈ D) (sub : A ⊆ CountableIn D X)
    (w : OnClub L₁ X A) : OnClub L₂ X A := by
  obtain ⟨δ,_,p,r⟩ := c.simultaneous X.rank (c.left.present.union.model.rankOrdinal hx)
  obtain ⟨B,S,t,i,_⟩ := r.cut
  obtain ⟨B',S',t',j,_⟩ := p.cut
  let a : Successor.Index s₁ D Q T := ⟨δ,B,S,t,i⟩
  let b : Successor.Index s₀ D P R := ⟨δ,B',S',t',j⟩
  have left := Canonical.closed c.left.zfc (extension_countable c.left.count G)
    c.left.large (c.base a) i.top (c.closed a) (c.generic a)
  have right := Canonical.closed c.right.zfc (extension_countable c.right.count H)
    c.right.large (c.symm.base b) j.top (c.symm.closed b) (c.symm.generic b)
  have high := towers_of_small c.right.large
    (Berkeley.comparison c.right.zfc (extension_countable c.right.count H)
      c.right.large Concrete.tower_theorem (Berkeley.persistence Concrete.tower_theorem))
      (c.symm.base b) j.top (c.symm.closed b) (c.symm.generic b)
  refine right.correct _ (c.right.present.sub hx) _ (c.right.present.sub ha) ?_
    (c.transfer a b (c.left.joins _ _ _ _ j) high hx (c.symm.ground b ha) sub
      (Persist.club_up left.small left.sub left.old (c.left.present.sub hx) w))
  rwa [same_countable c.right.present.union.model c.right.present.sub c.right.old hx]

end Linked
end
end CanonicalContinuum.Long
