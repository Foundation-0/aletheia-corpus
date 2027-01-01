import VerificationMaster.Generic

namespace VerificationMaster.Nice
noncomputable section
open ZFSet UniversalDet SieveTransport Search.Code Forcing ExteriorHigh Boundary
variable {M W P R X Y Z' U V T H g s t a b c p q r i j x y z D O F A B : Z} {ι : Type}
open Iteration

def Test (M O D X Y Z' T H : Z) :=
  ∀ P ∈ M, ∀ R ∈ M, ExteriorHigh.Small M D P R →
    (∃ p ∈ P, p = p) → (∀ p ∈ P, ∀ q ∈ P, relates R p q → relates R q p → p = q) →
    Split M O P R X Y Z' T H

theorem test_code : Expressible (fun M (v : Fin 7 → Z) =>
    Test M (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6)) := by
  unfold Test
  iterate 2 apply Expressible.univ
  apply Expressible.impl
  · unfold ExteriorHigh.Small Bound.Lottery.valid Onto
    firstOrder
  apply Expressible.impl
  · firstOrder
  apply Expressible.impl
  · unfold relates; firstOrder
  apply split_code

def All (M D X Y Z' T H : Z) :=
  ∀ P R, Sieve.forcing (Sieve.inside M) P R → Sieve.embeds (Sieve.inside M) P D →
    Sieve.partition (Sieve.inside M) P R X Y Z' T H

theorem test_iff (m : ModelsZF M) (hd : D ∈ M) (o : D.IsOrdinal) :
    Test M omegaZ D X Y Z' T H ↔ All M D X Y Z' T H := by
  constructor
  · intro f P R h e
    have d := as_base m h
    obtain ⟨hp,n,⟨hr,_⟩,_,_,a⟩ := h
    obtain ⟨p,k⟩ := n
    exact (split_iff d).mpr (f _ hp _ hr ((small_iff hp hr).mpr
      ⟨d.order,inj_onto m hp hd ⟨p,k⟩ e⟩) ⟨_,k,rfl⟩
      (fun _ _ _ _ u v => a _ _ (at_iff.mpr u) (at_iff.mpr v)))
  intro f P hp R hr b n a
  obtain ⟨ord,t⟩ := (small_iff hp hr).mp b
  have d : Base M P R := ⟨m,ord⟩
  obtain ⟨p,k,_⟩ := n
  apply (split_iff d).mp
  apply f P R _ (index m hd o hp t)
  refine ⟨hp,⟨p,k⟩,⟨hr,?_⟩,fun i t => at_iff.mpr (ord.refl _ t),fun _ _ _ u v =>
    at_iff.mpr (d.chain (at_iff.mp u) (at_iff.mp v)),fun _ _ u v =>
    a _ (d.left (at_iff.mp u)) _ (d.right (at_iff.mp u)) (at_iff.mp u) (at_iff.mp v)⟩
  intro z h
  obtain ⟨i,l,j,r,rfl⟩ := mem_prod.mp (ord.domain h)
  exact ⟨i,j,l,r,pair_iff.mpr rfl⟩

theorem countable_forced (m : ModelsZF M) (cnt : (M : Set Z).Countable) (hd : D ∈ M)
    (o : D.IsOrdinal) (hx : X ∈ M) (hy : Y ∈ M) (hz : Z' ∈ M) (ht : T ∈ M) (hh : H ∈ M)
    (f : All M D X Y Z' T H) : Forced M D X Y Z' T H := by
  intro P R r s p h
  let d : Base M P R := ⟨m,r⟩
  have v := params m hx hy hz ht hh
  apply (d.semantics cnt h _ _ (fun i => check_mem m (d.point h) (v i))).mpr
  intro g gen k
  obtain ⟨F,a,b⟩ := index m hd o r.conditions s
  have t := antisymm d o a b ⟨p,h⟩
  have j := as_base m t
  have e := convert d o (maps_iff.mp a).2 gen
  exact (checked d gen k _ v).mpr (sound j e hx hy hz ht hh
    ((split_iff j).mp (f _ _ t ⟨_,a,b⟩)))

end
end VerificationMaster.Nice
