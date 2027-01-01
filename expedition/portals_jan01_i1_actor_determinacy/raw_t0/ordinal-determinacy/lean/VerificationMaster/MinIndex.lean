import VerificationMaster.SplitSound

namespace VerificationMaster.Nice
noncomputable section
open ZFSet UniversalDet SieveTransport Search.Code Forcing ExteriorHigh Boundary
variable {M W P R X Y Z' U V T H g s t a b c p q r i j x y z D O F A B : Z} {ι : Type}
open Limit.Packing

theorem index (m : ModelsZF M) (hd : D ∈ M) (o : D.IsOrdinal)
    (hp : P ∈ M) (c : ∃ f ∈ M, Onto D P f) :
    Sieve.embeds (Sieve.inside M) P D := by
  obtain ⟨f,h,g,t⟩ := c
  let I := (prod P D).sep fun z => ∃ p ∈ P, ∃ i ∈ D, z = pair p i ∧ pair i p ∈ f ∧
    ∀ j ∈ D, pair j p ∈ f → Le i j
  have a : Expressible (fun _ (v : Option (Fin 3) → Z) =>
      ∃ p ∈ v (some 0), ∃ i ∈ v (some 1), v none = pair p i ∧ pair i p ∈ v (some 2) ∧
        ∀ j ∈ v (some 1), pair j p ∈ v (some 2) → Le i j) := by unfold Le; firstOrder
  have hi : I ∈ M := a.sep m (m.product hp hd) ![P,D,f]
    (by intro k; fin_cases k; exact hp; exact hd; exact h)
  have iff (p i : Z) : pair p i ∈ I ↔ p ∈ P ∧ i ∈ D ∧ pair i p ∈ f ∧
      ∀ j ∈ D, pair j p ∈ f → Le i j := by
    constructor
    · intro k
      obtain ⟨p,h,i,d,e,t⟩ := (mem_sep.mp k).2
      obtain ⟨rfl,rfl⟩ := pair_inj.mp e
      exact ⟨h,d,t⟩
    exact fun ⟨p,i,u⟩ => mem_sep.mpr ⟨pair_mem_prod.mpr ⟨p,i⟩,_,p,_,i,rfl,u⟩
  refine ⟨I,maps_iff.mpr ⟨hi,UniversalDet.isFunc_iff.mpr ⟨fun _ k => (mem_sep.mp k).1,?_,?_⟩⟩,?_⟩
  · intro p i j u v
    obtain ⟨_,r,ui,b⟩ := (iff _ _).mp u
    obtain ⟨_,s,vj,c⟩ := (iff _ _).mp v
    exact (b _ s vj).anti (c _ r ui)
  · intro p k
    obtain ⟨i,d,u,v⟩ := minimal o (fun j => pair j p ∈ f) (t p k)
    exact ⟨_,d,(iff _ _).mpr ⟨k,d,u,v⟩⟩
  · intro i j y b c
    exact (UniversalDet.isFunc_iff.mp g).2.1 ((iff _ _).mp (at_iff.mp b)).2.2.1
      ((iff _ _).mp (at_iff.mp c)).2.2.1

end
end VerificationMaster.Nice
