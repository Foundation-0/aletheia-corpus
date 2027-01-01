import Coding.Parcel

namespace VerificationMaster.Coding
noncomputable section
open ZFSet UniversalDet Search.Code Search.Code.Small Measure TA Boundary Forcing Integration
open Literature Literature.Game Literature.CodesAD Classical
variable {D K A B C I J L U V F G H X Y R P Q x y z a b i j s t : Z}
set_option maxHeartbeats 2100000


open Foundations.Construct

/-- Packing is preserved by any transitive ZF submodel containing the
code and Θ and carrying all ordinals of D. Thus no absoluteness of the
predicate of ordinal definability is needed for the induction. -/
theorem parameter_pack {n : ℕ} (m : ModelsZF D) (t : Theta D K)
    {v : Fin n → Z} (hv : InModel D v)
    (r : ∀ i, (v i).IsOrdinal ∨ v i ∈ Cantor D) :
    ∃ b ∈ D, b ⊆ K ∧ ∀ H, ModelsZF H → H ⊆ D → K ∈ H → b ∈ H →
      (∀ y, y.IsOrdinal → y ∈ D → y ∈ H) → InModel H v := by
  induction n with
  | zero => exact ⟨_,m.empty,empty_subset _,fun _ _ _ _ _ _ i => Fin.elim0 i⟩
  | succ n ih =>
    obtain ⟨b,l,s,u⟩ := ih (v := fun i => v i.castSucc) (fun _ => hv _) (fun _ => r _)
    rcases r (Fin.last n) with o|x
    · refine ⟨_,l,s,?_⟩
      intro H h a k p d i
      induction i using Fin.lastCases with
      | last => exact d _ o (hv _)
      | cast j => exact u H h a k p d j
    have p : v (Fin.last n) ⊆ K := fun _ e => infinite m t ((mem_powers.mp x).2 e)
    obtain ⟨A,a,w,_,q⟩ := package m t l (hv _) m.empty m.empty s p (empty_subset _) (empty_subset _)
    refine ⟨_,a,w,?_⟩
    intro H h c k e d i
    obtain ⟨j,i',_⟩ := q H h c k e
    induction i using Fin.lastCases with
    | last => exact i'
    | cast y => exact u H h c k j d y

theorem parameters {n : ℕ} (m : ModelsZF D) (t : Theta D K) {v : Fin n → Z}
    (hv : InModel D v) (r : ∀ i, (v i).IsOrdinal ∨ v i ∈ Cantor D) :
    ∃ b ∈ D, b ⊆ K ∧ InModel (sectionL D ∅ b) v := by
  obtain ⟨b,a,s,u⟩ := parameter_pack m t hv r
  obtain ⟨q,h,o,d,_⟩ := inner m a t.1 t.2.1 s
  exact ⟨_,a,s,u _ h q ((o K t.2.1).mpr t.1) d (fun _ e => (o _ e).mpr)⟩

end
end VerificationMaster.Coding
