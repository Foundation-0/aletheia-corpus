import CommonBase.Cofinal

namespace VerificationMaster.CommonBase
noncomputable section
open ZFSet UniversalDet Search.Code Search.Code.Small Measure TA Boundary Forcing Integration
open Literature Literature.Propagation
variable {W D K L I J N U V T F G H A B C X Y S Q P R E M Z' i j a b x y z r s t p q u v w : Z}
set_option maxHeartbeats 1700000
open Exclusion Classical
open Descent

open Literature.Game Literature.CodesAD Literature.Pullback Literature.Pullback.CutTree

theorem downward (m : ModelsZF D) (k : K ∈ D) (j : Emb D K I)
    (g : Available D I) : Available D K := by
  obtain ⟨R,r,E,e,⟨s,h,l⟩,v,b⟩ := g
  obtain ⟨F,f,d,u⟩ := j
  let P := (prod (Cantor D) K).sep fun p => pair (left p) (ev F (right p)) ∈ E
  have p : P ∈ D := by
    have c := cantor_mem m
    have t := Sample.right_fn m
    have a := left_fn m
    apply Rel.sep m (m.product c k)
    model
  have iff (s) (a : s ∈ Cantor D) (x) (w : x ∈ K) :
      pair s x ∈ P ↔ pair s (ev F x) ∈ E := by
    unfold P
    rw [mem_sep,left_pair,right_pair,and_iff_right (pair_mem_prod.mpr ⟨a,w⟩)]
  refine ⟨R,r,P,p,⟨s,h,fun _ w => (iff _ h _ w).mpr (l _ (d _ w))⟩,?_,?_⟩
  · intro t a A x
    have y := mem_powers.mp x
    have z : im A (ev F) ∈ powers D I := by
      refine mem_powers.mpr ⟨im_mem m y.1 (by model),?_⟩
      intro _ c
      obtain ⟨x,o,rfl⟩ := im_iff.mp c
      exact d _ (y.2 o)
    have eq (x) (g : x ∈ K) : ev F x ∈ im A (ev F) ↔ x ∈ A := by
      refine ⟨fun n => ?_,fun n => im_iff.mpr ⟨_,n,rfl⟩⟩
      obtain ⟨y',q,c⟩ := im_iff.mp n
      rwa [← u _ (y.2 q) _ g c]
    obtain ⟨w,o,q,n⟩ := v t a _ z
    refine ⟨w,o,q,?_⟩
    rcases n with n|n
    · left
      intro x g
      rw [iff _ o _ g,iff _ a _ g,n _ (d _ g),eq _ g]
    right
    intro x g
    rw [iff _ o _ g,iff _ a _ g,n _ (d _ g),eq _ g]
  intro x w q y l z
  apply b _ (d _ w) q y l
  intro _ c _ a h _ j _ t r e
  obtain ⟨l,n⟩ := z _ c _ a h _ j _ t r e
  exact ⟨l,(iff _ j _ w).mp n⟩

theorem initial (m : ModelsZF D) (k : K ∈ D) (o : K.IsOrdinal) (v : First D K)
    (g : Available D omegaZ) : Initial D K := by
  refine ⟨?_,fun i a e => v.2 (downward m k e (v.1 _ a))⟩
  by_contra z
  have u := ((show omegaZ.IsOrdinal from isOrdinal_toZFSet _).notMem_iff_subset o).mp z
  apply v.2
  apply downward m k _ g
  exact emb_of_fn m k (q := fun x => x) (by model) (fun _ e => u e) fun _ _ _ _ e => e

end
end VerificationMaster.CommonBase
