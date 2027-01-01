import CommonBase.Result
import CutRanks.Result

namespace VerificationMaster.CommonBase
noncomputable section
open ZFSet UniversalDet Search.Code Search.Code.Small Measure TA Boundary Forcing Integration
open Literature Literature.Propagation
variable {W D K L I J N U V T F G H A B C X Y S Q P R E M Z' i j a b x y z r s t p q u v w : Z}
set_option maxHeartbeats 1700000
open Exclusion Classical
open Descent

open Literature.Game Literature.CodesAD Literature.Pullback

theorem one_initial (m : ModelsZF D) (a : OmegaOne D K) : Initial D K := by
  refine ⟨CutRanks.omega_in m a,?_⟩
  rintro i t ⟨F,h,p,u⟩
  obtain ⟨G,g,q,v⟩ := count_emb m (a.small i t)
  have e : Emb D K omegaZ :=
    emb_of_fn m a.old (q := fun x => ev G (ev F x)) (by model)
      (fun _ b => q _ (p _ b)) fun _ r _ s c => u _ r _ s (v _ (p _ r) _ (p _ s) c)
  exact a.large (count_of_lists m a.old (fun _ b => b) (e.lists m a.old m.omega_mem))

theorem covered (m : ModelsZF D) (t : Theta D T) (a : OmegaOne D K)
    (p : P ∈ D) (q : K ⊆ im (Cantor D) (ev P)) : K ∈ T := by
  apply CutRanks.image_lt m t a.ord
  intro n
  obtain ⟨x,b⟩ := n
  have d := a.old
  have r := m.trans _ d b
  apply image_fn m (cantor_mem m) (f := fun z => if ev P z ∈ K then ev P z else x) (by model)
  · intro _ _; split <;> assumption
  intro y e
  obtain ⟨z,l,f⟩ := im_iff.mp (q e)
  exact ⟨z,l,by rw [f,ite_eq_left e]⟩

theorem one (w : ModelsZFC W) (lr : IsLR W D) (ad : AD D) (a : OmegaOne D K)
    (s : Presentation D K) :
    (∀ U V, IsMeasure D K U → IsMeasure D K V → ProductTest D K K U V) ∧
    TA.Square.UAAt D K := by
  have m := lr.1.1
  obtain ⟨_,t,_⟩ := theta_exists m
  obtain ⟨P,p,J,o,f,q,u⟩ := s
  exact SelectionBase.base w lr ad t (covered m t a p q) (one_initial m a)
    (SelectionBase.below_omegaOne m a) p o f q u

theorem lift (m : ModelsZF D) (k : K ∈ D)
    (b : ∀ U V, IsMeasure D K U → IsMeasure D K V → ProductTest D K K U V)
    (u : IsMeasure D I U) (v : IsMeasure D J V)
    (x : ∃ X ∈ U, Emb D X K) (y : ∃ Y ∈ V, Emb D Y K) :
    ProductTest D I J U V ∧ Square D I J U V ∧ Boundary.Internal D I J U V := by
  obtain ⟨X,a,d⟩ := x
  obtain ⟨Y,c,e⟩ := y
  obtain ⟨_,_,r⟩ := Reduction.compress m u (K := K) ⟨X,a,(u.parts a).2,d⟩
  obtain ⟨_,_,s⟩ := Reduction.compress m v (K := K) ⟨Y,c,(v.parts c).2,e⟩
  have p := push_measure m u k r.code (.of_all u r.small)
  have q := push_measure m v k s.code (.of_all v s.small)
  have z := Reduction.lift m u v k r s (b _ _ p q)
  exact ⟨z,square_of_test m u v z,diagram_of_test m u v z⟩

end
end VerificationMaster.CommonBase
