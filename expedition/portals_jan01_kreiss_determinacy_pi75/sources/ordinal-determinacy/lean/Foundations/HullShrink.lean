import Foundations.HullFactor

/-! The size reduction used in the descent argument. M encloses
the construction, D is the new target, Q is the preceding host.
Only inclusion of the internal subsets of J is needed to move the
small transitive copy into Q. -/
namespace UniversalDet.Foundations.Hull
noncomputable section
open ZFSet Search.Code Search.Code.Small Iteration Order Preserve Tower Stretch Companion Successor Forcing
variable {M Q I J K L U V W D X Y A B C F G R S T E H N O P a b c x y z p q t s r w u v : Z}
variable {α β κ δ η ζ : Ord} {ι : Type}
variable {j k : Z → Z}
open Limit.Packing

theorem shrink (m : ModelsZF M) (d : ModelsZFC D) (q : ModelsZFC Q)
    (i : D ∈ M) (c : Lift.Closed M D) (a : A ∈ M) (n : A.Nonempty)
    (l : Lists M omegaZ A) (b : B ∈ D) (z : ModelsZFC B) (y : Lift.Closed D B)
    (j' : J ∈ B) (h : J ∈ Q) (t : Level omegaZ J) (v : Lift.Closed D J)
    (p : ambient D J ⊆ ambient Q J)
    (g : graphOn A j ∈ M) (e : Elementary (fun _ => False) A B j) :
    ∃ X ∈ Q, X ∈ M ∧ ModelsZFC X ∧ Lift.Closed M X ∧ J ∈ X ∧
      ∃ k, graphOn A k ∈ M ∧ Elementary (fun _ => False) A X k ∧
        ∀ z ∈ A, j z ∈ J ∨ j z = J → k z = j z := by
  have r := listed (B := B) m c a n l g (fun _ u => d.1.trans _ b (e.maps u))
  have s : Lists D J (values A B (graphOn A j)) :=
    r.adjust (fun _ u => t.trans _ t.1 u) (fun _ u => u)
  obtain ⟨X,x,f,w,u,o,k,r',f',p',w',k'⟩ := compress d b z j' t v y s sep_subset
  have xq := recover d.1 q (d.1.trans _ b j') h t p x f.1.trans o
  have xm := m.trans _ i x
  have cl : Lift.Closed M X := fun F e a =>
    w F (c _ e (fun n => d.1.trans _ x (a n))) a
  obtain ⟨l',l'',e',b'⟩ := pull m a xm g (m.trans _ i r') e f' (fun z h =>
    k' _ (mem_sep.mpr ⟨e.maps h,_,h,pair_graphOn.mpr ⟨h,rfl⟩⟩))
  refine ⟨_,xq,xm,f,cl,u,_,l'',e',?_⟩
  intro a ha d'
  rcases d' with h'|h'
  · exact inject f' (e'.maps ha) (f.1.trans _ u h') ((b' _ ha).trans (w' _ h').symm)
  rw [h']
  exact inject f' (e'.maps ha) u ((b' _ ha).trans (h'.trans p'.symm))

end
end UniversalDet.Foundations.Hull
