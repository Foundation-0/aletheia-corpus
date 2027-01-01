import Foundations.HullRecover

/-! Factor an elementary embedding through the elementary copy. Its
graph is obtained by equating values of the two given graphs. -/
namespace UniversalDet.Foundations.Hull
noncomputable section
open ZFSet Search.Code Search.Code.Small Iteration Order Preserve Tower Stretch Companion Successor Forcing
variable {M Q I J K L U V W D X Y A B C F G R S T E H N O P a b c x y z p q t s r w u v : Z}
variable {α β κ δ η ζ : Ord} {ι : Type}
variable {j k : Z → Z}
open Limit.Packing
variable {l : Z → Z}

theorem inject (e : Elementary (fun _ => False) A B k)
    (h : x ∈ A) (g : y ∈ A) (p : k x = k y) : x = y :=
  (e.2 2 (.eq 0 1) ![x,y] (by intro i; fin_cases i; exact h; exact g)).mpr p

theorem factor_mem (m : ModelsZF M) (a : A ∈ M) (x : X ∈ M)
    (u : graphOn A j ∈ M) (v : graphOn X k ∈ M) (f : Elementary (fun _ => False) X B k)
    (h : ∀ z ∈ A, l z ∈ X ∧ k (l z) = j z) : graphOn A l ∈ M := by
  let T : Forcing.Binary (Fin 2) := fun W w z y =>
    ∃ b ∈ W, pair z b ∈ w 0 ∧ pair y b ∈ w 1
  have c : Definable T := by intro β v i t; unfold T; firstOrder
  have q : graphOn A l = Tower.relation T M ![graphOn A j,graphOn X k] A X := by
    ext p
    constructor
    · intro s
      obtain ⟨z,i,rfl⟩ := mem_graphOn.mp s
      have b : pair z (j z) ∈ graphOn A j := pair_graphOn.mpr ⟨i,rfl⟩
      exact relation_iff.mpr ⟨i,(h z i).1,_,snd_in m.trans (m.trans _ u b),b,
        pair_graphOn.mpr ⟨(h z i).1,(h z i).2.symm⟩⟩
    intro s
    obtain ⟨z,i,y,d,rfl,_,_,b,g⟩ := (mem_sep.mp s).2
    exact pair_graphOn.mpr ⟨i,inject f d (h _ i).1
      ((pair_graphOn.mp g).2.symm.trans ((pair_graphOn.mp b).2.trans (h _ i).2.symm))⟩
  rw [q]
  exact relation_mem m c (by intro i; fin_cases i; exact u; exact v) a x

theorem pull (m : ModelsZF M) (a : A ∈ M) (x : X ∈ M)
    (u : graphOn A j ∈ M) (v : graphOn X k ∈ M) (e : Elementary (fun _ => False) A B j)
    (f : Elementary (fun _ => False) X B k) (c : ∀ z ∈ A, ∃ y ∈ X, k y = j z) :
    ∃ l, graphOn A l ∈ M ∧ Elementary (fun _ => False) A X l ∧ ∀ z ∈ A, k (l z) = j z := by
  have s (z) : ∃ y, z ∈ A → y ∈ X ∧ k y = j z := by
    by_cases i : z ∈ A
    · obtain ⟨_,d,b⟩ := c _ i
      exact ⟨_,fun _ => ⟨d,b⟩⟩
    exact ⟨∅,fun r => (i r).elim⟩
  choose l h using s
  refine ⟨l,factor_mem m a x u v f h,⟨fun _ i => (h _ i).1,?_⟩,fun _ i => (h _ i).2⟩
  intro n p w g
  have q : k ∘ (l ∘ w) = j ∘ w := funext fun i => (h _ (g i)).2
  rw [e.2 _ _ _ g,f.2 _ _ _ (show InModel X (l ∘ w) from fun i => (h _ (g i)).1),q]

theorem listed (m : ModelsZF M) (c : Lift.Closed M D)
    (a : A ∈ M) (n : A.Nonempty) (l : Lists M omegaZ A)
    (g : graphOn A j ∈ M) (s : ∀ z ∈ A, j z ∈ D) :
    Lists D omegaZ (values A B (graphOn A j)) := by
  obtain ⟨_,h,u,r⟩ := l
  obtain ⟨_,w,t,k⟩ := UniversalDet.Columns.total m m.omega_mem a n h u r
  obtain ⟨p,rfl⟩ := isFunc_iff_play.mp t
  have i := c _ (image_seq m g w (fun n => (p n).property)) (fun n => s _ (p n).property)
  refine ⟨_,i,?_,?_⟩
  · intro x y z e b
    obtain ⟨_,q⟩ := mem_range.mp e
    obtain ⟨rfl,rfl⟩ := pair_inj.mp q
    exact (seqZ_apply _ _ _).mp b
  intro y b
  obtain ⟨_,_,v,r⟩ := mem_sep.mp b
  obtain ⟨_,q,k'⟩ := k _ v
  obtain ⟨i,rfl⟩ := omegaZ_cases q
  obtain rfl := (at_nat p i).mp k'
  exact ⟨_,q,(seqZ_apply _ _ _).mpr (pair_graphOn.mp r).2.symm⟩

end
end UniversalDet.Foundations.Hull
