import Foundations.HullClosed

/-! Closed elementary copies of support size, including the support
itself and all elements of any internally listed parameter family. -/
namespace UniversalDet.Foundations.Hull
noncomputable section
open ZFSet Search.Code Search.Code.Small Iteration Order Preserve Tower Stretch Companion Successor Forcing
variable {M Q I J K L U V W D X Y A B C F G R S T E H N O P a b c x y z p q t s r w u v : Z}
variable {α β κ δ η ζ : Ord} {ι : Type}
variable {j k : Z → Z}
open Comparison.Hull Limit.Packing

theorem cover (m : ModelsZFC M) (w : W ∈ M) (l : Lists M J A) (s : A ⊆ W) :
    Require M W (fun H => J ⊆ H → A ⊆ H) := by
  obtain ⟨F,g,u,f⟩ := l
  let T : Rule3 (Fin 1) := fun _ v x _ z => pair x z ∈ v 0
  have c : Described3 T := by intro β v x y z; unfold T; firstOrder
  apply (Require.witnesses m w c (v' := ![F]) (by intro i; fin_cases i; exact g)).mono
  intro H _ k b a h
  obtain ⟨_,i,e⟩ := f _ h
  obtain ⟨_,d,r⟩ := k _ (b i) _ (b i) ⟨_,s h,e⟩
  rwa [u e r]

theorem collapse_support (t : J.IsTransitive) (p : J ⊆ H) : collapse H J = J := by
  ext z
  rw [mem_collapse]
  constructor
  · rintro ⟨_,k,_,rfl⟩
    rwa [Comparison.Hull.fixed H t p _ k]
  exact fun i => ⟨_,i,p i,Comparison.Hull.fixed H t p _ i⟩

theorem compress (m : ModelsZFC M) (x : X ∈ M) (b : ModelsZFC X)
    (j : J ∈ X) (t : Level omegaZ J) (r : Lift.Closed M J) (c : Lift.Closed M X)
    (l : Lists M J A) (s : A ⊆ X) :
    ∃ D ∈ M, ModelsZFC D ∧ Lift.Closed M D ∧ J ∈ D ∧ Lists M J D ∧
      ∃ k, graphOn D k ∈ M ∧ Elementary (fun _ => False) D X k ∧
        k J = J ∧ (∀ z ∈ J, k z = z) ∧ ∀ z ∈ A, ∃ y ∈ D, k y = z := by
  let W := room (space M X)
  have w := room_mem m.1 (space_mem m.1 x)
  have i : X ⊆ W := fun _ a => incl (letter a)
  have y := m.1.trans _ x j
  have f : J ⊆ X := fun _ a => b.1.trans _ j a
  obtain ⟨_,q,h⟩ := (ready m x).and m (cover m w l (fun _ a => i (s a)))
  obtain ⟨H,z,v,p,u,d,e,g⟩ := sample m y w t r (fun _ a => i (f a)) (i j) q
  obtain ⟨a,k⟩ := h _ v d
  have n := m.1.intersection z x
  have o : H ∩ X ⊆ X := fun _ w => (mem_inter.mp w).2
  have p' : J ⊆ H ∩ X := fun _ a => mem_inter.mpr ⟨p a,f a⟩
  have wt := witnesses m.1 x (fun _ a => p (t.trans _ t.1 a)) a
  have tr := trace_extensional b.1.trans o wt
  have cl : Lift.Closed M (H ∩ X) := by
    intro f w h
    have e := c _ w (fun n => (mem_inter.mp (h n)).2)
    exact mem_inter.mpr ⟨g _ w (i e) (fun n => (mem_inter.mp (h n)).1),e⟩
  obtain ⟨v',z'⟩ := closed m b n o t p' wt cl
  have z := (internal m n).1
  have hs : J ∈ H ∩ X := mem_inter.mpr ⟨u,j⟩
  have js := collapse_support t.trans p'
  have fs := uncollapse_collapse tr hs
  rw [js] at fs
  have es : Lists M J (H ∩ X) := e.adjust (fun _ b => b) (fun _ b => (mem_inter.mp b).1)
  refine ⟨_,z,v',z',mem_model.mpr ⟨_,hs,js⟩,es.chain (list_model m n) m.1 y n z,
    _,inverse m n tr,elementary b.1.trans o wt,fs,fun _ a => fix t.trans p' tr a,?_⟩
  intro z a
  have b := mem_inter.mpr ⟨k p a,s a⟩
  exact ⟨_,mem_model.mpr ⟨_,b,rfl⟩,uncollapse_collapse tr b⟩

end
end UniversalDet.Foundations.Hull
