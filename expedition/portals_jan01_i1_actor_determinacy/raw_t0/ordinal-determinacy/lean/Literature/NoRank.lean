import Literature.RealConstant
namespace UniversalDet.Literature
noncomputable section
open ZFSet Search.Code Search.Code.Small Measure TA Boundary Forcing Integration
variable {D K A B C I J L U V F G H X Y R P Q x y z a b i j s t : Z}
set_option maxHeartbeats 1100000
open Classical
variable {W M N : Z}
namespace Cuts
open Pullback.CutTree
variable {S T E R' U' V' O : Z}
variable {n : ℕ}


theorem first (m : ModelsZF D) (i : I ∈ D) (o : I.IsOrdinal)
    (a : A ∈ D) (s : A ⊆ I) (h : A.Nonempty) : firstIn A ∈ A := by
  obtain ⟨x,u,r,_⟩ := (pick m i o (A := I) (fun _ e => e)).picks A a s h
  exact (pair_graphOn.mp r).2 ▸ u

theorem no_rank (m : ModelsZF D) (ad : AD D) (i : I ∈ D) (o : I.IsOrdinal)
    {g : Z → Z} (gf : Fn D g) (gt : ∀ x ∈ Cantor D, g x ∈ I)
    (inj : ∀ x ∈ Cantor D, ∀ y ∈ Cantor D, g x = g y → x = y) : False := by
  obtain ⟨K,k⟩ := first_uncountable m
  obtain ⟨u,n,_⟩ := pushed m ad k
  obtain ⟨F,q,_,r⟩ := omega_image m k
  let A := fun a => I.sep fun j => ∃ x ∈ Cantor D, ev F x = a ∧ g x = j
  let f := fun a => ⋃₀ ((Cantor D).sep fun x => g x = firstIn (A a))
  have c := cantor_mem m
  have af : Fn D A := by unfold A; model
  have b : Fn D f := by unfold f firstIn; model
  have h (a) (y : a ∈ K) : f a ∈ Cantor D ∧ ev F (f a) = a := by
    obtain ⟨x,z,e⟩ := r _ y
    have d : (A a).Nonempty := ⟨_,mem_sep.mpr ⟨gt _ z,_,z,e,rfl⟩⟩
    obtain ⟨t,l,v,j⟩ := (mem_sep.mp
      (first m i o (af.val (m.trans _ k.old y)) sep_subset d)).2
    have eq : f a = t := by
      apply singleton_union l
      intro y w
      exact ⟨fun e => inj _ w _ l (e.trans j.symm),fun e => e.symm ▸ j⟩
    rw [eq]
    exact ⟨l,v⟩
  exact no_section m u n b (fun _ y => (h _ y).1)
    fun _ z _ d e => (h _ z).2.symm.trans (by rw [e,(h _ d).2])

end Cuts
end
end UniversalDet.Literature
