import Goldberg.Bundle

namespace VerificationMaster.Goldberg
noncomputable section
open ZFSet UniversalDet Search.Code Search.Code.Small Measure TA Boundary Forcing Integration
open Literature Classical
variable {W D K L I J X Y A B C F G H R S T P Q U V Z' a b c d e x y z u v w i j k p q r s t : Z}
set_option maxHeartbeats 1100000

open SuslinSelect Literature.Game
variable {p₀ q₀ : Z → Prop} {p₂ q₂ : Z → Z → Prop} {f g : Z → Z}
variable {A₀ B₀ : Z → Prop}
variable {h k : Z → Z}
variable {M N O : Z}

theorem enlarge_bound (m : ModelsZF D) (k : Bound D K) (a : Positive D A₀) :
    ∃ L, Bound D L ∧ K ⊆ L ∧ Represented D L (fun x _ => A₀ x) := by
  obtain ⟨J,d,q⟩ := Project.bound m a
  by_cases l : K ∈ J
  · exact ⟨_,d,d.ord.subset_of_mem l,q⟩
  exact ⟨_,k,fun _ j => j,raise_labels q k ((k.ord.notMem_iff_subset d.ord).mp l)⟩

theorem varying (m : ModelsZF D) (a : Positive D A₀) (k : Bound D K)
    {trees : Z → Z} (ht : Fn D trees) (htrees : ∀ i ∈ omegaZ, Closed D K (trees i))
    (n' : NaturalAt D A₀ h) (u : ContinuousAt D A₀ f) (v : ContinuousAt D A₀ g) :
    On D A₀ fun x => Projection D K (trees (h x)) (f x) (g x) := by
  obtain ⟨L,d,sub,T,c,l⟩ := enlarge_bound m k a
  have w (i) (t : i ∈ omegaZ) := (htrees _ t).enlarge d sub
  let b := fun x y t => SuslinSelect.At T x y (SuslinSelect.fst D t) ∧ SuslinSelect.At (trees (h x)) (f x) (g x) (SuslinSelect.snd D t)
  have ex : Explicit D b := by
    have t := c.old
    have z := ht
    have o' := n'.1
    have i := table_mem m
    have j := m.omega_mem
    have k := natZ_mem m 0
    have n := natZ_mem m 1
    have a' := u.1
    have b' := v.1
    unfold Explicit Pred b SuslinSelect.At SuslinSelect.fst SuslinSelect.snd extract num left right
    model
  have st : Stable D L b := by
    intro x y t s q z i j k X Y Z E
    have o := c.stable i j (d.one k) X Y (Z.one m) (E.map fun _ e =>
      ⟨e.1,e.2.1,d.one e.2.2.1,e.2.2.2.1⟩)
    have ax := (l _ i _ j).mpr ⟨_,d.one k,o⟩
    have ps : Soon (fun n => s n ∈ Cantor D ∧ A₀ (s n)) :=
      E.map fun _ e => ⟨e.1,(l _ e.1 _ e.2.1).mpr ⟨_,d.one e.2.2.1,e.2.2.2.1⟩⟩
    have s' := n'.2.2 i ax X ps
    refine ⟨o,(w _ (n'.2.1 _ i ax)).stable (u.2.1 _ i ax) (v.2.1 _ i ax) (d.two k)
      (u.2.2 i ax X ps) (v.2.2 i ax X ps) (Z.two m) ?_⟩
    refine ((ps.both E).both s').map ?_
    rintro n ⟨⟨a,b⟩,e⟩
    refine ⟨u.2.1 _ a.1 a.2,v.2.1 _ a.1 a.2,d.two b.2.2.1,?_⟩
    rw [← e]
    exact b.2.2.2.2
  refine ⟨L,represented d ex st ?_⟩
  intro x i y j
  constructor
  · rintro ⟨e,z⟩
    obtain ⟨_,o,o'⟩ := (l _ i _ j).mp e
    obtain ⟨_,k,k'⟩ := z
    have k := enlarge sub k
    obtain ⟨_,a',b',c'⟩ := bundled m d.label o k
    exact ⟨_,a',by unfold b; rw [b',c']; exact ⟨o',k'⟩⟩
  rintro ⟨_,q,e,z⟩
  have e' := (l _ i _ j).mpr ⟨_,d.one q,e⟩
  exact ⟨e',_,((htrees _ (n'.2.1 _ i e')).types z).2.2,z⟩


end
end VerificationMaster.Goldberg
