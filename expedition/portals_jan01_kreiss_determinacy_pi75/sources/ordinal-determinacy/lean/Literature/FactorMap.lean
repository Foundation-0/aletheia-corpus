import Literature.Dense
namespace UniversalDet.Literature
noncomputable section
open ZFSet Search.Code Search.Code.Small Measure TA Boundary Forcing Integration
variable {D K A B C I J L U V F G H X Y R P Q x y z a b i j s t : Z}
set_option maxHeartbeats 2100000
open Boundary.ChoiceGame Stronger.Cone Companion Classical
variable {M N T W : Z} {p : ℕ → Z}
open Game
open CodesAD
namespace Sparse


theorem dense (m : ModelsZF D) (ad : AD D) (hp : P ∈ D)
    (f : IsFunc (Cantor D) I P) (ord : I.IsOrdinal) :
    ∃ F ∈ D, IsFunc (Cantor D) (powers D (Cantor D)) F ∧
      ∀ A ∈ powers D (Cantor D), ∃ x ∈ Cantor D, ev F x ⊆ A ∧ im A (ev P) = im (ev F x) (ev P) := by
  have o := output_fn m hp
  refine ⟨_,graph_mem m (cantor_mem m) o,graph_fn fun _ a =>
    mem_powers.mpr ⟨o.val (mem_powers.mp a).1,fun _ b => real b⟩,?_⟩
  intro A a
  obtain ⟨x,t,q⟩ := thin m ad hp f ord a
  exact ⟨_,t,by rwa [ev_graph t]⟩

theorem extract (m : ModelsZF D)
    (hi : I ∈ D) (hp : P ∈ D) (f : IsFunc (Cantor D) I P)
    (hj : J ∈ D) (o : J.IsOrdinal)
    (a : A ∈ powers D (Cantor D)) (ne : A.Nonempty) (hg : G ∈ D) (g : IsFunc A J G) :
    ∃ F ∈ D, IsFunc I J F ∧ ∃ Y ∈ powers D (Cantor D), Y ⊆ A ∧
      im A (ev P) = im Y (ev P) ∧
      ∀ z ∈ Y, ev G z = ev F (ev P z) := by
  obtain ⟨u,hu⟩ := ne
  obtain ⟨d,s⟩ := mem_powers.mp a
  have j := value g hu
  have k := m.trans _ hj j
  let B := fun i => J.sep fun y => ∃ x ∈ A, ev P x = i ∧ ev G x = y
  let q := fun i => if ∃ z ∈ B i, z = z then firstIn (B i) else ev G u
  have b : Fn D B := by unfold B; model
  have p : Fn D q := by unfold q firstIn; model
  have good (i : Z) (e : i ∈ I) (w : (B i).Nonempty) : q i ∈ B i := by
    obtain ⟨y,r,t,_⟩ := (pick m hj o (A := J) fun _ e => e).picks _
      (b.val (m.trans _ hi e)) sep_subset w
    have eq := (pair_graphOn.mp t).2
    change y = firstIn (B i) at eq
    unfold q
    rwa [ite_eq_left (show ∃ z ∈ B i, z = z from ⟨_,r,rfl⟩),← eq]
  have fn : IsFunc I J (graphOn I q) := by
    apply graph_fn
    intro i e
    by_cases w : (B i).Nonempty
    · exact (mem_sep.mp (good i e w)).1
    unfold q
    rw [ite_eq_right (show ¬ ∃ z ∈ B i, z = z by rintro ⟨_,t,_⟩; exact w ⟨_,t⟩)]
    exact j
  let Y := A.sep fun x => ev G x = q (ev P x)
  have y : Y ∈ powers D (Cantor D) :=
    mem_powers.mpr ⟨Rel.sep m d (by model),fun _ h => s (mem_sep.mp h).1⟩
  have e : im A (ev P) = im Y (ev P) := by
    ext i
    constructor
    · intro t
      obtain ⟨x,r,rfl⟩ := im_iff.mp t
      have z : (B (ev P x)).Nonempty :=
        ⟨_,mem_sep.mpr ⟨value g r,x,r,rfl,rfl⟩⟩
      obtain ⟨_,v,t,l,c⟩ := mem_sep.mp (good _ (value f (s r)) z)
      exact im_iff.mpr ⟨v,mem_sep.mpr ⟨t,by rw [l,c]⟩,l⟩
    intro t
    obtain ⟨x,r,b⟩ := im_iff.mp t
    exact im_iff.mpr ⟨_,(mem_sep.mp r).1,b⟩
  refine ⟨_,graph_mem m hi p,fn,Y,y,sep_subset,e,?_⟩
  intro z hz
  rw [ev_graph (value f ((mem_powers.mp y).2 hz))]
  exact (mem_sep.mp hz).2

theorem factor (m : ModelsZF D) (ad : AD D)
    (hi : I ∈ D) (hp : P ∈ D) (f : IsFunc (Cantor D) I P) (ord : I.IsOrdinal)
    (hj : J ∈ D) (o : J.IsOrdinal)
    (a : A ∈ powers D (Cantor D)) (ne : A.Nonempty) (hg : G ∈ D) (g : IsFunc A J G) :
    ∃ F ∈ D, IsFunc I J F ∧ ∃ x ∈ Cantor D, output D P x ⊆ A ∧
      im A (ev P) = im (output D P x) (ev P) ∧
      ∀ z ∈ output D P x, ev G z = ev F (ev P z) := by
  obtain ⟨F,b,r,Y,y,l,c,z⟩ := extract m hi hp f hj o a ne hg g
  obtain ⟨x,hx,t,h⟩ := thin m ad hp f ord y
  exact ⟨_,b,r,_,hx,fun _ e => l (t e),c.trans h,fun _ e => z _ (t e)⟩

end Sparse

end
end UniversalDet.Literature
