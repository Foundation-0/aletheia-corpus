import Literature.Los
namespace UniversalDet.Literature
noncomputable section
open ZFSet Search.Code Search.Code.Small Measure TA Boundary Forcing Integration
variable {D K A B C I J L U V F G H X Y R P Q x y z a b i j s t : Z}
set_option maxHeartbeats 1100000
open Classical
variable {W M N : Z}
namespace Pullback

open Game

/-- The ordinal and real parameter presentation. The graph need not
evaluate into X at unused arguments. -/
def Indexed (D : Z) :=
  ∀ X ∈ D, ∃ J ∈ D, J.IsOrdinal ∧ ∃ F ∈ D, ∀ y ∈ X,
    ∃ j ∈ J, ∃ r ∈ Cantor D, ev (ev F j) r = y

theorem collection_of_indexed (m : ModelsZF D) (l : Indexed D) : Collect D U P := by
  intro A a X h R r _ t
  obtain ⟨J,k,o,F,f,y⟩ := l X h
  have c := cantor_mem m
  let good := fun x => J.sep fun j => ∃ z ∈ Cantor D, pair x (ev (ev F j) z) ∈ R
  have gd : Fn D good := by unfold good; model
  let q := fun v => ev (ev F (firstIn (good (col D (natZ 1) v)))) (col D (natZ 2) v)
  have e : Fn D q := by
    have c1 := col_fn m (natZ_mem m 1)
    have c2 := col_fn m (natZ_mem m 2)
    unfold q firstIn
    generalize col D (natZ 1) = q1 at c1 ⊢
    generalize col D (natZ 2) = q2 at c2 ⊢
    model
  refine ⟨_,a,fun _ r => r,im (Cantor D) q,im_mem m c e,
    image_fn m c e (fun _ t => im_iff.mpr ⟨_,t,rfl⟩) (fun _ t => im_iff.mp t),?_⟩
  intro x i
  obtain ⟨v,s,u⟩ := t _ i
  obtain ⟨j,b,w,d,rfl⟩ := y _ s
  have z : (good x).Nonempty := ⟨_,mem_sep.mpr ⟨b,_,d,u⟩⟩
  have hx := (mem_powers.mp (mem_sep.mp a).1).2 i
  have g := gd.val (mem_powers.mp hx).1
  obtain ⟨j',b',p,_⟩ := (pick m k o (A := J) fun _ h => h).picks _ g sep_subset z
  have eq := (pair_graphOn.mp p).2
  change j' = firstIn (good x) at eq
  obtain ⟨v',l,w'⟩ := (mem_sep.mp b').2
  obtain ⟨old,_,s₁,s₂⟩ := CodesAD.links m 0 hx l
  refine ⟨_,im_iff.mpr ⟨_,old,rfl⟩,?_⟩
  unfold q
  rwa [s₁,s₂,← eq]

end Pullback

end
end UniversalDet.Literature
