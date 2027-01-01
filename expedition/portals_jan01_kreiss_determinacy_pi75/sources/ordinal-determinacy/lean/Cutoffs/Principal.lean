import Cutoffs.Words

namespace UniversalDet.Cutoffs
noncomputable section
open ZFSet Search.Code Search.Code.Small Measure TA Boundary Forcing
open Limit.Packing
variable {D I J U V X Y A B R F G K L H s t i j x y z a b : Z} {α β γ δ ν κ τ : Ord}

open Intrinsic
local notation "C" => CountableIn

theorem countable_principal (m : ModelsZF D) (hx : X ∈ C D X) (u : FineMeasure D X U) :
    U = point D (C D X) X := by
  have t : AE U fun s => ∀ x ∈ X, x ∈ s := AE.count m u.measure hx
    (P := fun x s => x ∈ s) (by model) (fun x a =>
      (AE.of_mem (u.fine x a)).mono u.measure fun _ _ h => (mem_sep.mp h).2)
  apply agree m u.measure (point_measure m (dom u.measure) hx)
  intro A a
  obtain ⟨s,b,c,d⟩ := (t.and u.measure (.of_mem a)).get u.measure
  have e : s = X := ZFSet.ext fun _ => ⟨fun k => (countable_parts b).2 k,fun k => c _ k⟩
  exact mem_sep.mpr ⟨u.measure.onAlgebra a,e ▸ d⟩

def PointRows (D X Y F Q : Z) :=
  ∀ s ∈ C D X, im s (ev F) ∈ C D Y ∧ ev Q s = point D (C D Y) (im s (ev F))

theorem principal_image (m : ModelsZF D) (dc : DC D) (ta : Weak.Universal D)
    (hx : X ∈ D) (hy : Y ∈ D) (hf : F ∈ D) (f : Onto X Y F) :
    ∃ H Q, TagLaw D X Y H ∧ Rows D (C D X) (C D Y) (quasi D X) H Q ∧ PointRows D X Y F Q := by
  have u := quasi_ultra m dc ta hx
  have w := (Intrinsic.identity m hx u).image m u.measure hx hy hf f
  obtain ⟨H,Q,r,q,v,d,a⟩ := row_build m dc ta u.measure hy w
  have k := countable_in m hy
  refine ⟨H,Q,⟨r,v.first m u.measure k,d,v.firstDiag m hx k u r,a⟩,v,?_⟩
  intro s b
  have l := im_count m b (f := ev F) (by model)
  have hi := (countable_parts l).1
  have t : im s (ev F) ∈ C D Y := by
    apply subset_count m l hi (fun _ c => c)
    intro z e
    obtain ⟨x,h,rfl⟩ := im_iff.mp e
    exact value f.1 ((countable_parts b).2 h)
  have e := countable_principal m l (quasi_ultra m dc ta hi)
  have p := q.1.atIndex b
  refine ⟨t,agree m p (point_measure m k t) ?_⟩
  intro A r
  have ha := (p.parts r).1
  have y := (q.2 _ b (fun x => x ∈ A) (by model)).mp (.of_mem r)
  simp only [ev_graph b,id,e] at y
  exact mem_sep.mpr ⟨p.onAlgebra r,(point_event m (countable_in m hi) l).mp y⟩

theorem principal_both (m : ModelsZF D) (dc : DC D) (ta : Weak.Universal D)
    (hx : X ∈ D) (hy : Y ∈ D) (hf : F ∈ D) (f : Onto X Y F) (hg : G ∈ D) (g : Onto Y X G) :
    ∃ Q P, Coupling D (C D X) (C D Y) (quasi D X) (quasi D Y) Q P ∧
      PointRows D X Y F Q ∧ PointRows D Y X G P := by
  obtain ⟨H,Q,r,q,s⟩ := principal_image m dc ta hx hy hf f
  obtain ⟨J,P,t,p,v⟩ := principal_image m dc ta hy hx hg g
  refine ⟨Q,P,⟨q.1,p.1,?_⟩,s,v⟩
  intro E a
  have b := transpose_mem m (countable_in m hx) (countable_in m hy) a
  exact (q.2 _ a).symm.trans ((tag_swap m dc ta hx hy r t a).trans
    ((p.2 _ b).trans (AE.congr (quasi_ultra m dc ta hy).measure fun _ k =>
      AE.congr (p.1.atIndex k) fun _ i => transpose_pair i k)))

theorem word_rows (m : ModelsZF D) (dc : DC D) (ta : Weak.Universal D)
    (hl : ν.toZFSet ∈ D) (lo : 2 ≤ γ) (le : γ ≤ ν)
    (h : ImageOf D (sequences D γ.toZFSet) ν.toZFSet) :
    let X := sequences D γ.toZFSet
    let Y := sequences D ν.toZFSet
    ∃ F ∈ D, ∃ G ∈ D, Onto X Y F ∧ Onto Y X G ∧
      ∃ Q P, Coupling D (C D X) (C D Y) (quasi D X) (quasi D Y) Q P ∧
        PointRows D X Y F Q ∧ PointRows D Y X G P := by
  have hg : γ.toZFSet ∈ D := le.eq_or_lt.elim (fun e => e.symm ▸ hl) (low m hl)
  obtain ⟨a,b⟩ := both_images m dc hl lo le h
  obtain ⟨F,r,f⟩ := image_onto.mp a
  obtain ⟨G,t,g⟩ := image_onto.mp b
  exact ⟨F,r,G,t,f,g,principal_both m dc ta (sequences_in m hg) (sequences_in m hl) r f t g⟩

end
end UniversalDet.Cutoffs
