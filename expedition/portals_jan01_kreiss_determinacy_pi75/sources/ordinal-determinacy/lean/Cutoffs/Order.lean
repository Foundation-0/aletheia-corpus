import Cutoffs.Basic

namespace UniversalDet.Cutoffs
noncomputable section
open ZFSet Search.Code Search.Code.Small Measure TA Boundary Forcing
open Limit.Packing
variable {D I J U V X Y A B R F G K L H s t i j x y z a b : Z} {α β γ δ ν κ τ : Ord}

/-- An internal order isomorphism from the ordinal B to the given set of ordinals A. -/
def OrderType (D A B : Z) :=
  B ∈ D ∧ B.IsOrdinal ∧ ∃ F ∈ D, IsFunc B A F ∧
    (∀ x ∈ A, ∃ i ∈ B, ev F i = x) ∧
    ∀ i ∈ B, ∀ j ∈ B, i ∈ j ↔ ev F i ∈ ev F j

/-- The canonical selection graph is fixed once for the ambient ordinal L. -/
def At (D L A i x : Z) := Listing.Index D A (pickGraph D L) i x

theorem at_before (m : ModelsZF D) (hl : L ∈ D) (o : L.IsOrdinal) (s : A ⊆ L)
    (a : At D L A i x) (b : At D L A j y) (h : i ∈ j) : x ∈ y := by
  obtain ⟨B,hb,F,hf,p,k,e⟩ := b
  let q := pick m hl o s
  have oi := (Listing.ordinal_iff.mp p.1).mem_trans h k
  have ex : pair i x ∈ F := by
    obtain ⟨z,r,_⟩ := p.2.1.2 _ oi
    rw [Listing.value_unique q a ⟨B,hb,F,hf,p,oi,r⟩]
    exact r
  obtain ⟨C,hc,u,hy,d⟩ := p.have k e
  obtain ⟨P,hP,v,hx,r⟩ := p.have oi ex
  have yp : y ∈ P := (v.2 _ (u.1 _ hy)).mpr fun t ht =>
    (u.2 _ (u.1 _ hy)).mp hy t ((Listing.ordinal_iff.mp p.1).mem_trans' ht h k)
  have eq : x = firstIn P := (pair_graphOn.mp r).2
  have no : y ∉ x := eq.symm ▸ (first o (A := P) (fun _ z => s (v.1 _ z)) ⟨_,hx⟩).2 _ yp
  rcases (o.mem (s (v.1 _ hx))).mem_trichotomous (o.mem (s (u.1 _ hy))) with l|l|l
  · exact l
  · exact ((u.2 _ (u.1 _ hy)).mp hy i h (l ▸ ex)).elim
  exact (no l).elim

theorem enumeration (m : ModelsZF D) (hl : L ∈ D) (o : L.IsOrdinal)
    (ha : A ∈ D) (s : A ⊆ L) :
    ∃ B, OrderType D A B ∧ (∀ i, i ∈ B ↔ ∃ x ∈ A, At D L A i x) ∧
      ∀ x ∈ A, ∃ i ∈ B, At D L A i x := by
  let q := pick m hl o s
  obtain ⟨B,hb,F,hf,p,e⟩ := Listing.max_portion m ha q
  have f := p.2.1
  have ob := Listing.ordinal_iff.mp p.1
  have ind (i : Z) (hi : i ∈ B) : At D L A i (ev F i) := (e _ _).mp (entry f hi)
  have full (x : Z) (hx : x ∈ A) : ∃ i ∈ B, At D L A i x := by
    obtain ⟨_,_,_,_,_,_,_,z⟩ := portion m ha q
    obtain ⟨i,_,t⟩ := z _ hx
    exact ⟨i,(pair_mem_prod.mp (f.1 ((e _ _).mpr t))).1,t⟩
  refine ⟨B,⟨hb,ob,F,hf,f,?_,?_⟩,?_,full⟩
  · intro x a
    obtain ⟨i,b,t⟩ := full _ a
    exact ⟨i,b,Listing.value_unique q (ind _ b) t⟩
  · intro i a j b
    refine ⟨at_before m hl o s (ind _ a) (ind _ b),?_⟩
    intro h
    rcases (ob.mem a).mem_trichotomous (ob.mem b) with k|k|k
    · exact k
    · subst j; exact (mem_irrefl _ h).elim
    exact (mem_irrefl _ ((o.mem (s (value f a))).mem_trans h
      (at_before m hl o s (ind _ b) (ind _ a) k))).elim
  intro i
  exact ⟨fun a => ⟨_,value f a,ind _ a⟩,
    fun ⟨_,_,t⟩ => (pair_mem_prod.mp (f.1 ((e _ _).mpr t))).1⟩

theorem previous (m : ModelsZF D) (hl : L ∈ D) (o : L.IsOrdinal) (s : A ⊆ L)
    (a : At D L A i x) : Emb D i (A ∩ x) := by
  obtain ⟨B,hb,F,hf,p,k,e⟩ := a
  let q := pick m hl o s
  have r (j : Z) (hj : j ∈ i) : At D L A j (ev F j) :=
    ⟨B,hb,F,hf,p,(Listing.ordinal_iff.mp p.1).mem_trans hj k,
      entry p.2.1 ((Listing.ordinal_iff.mp p.1).mem_trans hj k)⟩
  refine ⟨F,hf,fun _ b => mem_inter.mpr ⟨Listing.Index.element (r _ b),
    at_before m hl o s (r _ b) ⟨B,hb,F,hf,p,k,e⟩ b⟩,?_⟩
  intro j b t c l
  exact Listing.index_unique q (r _ b) (l.symm ▸ r _ c)

end
end UniversalDet.Cutoffs
