import Literature.ProductOrder
namespace UniversalDet.Literature
noncomputable section
open ZFSet Search.Code Search.Code.Small Measure TA Boundary Forcing Integration
variable {D K A B C I J L U V F G H X Y R P Q x y z a b i j s t : Z}
set_option maxHeartbeats 1100000
open Classical
variable {W M N : Z}
namespace ComparisonStep
open Propagation
variable {S T E R' U' V' : Z}


theorem has_coding (m : ModelsZF D) (k : K ∈ D) (o : K.IsOrdinal) (a : Initial D K) :
    Nonempty (Coding D K) := by
  have z := m.product k k
  obtain ⟨w,b⟩ := prioritize m k o
  obtain ⟨Y,y,F,f,p,e⟩ := Listing.max_portion m z w
  have s := small_listing m k o a b p y f
  have l := p.2.1
  have ord := Listing.ordinal_iff.mp p.1
  have inj {i j} (r : i ∈ Y) (t : j ∈ Y) (h : ev F i = ev F j) : i = j := by
    have v := entry l r
    rw [h] at v
    exact Listing.index_unique w ((e _ _).mp v) ((e _ _).mp (entry l t))
  let d := fun x => ⋃₀ Y.sep (fun i => ev F i = x)
  have code : Fn D d := by unfold d; model
  have book (x) (h : x ∈ prod K K) : d x ∈ Y ∧ ev F (d x) = x := by
    obtain ⟨_,_,_,_,_,_,_,r⟩ := portion m z w
    obtain ⟨i,_,v⟩ := r _ h
    have u := (e i x).mpr v
    have hy := (pair_mem_prod.mp (l.1 u)).1
    have g := ev_eq (isFunc_iff.mp l).2.1 u
    have eq : d x = i := singleton_union hy fun j t =>
      ⟨fun q => inj t hy (q.trans g.symm),by rintro rfl; exact g⟩
    rwa [eq,and_iff_right hy]
  let fst := fun i => if i ∈ Y then left (ev F i) else omegaZ
  let snd := fun i => if i ∈ Y then right (ev F i) else omegaZ
  have r := m.omega_mem
  have zero := m.empty
  have fst' : Fn D fst := by unfold fst left; model
  have snd' : Fn D snd := by unfold snd right; model
  refine ⟨⟨d,fst,snd,code,fst',snd',fun _ h _ v =>
    s (book _ (pair_mem_prod.mpr ⟨h,v⟩)).1,?_,?_,?_,?_,?_⟩⟩
  · intro i h j v
    obtain ⟨p,q⟩ := book _ (pair_mem_prod.mpr ⟨h,v⟩)
    simp only [fst,p,ite_true,q,left_pair]
  · intro i h j v
    obtain ⟨p,q⟩ := book _ (pair_mem_prod.mpr ⟨h,v⟩)
    simp only [snd,p,ite_true,q,right_pair]
  · intro i _
    unfold fst
    split
    · obtain ⟨_,b,_,_,t⟩ := mem_prod.mp (value l ‹i ∈ Y›)
      rwa [t,left_pair]
    exact a.1
  · intro i _
    unfold snd
    split
    · obtain ⟨_,_,_,b,t⟩ := mem_prod.mp (value l ‹i ∈ Y›)
      rwa [t,right_pair]
    exact a.1
  intro i h j v u t
  have hp := pair_mem_prod.mpr ⟨h,v⟩
  obtain ⟨q,r⟩ := book _ hp
  have g := ord.mem_trans t q
  obtain ⟨C,_,l',y',v'⟩ := p.have g (entry l g)
  have neq : pair i j ≠ ev F u := fun z => mem_irrefl _ (inj q g (r.trans z) ▸ t)
  have m' : pair i j ∈ C := by
    apply (l'.2 _ hp).mpr
    intro n z c
    have t' := inj (ord.mem_trans z g) q ((ev_eq (isFunc_iff.mp l).2.1 c).trans r.symm)
    exact mem_asymm z (t'.symm ▸ t)
  have less := monotone o (b _ _ v') hp (value l g) m' neq
  simpa only [left_pair,right_pair,fst,snd,g,ite_true] using less

end ComparisonStep

end
end UniversalDet.Literature
