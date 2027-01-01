import Literature.Limits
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


structure Coding (D K : Z) where
  pack : Z → Z
  first : Z → Z
  second : Z → Z
  pack_fn : Fn D pack
  first_fn : Fn D first
  second_fn : Fn D second
  into : ∀ i ∈ K, ∀ j ∈ K, pack (pair i j) ∈ K
  first_at : ∀ i ∈ K, ∀ j ∈ K, first (pack (pair i j)) = i
  second_at : ∀ i ∈ K, ∀ j ∈ K, second (pack (pair i j)) = j
  first_in : ∀ k ∈ K, first k ∈ K
  second_in : ∀ k ∈ K, second k ∈ K
  less : ∀ i ∈ K, ∀ j ∈ K, ∀ k ∈ pack (pair i j), first k ∈ i ∨ second k ∈ j

theorem monotone (o : K.IsOrdinal) (p : LeastPair A y)
    (s : x ∈ prod K K) (t : y ∈ prod K K) (e : x ∈ A) (d : x ≠ y) :
    left y ∈ left x ∨ right y ∈ right x := by
  have a := p.2 _ e
  obtain ⟨i,u,j,v,rfl⟩ := mem_prod.mp s
  obtain ⟨r,b,s,c,rfl⟩ := mem_prod.mp t
  simp only [Propagation.level,left_pair,right_pair] at a ⊢
  by_contra! no
  have l := ((o.mem b).notMem_iff_subset (o.mem u)).mp no.1
  have h := ((o.mem c).notMem_iff_subset (o.mem v)).mp no.2
  have i₁ : i ∪ j ⊆ r ∪ s :=
    fun _ z => mem_union.mpr ((mem_union.mp z).imp (fun x => l x) (fun x => h x))
  have ord (x y) (a : x ∈ K) (b : y ∈ K) : (x ∪ y).IsOrdinal := by
    rcases Game.either_union (o.mem a) (o.mem b) with k|k
    · rw [k]; exact o.mem a
    rw [k]; exact o.mem b
  have eq := (((ord _ _ u v).subset_iff_eq_or_mem (ord _ _ b c)).mp i₁).resolve_right a.1
  have z := (((o.mem u).subset_iff_eq_or_mem (o.mem b)).mp l).resolve_right (a.2 eq).1
  have q := (((o.mem v).subset_iff_eq_or_mem (o.mem c)).mp h).resolve_right ((a.2 eq).2 z)
  apply d
  rw [z,q]

theorem small_listing (m : ModelsZF D) (k : K ∈ D) (o : K.IsOrdinal)
    (a : Initial D K) {w : Selection D (prod K K)}
    (b : ∀ A z, pair A z ∈ w.graph → LeastPair A z)
    (p : Listing.Portion D (prod K K) w.graph Y F)
    (y : Y ∈ D) (f : F ∈ D) : Y ⊆ K := by
  have z := Listing.ordinal_iff.mp p.1
  by_contra bad
  have s : K ∈ Y := Classical.byContradiction fun d => bad ((o.notMem_iff_subset z).mp d)
  have r := entry p.2.1 s
  obtain ⟨j,e,l,n⟩ := boxes_initial m k o a _ (level_mem o (value p.2.1 s))
  refine n ⟨F,f,?_,?_⟩
  · intro x h
    have q := z.mem_trans h s
    obtain ⟨C,_,t,u,v⟩ := p.have q (entry p.2.1 q)
    have xx : ev F K ∈ C := by
      apply (t.2 _ (value p.2.1 s)).mpr
      intro i g d
      have w' := Listing.index_unique w
        (show Listing.Index D (prod K K) w.graph i (ev F K) from
          ⟨Y,y,F,f,p,z.mem_trans g q,d⟩) ⟨Y,y,F,f,p,s,r⟩
      exact mem_asymm g (w'.symm ▸ h)
    exact below_box o (t.1 _ u) e l ((b _ _ v).2 _ xx).1
  intro i l j d eq
  have h := entry p.2.1 (z.mem_trans l s)
  rw [eq] at h
  exact Listing.index_unique w ⟨_,y,_,f,p,z.mem_trans l s,h⟩
    ⟨_,y,_,f,p,z.mem_trans d s,entry p.2.1 (z.mem_trans d s)⟩

end ComparisonStep

end
end UniversalDet.Literature
