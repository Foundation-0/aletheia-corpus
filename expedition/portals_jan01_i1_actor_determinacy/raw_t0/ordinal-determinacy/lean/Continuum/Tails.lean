import Continuum.Suffices
namespace CanonicalContinuum.Coding
open ZFSet UniversalDet UniversalDet.Forcing UniversalDet.Iteration UniversalDet.Search.Code
open CanonicalContinuum.Matrix
noncomputable section
variable {M I R K C D B E F G J H U V X A L x y z t u i j a b c : Z}

variable {κ : UniversalDet.Ord} {p q r s T : Z}
local notation "λ₀" => κ.toZFSet
local notation "P₀" => poset M I R λ₀ I
local notation "S₀" => inclusion P₀

theorem above_two (o : K.IsOrdinal) (w : Omega.Unbounded K C) (xk : x ∈ K) (yk : y ∈ K) :
    ∃ z ∈ K, x ∈ z ∧ y ∈ z ∧ z ∈ C := by
  rcases (o.mem xk).subset_total (o.mem yk) with s|s
  · obtain ⟨z,hz,u,v⟩ := w y yk
    rcases ((o.mem xk).subset_iff_eq_or_mem (o.mem yk)).mp s with rfl|h
    · exact ⟨z,hz,u,u,v⟩
    exact ⟨z,hz,(o.mem hz).isTransitive _ u h,u,v⟩
  obtain ⟨z,hz,u,v⟩ := w x xk
  rcases ((o.mem yk).subset_iff_eq_or_mem (o.mem xk)).mp s with rfl|h
  · exact ⟨z,hz,u,u,v⟩
  exact ⟨z,hz,u,(o.mem hz).isTransitive _ u h,v⟩

theorem closed_tail (o : K.IsOrdinal) (h : H ∈ K) (c : Omega.Closed K C) :
    Omega.Closed K (C \ H) := by
  refine ⟨fun _ z => c.1 _ (mem_sdiff.mp z).1,?_,?_⟩
  · intro x hx
    obtain ⟨z,hz,l,k,v⟩ := above_two o c.2.1 hx h
    exact ⟨z,hz,l,mem_sdiff.mpr ⟨v,fun i => mem_irrefl H ((o.mem h).isTransitive _ i k)⟩⟩
  intro x hx a w
  refine mem_sdiff.mpr ⟨c.2.2 _ hx a ?_,?_⟩
  · intro y hy
    obtain ⟨z,hz,l,v⟩ := w _ hy
    exact ⟨_,hz,l,(mem_sdiff.mp v).1⟩
  intro i
  obtain ⟨_,y,_⟩ := a.1
  obtain ⟨z,hz,_,v⟩ := w _ y
  exact (mem_sdiff.mp v).2 ((o.mem h).isTransitive _ i hz)

def splice (C H D : Z) := (C ∩ H) ∪ D

theorem closed_splice (o : K.IsOrdinal) (h : H ∈ K) (nl : ¬ Limit.NoLast H)
    (c : Omega.Closed K C) (d : Omega.Closed K D) (s : D ⊆ C \ H) :
    Omega.Closed K (splice C H D) := by
  have sub : splice C H D ⊆ C := fun _ v => (mem_union.mp v).elim
    (fun i => (mem_inter.mp i).1) (fun i => (mem_sdiff.mp (s i)).1)
  refine ⟨fun _ i => c.1 _ (sub i),?_,?_⟩
  · intro x hx
    obtain ⟨y,hy,l,v⟩ := d.2.1 _ hx
    exact ⟨_,hy,l,mem_union.mpr (.inr v)⟩
  intro x hx a w
  apply mem_union.mpr
  rcases (o.mem hx).mem_trichotomous (o.mem h) with i|rfl|i
  · refine .inl (mem_inter.mpr ⟨c.2.2 _ hx a ?_,i⟩)
    intro y hy
    obtain ⟨z,hz,l,v⟩ := w _ hy
    exact ⟨_,hz,l,sub v⟩
  · exact (nl a).elim
  refine .inr (d.2.2 _ hx a ?_)
  intro y hy
  obtain ⟨z,hz,l,k,v⟩ := above_two (o.mem hx) w hy i
  rcases mem_union.mp v with t|t
  · exact (mem_irrefl H ((o.mem h).isTransitive _ (mem_inter.mp t).2 k)).elim
  exact ⟨_,hz,l,t⟩

theorem prod_tail : prod I C \ prod I H = prod I (C \ H) := by
  ext x
  constructor
  · intro hx
    obtain ⟨p,q⟩ := mem_sdiff.mp hx
    obtain ⟨i,hi,a,ha,rfl⟩ := mem_prod.mp p
    exact pair_mem_prod.mpr ⟨hi,mem_sdiff.mpr ⟨ha,fun v => q (pair_mem_prod.mpr ⟨hi,v⟩)⟩⟩
  intro hx
  obtain ⟨i,hi,a,ha,rfl⟩ := mem_prod.mp hx
  have t := mem_sdiff.mp ha
  exact mem_sdiff.mpr ⟨pair_mem_prod.mpr ⟨hi,t.1⟩,fun e => t.2 (pair_mem_prod.mp e).2⟩

theorem prod_prefix : prod I C ∩ prod I H = prod I (C ∩ H) := by
  ext x
  constructor
  · intro hx
    obtain ⟨p,q⟩ := mem_inter.mp hx
    obtain ⟨i,hi,a,ha,rfl⟩ := mem_prod.mp p
    exact pair_mem_prod.mpr ⟨hi,mem_inter.mpr ⟨ha,(pair_mem_prod.mp q).2⟩⟩
  intro hx
  obtain ⟨i,hi,a,ha,rfl⟩ := mem_prod.mp hx
  have t := mem_inter.mp ha
  exact mem_inter.mpr ⟨pair_mem_prod.mpr ⟨hi,t.1⟩,pair_mem_prod.mpr ⟨hi,t.2⟩⟩

theorem prod_splice : (prod I C ∩ prod I H) ∪ prod I D = prod I (splice C H D) := by
  rw [prod_prefix]
  ext x
  constructor
  · intro hx
    rcases mem_union.mp hx with t|t
    · obtain ⟨i,hi,a,ha,rfl⟩ := mem_prod.mp t
      exact pair_mem_prod.mpr ⟨hi,mem_union.mpr (.inl ha)⟩
    obtain ⟨i,hi,a,ha,rfl⟩ := mem_prod.mp t
    exact pair_mem_prod.mpr ⟨hi,mem_union.mpr (.inr ha)⟩
  intro hx
  obtain ⟨i,hi,a,ha,rfl⟩ := mem_prod.mp hx
  exact mem_union.mpr ((mem_union.mp ha).imp (fun i => pair_mem_prod.mpr ⟨hi,i⟩)
    (fun i => pair_mem_prod.mpr ⟨hi,i⟩))

theorem splice_prefix (s : D ⊆ C \ H) : splice C H D ∩ H = C ∩ H := by
  ext x
  constructor
  · intro v
    obtain ⟨l,k⟩ := mem_inter.mp v
    exact (mem_union.mp l).elim id fun t => ((mem_sdiff.mp (s t)).2 k).elim
  exact fun i => mem_inter.mpr ⟨mem_union.mpr (.inl i),(mem_inter.mp i).2⟩


end
end CanonicalContinuum.Coding
