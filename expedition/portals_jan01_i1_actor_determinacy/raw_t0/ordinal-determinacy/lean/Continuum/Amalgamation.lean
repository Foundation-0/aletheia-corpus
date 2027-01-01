import Continuum.Lift
namespace CanonicalContinuum.Matrix
open ZFSet UniversalDet UniversalDet.Iteration UniversalDet.Search.Code
noncomputable section
variable {M A L U V B C X Y Z' D E F H J i j k x y z : Z}
variable {K R S t u W : Z}


theorem lower_union (j : Lower L J) (k : Lower L K) : Lower L (J ∪ K) := by
  intro x y h v
  exact mem_union.mpr ((mem_union.mp h).imp (fun p => j p v) (fun p => k p v))

theorem lower_inter (j : Lower L J) (k : Lower L K) : Lower L (J ∩ K) := by
  intro x y h v
  exact mem_inter.mpr ⟨j (mem_inter.mp h).1 v,k (mem_inter.mp h).2 v⟩

theorem joint (r : Split M A L (freeOn A J V) R)
    (s : Split M A L (freeOn A K V) S) (j : J ∈ M) (k : K ∈ M)
    (lj : Lower L J) (lk : Lower L K) (aj : J ⊆ A) (ak : K ⊆ A)
    (v : V ∈ M) (va : V ⊆ A)
    (eq : projectBody M A (J ∩ K) R = projectBody M A (J ∩ K) S) :
    Split M A L (freeOn A (J ∪ K) V) (R ∩ S) := by
  have f := r.frame
  have m := f.model
  refine ⟨f,f.free_mem (m.un j k) v,
    fun _ h => (freeOn_mem.mp h).elim (fun y => va y.1) And.left,
    m.intersection r.body s.body,fun _ h => r.matrices (mem_inter.mp h).1,?_,?_⟩
  · intro x hx
    obtain ⟨y,hy,a⟩ := r.total _ hx
    obtain ⟨z,hz,b⟩ := s.total _ hx
    have sub : projectBody M A (J ∩ K) R ⊆ projectBody M A (J ∩ K) S := fun _ h => eq ▸ h
    obtain ⟨w,hw,c⟩ := agree_of_project sub (r.matrices hy) hy
    have sy : Agree (J ∩ K) w z := by
      apply s.restrict_eq (fun _ p => aj (mem_inter.mp p).1) (lower_inter lj lk) hw hz
      intro i hi
      obtain ⟨e,u⟩ := mem_inter.mp hi
      obtain ⟨ij,ik⟩ := mem_inter.mp e
      have iv := (freeOn_at ik).mp u
      exact (c i e).symm.trans ((a _ ((freeOn_at ij).mpr iv)).symm.trans (b _ u))
    obtain ⟨t,ht,p,q⟩ := merge m (r.matrices hy) (s.matrices hz) j
    have l : t ∈ R :=
      r.cylinder lj aj (fun _ i n => freeOn_mem.mpr (.inr ⟨i,n⟩)) ht hy p
    have o : t ∈ S := by
      apply s.cylinder lk ak (fun _ i n => freeOn_mem.mpr (.inr ⟨i,n⟩)) ht hz
      intro i ik
      by_cases ij : i ∈ J
      · have e := mem_inter.mpr ⟨ij,ik⟩
        exact (p _ ij).trans ((c _ e).trans (sy _ e))
      exact q _ ij
    refine ⟨t,mem_inter.mpr ⟨l,o⟩,?_⟩
    intro i hi
    by_cases ij : i ∈ J
    · have iv := (freeOn_at (mem_union.mpr (.inl ij) : i ∈ J ∪ K)).mp hi
      exact (a _ ((freeOn_at ij).mpr iv)).trans (p _ ij).symm
    apply Iff.trans _ (q i ij).symm
    apply b
    rcases freeOn_mem.mp hi with ⟨iv,iu⟩|⟨ia,no⟩
    · exact freeOn_mem.mpr (.inl ⟨iv,(mem_union.mp iu).resolve_left ij⟩)
    exact freeOn_mem.mpr (.inr ⟨ia,fun t => no (mem_union.mpr (.inr t))⟩)
  intro i hi n x hx y hy past
  have iu : i ∈ J ∪ K := Classical.byContradiction fun t => n (freeOn_mem.mpr (.inr ⟨hi,t⟩))
  have iv : i ∉ V := fun t => n ((freeOn_at iu).mpr t)
  rcases mem_union.mp iu with ij|ik
  · refine r.det i hi (fun t => iv ((freeOn_at ij).mp t)) _ (mem_inter.mp hx).1
      _ (mem_inter.mp hy).1 ?_
    intro d hd l
    exact past _ ((freeOn_at (lower_union lj lk iu l)).mpr ((freeOn_at (lj ij l)).mp hd)) l
  refine s.det i hi (fun t => iv ((freeOn_at ik).mp t)) _ (mem_inter.mp hx).2
    _ (mem_inter.mp hy).2 ?_
  intro d hd l
  exact past _ ((freeOn_at (lower_union lj lk iu l)).mpr ((freeOn_at (lk ik l)).mp hd)) l

theorem combine (b : Split M A L U B) (lj : Lower L J) (lk : Lower L K)
    (aj : J ⊆ A) (ak : K ⊆ A) (p : R ⊆ projectBody M A J B) (q : S ⊆ projectBody M A K B) :
    R ∩ S ⊆ projectBody M A (J ∪ K) B := by
  intro x h
  obtain ⟨hx,y,hy,c⟩ := mem_projectBody.mp (p (mem_inter.mp h).1)
  obtain ⟨_,z,hz,d⟩ := mem_projectBody.mp (q (mem_inter.mp h).2)
  obtain ⟨w,hw,a⟩ := b.total _ hx
  have j := b.restrict_eq aj lj hy hw
    (fun _ e => (c _ (mem_inter.mp e).1).symm.trans (a _ (mem_inter.mp e).2))
  have k := b.restrict_eq ak lk hz hw
    (fun _ e => (d _ (mem_inter.mp e).1).symm.trans (a _ (mem_inter.mp e).2))
  exact mem_projectBody.mpr ⟨hx,w,hw,fun i e => (mem_union.mp e).elim
    (fun t => (c _ t).trans (j _ t)) (fun t => (d _ t).trans (k _ t))⟩

theorem amalgamate (b : Split M A L U B) (r : Split M A L (freeOn A J V) R)
    (s : Split M A L (freeOn A K V) S) (j : J ∈ M) (k : K ∈ M)
    (lj : Lower L J) (lk : Lower L K) (aj : J ⊆ A) (ak : K ⊆ A)
    (v : V ∈ M) (vu : V ⊆ U)
    (p : R ⊆ projectBody M A J B) (q : S ⊆ projectBody M A K B)
    (eq : projectBody M A (J ∩ K) R = projectBody M A (J ∩ K) S) :
    ∃ C, Split M A L V C ∧ C ⊆ B ∧ projectBody M A J C = R ∧ projectBody M A K C = S := by
  have w := joint r s j k lj lk aj ak v (fun _ h => b.cells (vu h)) eq
  have sub : J ∪ K ⊆ A := fun _ h => (mem_union.mp h).elim (fun a => aj a) (fun a => ak a)
  obtain ⟨C,c,l,a⟩ := lift b w (b.frame.model.un j k) sub (lower_union lj lk) v vu
    (combine b lj lk aj ak p q)
  have inc : C ⊆ R ∩ S := fun _ y => a ▸ c.proj_self (J ∪ K) y
  exact ⟨C,c,l,project_eq c r aj lj (fun _ h => (mem_inter.mp (inc h)).1),
    project_eq c s ak lk (fun _ h => (mem_inter.mp (inc h)).2)⟩

end
end CanonicalContinuum.Matrix
