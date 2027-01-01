import Continuum.Patch
namespace CanonicalContinuum.Matrix
open ZFSet UniversalDet UniversalDet.Iteration UniversalDet.Search.Code
noncomputable section
variable {M A L U V B C X Y Z' D E F H J i j k x y z : Z}
variable {K R S t u W : Z}

/-- A restriction is represented by its cylinder in the original matrix space.
The bits outside J are all free. No coordinate is renamed. -/
def projectBody (M A J B : Z) :=
  (space M A).sep fun x => ∃ y ∈ B, Agree J x y

def freeOn (A J U : Z) := (U ∩ J) ∪ (A \ J)

theorem freeOn_mem : i ∈ freeOn A J U ↔ (i ∈ U ∧ i ∈ J) ∨ (i ∈ A ∧ i ∉ J) := by
  rw [freeOn,mem_union,mem_inter,mem_sdiff]

theorem freeOn_at (k : i ∈ J) : i ∈ freeOn A J U ↔ i ∈ U :=
  freeOn_mem.trans (by simp [k])

theorem mem_projectBody :
    x ∈ projectBody M A J B ↔ x ∈ space M A ∧ ∃ y ∈ B, Agree J x y := mem_sep

theorem agree_of_project (h : projectBody M A J R ⊆ projectBody M A J S)
    (m : x ∈ space M A) (hx : x ∈ R) : ∃ y ∈ S, Agree J x y :=
  (mem_projectBody.mp (h (mem_projectBody.mpr ⟨m,_,hx,fun _ _ => Iff.rfl⟩))).2

theorem overlap_of_projection (r : Split M A L V R)
    (lo : Lower L J) (eq : projectBody M A J R = projectBody M A J S)
    (maximal : ∀ i ∈ A, i ∉ K → Past L (U ∩ K) i t u → i ∈ J) :
    Overlap A L U K t u R S := by
  intro i hi k h y hy
  have a := maximal i hi k h
  have sub : projectBody M A J R ⊆ projectBody M A J S := fun _ e => eq ▸ e
  obtain ⟨z,hz,w⟩ := agree_of_project sub (r.matrices hy) hy
  exact ⟨z,hz,fun _ _ p => w _ (lo a p),w _ a⟩

namespace Frame
variable (f : Frame M A L)
include f

theorem free_mem (h : J ∈ M) (k : U ∈ M) : freeOn A J U ∈ M :=
  f.model.un (f.model.intersection k h) (f.model.difference f.cells h)

theorem projection_mem (h : J ∈ M) (k : B ∈ M) : projectBody M A J B ∈ M := by
  have e : Expressible (fun _ (v : Option (Fin 2) → Z) =>
      ∃ y ∈ v (some 0), Agree (v (some 1)) (v none) y) := by
    unfold Agree
    firstOrder
  exact e.sep f.model f.matrices ![B,J] (by intro n; fin_cases n; exact k; exact h)

end Frame

namespace Split
variable (b : Split M A L U B)
include b

theorem proj_self (J : Z) : B ⊆ projectBody M A J B :=
  fun _ h => mem_projectBody.mpr ⟨b.matrices h,_,h,fun _ _ => Iff.rfl⟩

theorem project_split (h : J ∈ M) (lo : Lower L J) :
    Split M A L (freeOn A J U) (projectBody M A J B) := by
  have f := b.frame
  refine ⟨f,f.free_mem h b.free,fun _ a =>
    (freeOn_mem.mp a).elim (fun p => b.cells p.1) And.left,
    f.projection_mem h b.body,sep_subset,?_,?_⟩
  · intro x hx
    obtain ⟨y,hy,v⟩ := b.total x hx
    obtain ⟨z,hz,p,q⟩ := merge f.model (b.matrices hy) hx h
    refine ⟨z,mem_projectBody.mpr ⟨hz,y,hy,p⟩,?_⟩
    intro i hi
    rcases freeOn_mem.mp hi with ⟨u,k⟩|⟨_,k⟩
    · exact (v i u).trans (p i k).symm
    exact (q i k).symm
  intro i hi n x hx y hy w
  have j : i ∈ J := Classical.byContradiction fun k => n (freeOn_mem.mpr (.inr ⟨hi,k⟩))
  obtain ⟨_,a,ha,u⟩ := mem_projectBody.mp hx
  obtain ⟨_,z,hz,v⟩ := mem_projectBody.mp hy
  refine (u _ j).trans ((b.det _ hi (fun e => n ((freeOn_at j).mpr e)) _ ha _ hz ?_).trans
    (v _ j).symm)
  intro r hr l
  have p := lo j l
  exact (u _ p).symm.trans ((w r (freeOn_mem.mpr (.inl ⟨hr,p⟩)) l).trans (v _ p))

theorem cylinder (lo : Lower L J) (s : J ⊆ A)
    (free' : ∀ i ∈ A, i ∉ J → i ∈ U) (hx : x ∈ space M A)
    (hy : y ∈ B) (a : Agree J x y) : x ∈ B := by
  obtain ⟨z,hz,w⟩ := b.total x hx
  have t := b.restrict_eq s lo hz hy
    (fun _ k => (w _ (mem_inter.mp k).2).symm.trans (a _ (mem_inter.mp k).1))
  have eq : x = z := by
    ext i
    by_cases hi : i ∈ A
    · by_cases k : i ∈ J
      · exact (a i k).trans (t i k).symm
      exact w _ (free' i hi k)
    exact iff_of_false (fun e => hi ((in_space.mp hx).1 e))
      (fun e => hi ((in_space.mp (b.matrices hz)).1 e))
  exact eq.symm ▸ hz

omit b in
theorem restrict_mono (inc : B ⊆ C) (J : Z) :
    projectBody M A J B ⊆ projectBody M A J C := by
  intro x hx
  obtain ⟨m,y,hy,w⟩ := mem_projectBody.mp hx
  exact mem_projectBody.mpr ⟨m,y,inc hy,w⟩

end Split

end
end CanonicalContinuum.Matrix
