import Continuum.Restriction
namespace CanonicalContinuum.Matrix
open ZFSet UniversalDet UniversalDet.Iteration UniversalDet.Search.Code
noncomputable section
variable {M A L U V B C X Y Z' D E F H J i j k x y z : Z}
variable {K R S t u W : Z}

theorem projected_agree (r : Split M A L (freeOn A J V) R)
    (sub : J ⊆ A) (lo : Lower L J) (hx : x ∈ R) (hy : y ∈ R) (a : Agree V x y) :
    Agree J x y :=
  r.restrict_eq sub lo hx hy (fun _ j => a _ ((freeOn_at (mem_inter.mp j).1).mp (mem_inter.mp j).2))

theorem project_eq (c : Split M A L V C) (r : Split M A L (freeOn A J V) R)
    (sub : J ⊆ A) (lo : Lower L J) (inc : C ⊆ R) :
    projectBody M A J C = R := by
  ext x
  constructor
  · intro p
    obtain ⟨hx,y,hy,j⟩ := mem_projectBody.mp p
    exact r.cylinder lo sub (fun _ i k => freeOn_mem.mpr (.inr ⟨i,k⟩)) hx (inc hy) j
  intro hx
  obtain ⟨y,hy,v⟩ := c.total _ (r.matrices hx)
  exact mem_projectBody.mpr ⟨r.matrices hx,y,hy,projected_agree r sub lo hx (inc hy) v⟩

theorem proj_rule (b : Split M A L U B) (lo : Lower L J)
    (hx : x ∈ projectBody M A J B) (hi : i ∈ A) (hj : i ∈ J) (k : i ∉ U) :
    i ∈ x ↔ bit L U B i x := by
  obtain ⟨_,y,hy,w⟩ := mem_projectBody.mp hx
  exact b.of_trace hi k ⟨_,hy,(fun _ _ l => w _ (lo hj l)),w _ hj⟩

/-- Literal lifting. V is the new common free domain. For a nonempty
lower set, V ⊆ U follows from body inclusion on that set and common levels. -/
theorem lift (b : Split M A L U B) (r : Split M A L (freeOn A J V) R)
    (j : J ∈ M) (sub : J ⊆ A) (lo : Lower L J) (v : V ∈ M) (vu : V ⊆ U)
    (inc : R ⊆ projectBody M A J B) :
    ∃ C, Split M A L V C ∧ C ⊆ B ∧ projectBody M A J C = R := by
  let fn := chooseRule (fun i _ => i ∈ J) (bit L (freeOn A J V) R) (fallback L U B)
  have pol : Policy M A L fn := (cellPolicy b.frame j).branch b.frame r.policy b.fallback_policy
  let C := bodyOf M A V fn
  have c : Split M A L V C := pol.build b.frame v (fun _ h => b.cells (vu h))
  have cr : C ⊆ R := by
    intro x hx
    apply (r.valid (c.matrices hx)).mpr
    intro i hi k
    have m : i ∈ J := Classical.byContradiction fun p => k (freeOn_mem.mpr (.inr ⟨hi,p⟩))
    have n : i ∉ V := fun t => k ((freeOn_at m).mpr t)
    exact ((mem_sep.mp hx).2 _ hi n).trans (by simp [fn,chooseRule,m])
  refine ⟨C,c,?_,project_eq c r sub lo cr⟩
  intro x hx
  apply (b.valid (c.matrices hx)).mpr
  intro i hi k
  by_cases m : i ∈ J
  · exact proj_rule b lo (inc (cr hx)) hi m k
  exact ((mem_sep.mp hx).2 _ hi (fun t => k (vu t))).trans
    (by simp [fn,chooseRule,fallback,m,k])

/-- Thinning uses the original equations outside U and zeroes U minus V. -/
theorem thin (b : Split M A L U B) (v : V ∈ M) (vu : V ⊆ U) :
    ∃ C, Split M A L V C ∧ C ⊆ B := by
  have c := b.fallback_policy.build b.frame v (fun _ h => b.cells (vu h))
  refine ⟨_,c,?_⟩
  intro x hx
  apply (b.valid (c.matrices hx)).mpr
  intro i hi k
  exact ((mem_sep.mp hx).2 _ hi (fun t => k (vu t))).trans (by simp [fallback,chooseRule,k])

theorem projected_thin (r : Split M A L (freeOn A J U) R)
    (j : J ∈ M) (v : V ∈ M) (vu : V ⊆ U) :
    ∃ C, Split M A L (freeOn A J V) C ∧ C ⊆ R := by
  refine thin r (r.frame.free_mem j v) ?_
  intro i h
  rcases freeOn_mem.mp h with ⟨a,k⟩|p
  · exact freeOn_mem.mpr (.inl ⟨vu a,k⟩)
  exact freeOn_mem.mpr (.inr p)

end
end CanonicalContinuum.Matrix
