import Continuum.Relative
namespace CanonicalContinuum.Definition
open ZFSet UniversalDet UniversalDet.Forcing UniversalDet.Iteration UniversalDet.Comparison.Hull
open CanonicalContinuum.Matrix CanonicalContinuum.Cone
noncomputable section
variable {M V B C A X Y K G P R I t x y z : Z}
variable {α β γ : Type} {T U : Z → Prop} {Q : Env α → Prop}

def ClosedSet (A : Z) := ∀ x ∈ A, ∀ y ∈ x, y ∈ A

theorem closed_iff : ClosedSet A ↔ A.IsTransitive :=
  ⟨fun h _ a _ b => h _ a _ b,fun h _ a _ b => h _ a b⟩

/-- Ground transitive hulls fit inside arbitrary external transitive witnesses.
No absoluteness of a formula for OD is used. -/
theorem hull (m : ModelsZF B) (k : x ∈ B) (t : Y.IsTransitive) (l : x ∈ Y) :
    ∃ H ∈ B, x ∈ H ∧ H.IsTransitive ∧ H ⊆ Y := by
  let A := rankIn B (x.rank + 1)
  have a : A ∈ B := m.rank_mem (by
    rw [Ordinal.toZFSet_add_one]
    exact m.adjoin (m.rankOrdinal k) (m.rankOrdinal k))
  have i : x ∈ A := rankIn_iff.mpr ⟨k,lt_add_of_pos_right _ zero_lt_one⟩
  have u : A.IsTransitive := rankIn_trans m.trans _
  let D := space B A
  have d : D ∈ B := m.power _ a
  let H := A.sep fun z => ∀ X ∈ D, x ∈ X → ClosedSet X → z ∈ X
  have e : Expressible (fun _ (v : Option (Fin 2) → Z) =>
    ∀ X ∈ v (some 0), v (some 1) ∈ X → ClosedSet X → v none ∈ X) := by
    unfold ClosedSet
    firstOrder
  have h : H ∈ B := e.sep m a ![D,x] (by intro j; fin_cases j; exact d; exact k)
  refine ⟨H,h,mem_sep.mpr ⟨i,fun _ _ p _ => p⟩,?_,?_⟩
  · intro w hw z hz
    obtain ⟨s,p⟩ := mem_sep.mp hw
    exact mem_sep.mpr ⟨u _ s hz,fun _ g y c => c _ (p _ g y c) _ hz⟩
  intro z hz
  obtain ⟨s,p⟩ := mem_sep.mp hz
  by_contra n
  let E := A.sep fun w => ∃ X ∈ D, z ∉ X ∧ ClosedSet X ∧ w ∈ X
  have v : Expressible (fun _ (ρ : Option (Fin 2) → Z) =>
    ∃ X ∈ ρ (some 0), ρ (some 1) ∉ X ∧ ClosedSet X ∧ ρ none ∈ X) := by
    unfold ClosedSet
    firstOrder
  have r : E ∈ B := v.sep m a ![D,z] (by intro j; fin_cases j; exact d; exact m.trans _ a s)
  have tr : ClosedSet E := by
    intro w hw y hy
    obtain ⟨b,X,c,q,g,j⟩ := mem_sep.mp hw
    exact mem_sep.mpr ⟨u _ b hy,X,c,q,g,g _ j _ hy⟩
  have no : z ∉ E := by
    intro b
    obtain ⟨_,_,_,q,_,j⟩ := mem_sep.mp b
    exact q j
  have hit (w) (b : w ∈ A) (c : w ∈ Y) : w ∈ E := by
    induction w using ZFSet.inductionOn with
    | _ w ih =>
      have sub : insert w E ⊆ A := fun _ j =>
        (mem_insert_iff.mp j).elim (fun g => g.symm ▸ b) (fun g => (mem_sep.mp g).1)
      have om : z ∉ insert w E := fun j =>
        (mem_insert_iff.mp j).elim (fun g => n (g.symm ▸ c)) no
      have ct : ClosedSet (insert w E) := by
        intro q hq y hy
        apply mem_insert_iff.mpr
        right
        rcases mem_insert_iff.mp hq with rfl|j
        · exact ih _ hy (u _ b hy) (t _ c hy)
        exact tr _ j _ hy
      exact mem_sep.mpr ⟨b,_,in_space.mpr ⟨sub,m.adjoin (m.trans _ a b) r⟩,
        om,ct,mem_insert_iff.mpr (.inl rfl)⟩
  exact no (p _ (in_space.mpr ⟨sep_subset,r⟩) (hit _ i l) tr)

theorem hod_down (m : ModelsZF B) (s : Shared B C)
    (d : Descent B C ZFSet.IsOrdinal ZFSet.IsOrdinal) : HOD C ⊆ HOD B := by
  have old (x) (h : x ∈ HOD C) : OD B x := by
    induction x using ZFSet.inductionOn with
    | _ x ih =>
      exact od_iff.mpr (bounded_capture m s d (od_iff.mp (HOD.od h))
        fun _ i => (ih _ i (HOD.trans C _ h i)).1)
  intro z hz
  have a := (old _ hz).1
  obtain ⟨H,b,i,u,r⟩ := hull m a (HOD.trans C) hz
  exact mem_sep.mpr ⟨a,H,b,i,u,fun _ k => old _ (r k)⟩

theorem hod_equal (m : ModelsZF B) (s : Shared B C)
    (d : Descent B C ZFSet.IsOrdinal ZFSet.IsOrdinal) (g : Class C ZFSet.IsOrdinal B) :
    HOD C = HOD B := by
  ext y
  refine ⟨fun h => hod_down m s d h,?_⟩
  intro h
  obtain ⟨a,H,b,i,u,r⟩ := mem_sep.mp h
  exact mem_sep.mpr ⟨s.ground a,H,s.ground b,i,u,
    fun _ k => od_iff.mpr (ascend s.ground g (od_iff.mp (r _ k)))⟩

end
end CanonicalContinuum.Definition
