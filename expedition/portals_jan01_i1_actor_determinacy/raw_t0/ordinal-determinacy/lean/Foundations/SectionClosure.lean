import Foundations.StageReflection

/-! Any subclass of a section which is definable there with parameters
and its predicate, and bounded by an ambient set, is in the section. -/
namespace UniversalDet.Foundations.Construct
noncomputable section
open ZFSet Search.Code
variable {M X F B D a : Z} {ι : Type}

theorem tuple_stage [Fintype ι] (m : ModelsZF M) (hx : X ∈ M) (hf : F ∈ M)
    {v : ι → Z} (hv : InModel (sectionL M X F) v) :
    ∃ α : Ord, α.toZFSet ∈ M ∧ InModel (stage X F α) v := by
  classical
  suffices ∀ s : Finset ι, ∃ α : Ord, α.toZFSet ∈ M ∧ ∀ i ∈ s, v i ∈ stage X F α by
    obtain ⟨α,hi,k⟩ := this Finset.univ
    exact ⟨_,hi,fun i => k i (Finset.mem_univ _)⟩
  intro s
  induction s using Finset.induction_on with
  | empty => exact ⟨0,by simpa using m.empty,by simp⟩
  | @insert i s _ ih =>
    obtain ⟨α,l,u⟩ := ih
    obtain ⟨β,k,h⟩ := (mem_section m hx hf).mp (hv i)
    refine ⟨max α β,?_,?_⟩
    · rcases le_total α β with t|t
      · rwa [max_eq_right t]
      rwa [max_eq_left t]
    intro j hj
    rcases Finset.mem_insert.mp hj with rfl|t
    · exact mono (le_max_right _ _) h
    exact mono (le_max_left _ _) (u j t)

theorem as_definition [Fintype ι] {J : Z} {P : Z → (Option ι → Z) → Prop}
    (c : Expressible P) (t : J.IsTransitive) (v : ι → Z) (hv : InModel J v)
    (eq : ∀ b, b ∈ B ↔ b ∈ J ∧ P J (bindVar b v)) : Definable J F B := by
  obtain ⟨φ,r⟩ := c
  let e := Fintype.equivFin ι
  refine ⟨fun _ h => ((eq _).mp h).1,_,Search.Code.rename (Option.map e) φ,
    v ∘ e.symm,fun i => hv _,?_⟩
  intro x h
  rw [eq,and_iff_right h,sat_rename]
  have k : bindVar x (v ∘ e.symm) ∘ Option.map e = bindVar x v := by
    funext i
    cases i with
    | none => rfl
    | some i => exact congrArg v (e.symm_apply_apply i)
  rw [k]
  exact (r _ t _ _ (by rintro (_|i); exact h; exact hv i)).symm

variable (m : ModelsZF M) (hx : X ∈ M) (hf : F ∈ M)
include m hx hf

theorem comprehension (hd : D ∈ M) (b : B ⊆ D) (defn : Definable (sectionL M X F) F B) :
    B ∈ sectionL M X F := by
  obtain ⟨s,n,φ,v,hv,t⟩ := defn
  obtain ⟨α,hi,l⟩ := tuple_stage m hx hf hv
  obtain ⟨β,hj,k⟩ := bound m hx hf hd
  have hm : (max α β).toZFSet ∈ M := by
    rcases le_total α β with h|h
    · rwa [max_eq_right h]
    rwa [max_eq_left h]
  obtain ⟨δ,lt,hh,r⟩ := reflects m hx hf hm φ
  have sub : B ⊆ stage X F δ := fun _ u => mono ((le_max_right _ _).trans lt.le)
    (k _ (b u) (mem_sep.mp (s u)).2)
  refine defined m hx hf hh ⟨sub,n,φ,v,fun i => mono ((le_max_left _ _).trans lt.le) (l i),?_⟩
  intro x h
  rw [t _ (stage_sub m hx hf hh h)]
  exact (r _ (by
    rintro (_|i)
    · exact h
    exact mono ((le_max_left _ _).trans lt.le) (l i))).symm

theorem write [Fintype ι] (tx : X.IsTransitive) (hd : D ∈ M) (b : B ⊆ D)
    {P : Z → (Option ι → Z) → Prop} (c : Expressible P) (v : ι → Z) (hv : InModel (sectionL M X F) v)
    (eq : ∀ z, z ∈ B ↔ z ∈ sectionL M X F ∧ P (sectionL M X F) (bindVar z v)) :
    B ∈ sectionL M X F :=
  comprehension m hx hf hd b (as_definition c (transitive m hx hf tx) v hv eq)

theorem amenable (tx : X.IsTransitive) (ha : a ∈ sectionL M X F) :
    a ∩ F ∈ sectionL M X F := by
  have t := transitive m hx hf tx
  refine comprehension m hx hf (subset _ _ _ ha) (fun _ k => (mem_inter.mp k).1)
    ⟨fun _ k => t _ ha (mem_inter.mp k).1,1,.conj (.mem none (some 0)) (.pred none),
      fun _ => a,fun _ => ha,fun _ _ => mem_inter⟩

end
end UniversalDet.Foundations.Construct
