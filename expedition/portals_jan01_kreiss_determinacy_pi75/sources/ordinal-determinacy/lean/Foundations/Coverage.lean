import Foundations.ClosurePoint

/-! Witness bounds for a formula over one full constructible section.
All existential subformulas use a common destination stage. -/
namespace UniversalDet.Foundations.Construct
noncomputable section
open ZFSet
variable {M X F A B C D : Z} {ι α : Type}

theorem truth_code (φ : Form ι) (x f : α) (g : ι → α) :
    Expressible (fun M v => φ.sat (sectionL M (v x) (v f)) (· ∈ v f) (v ∘ g)) := by
  induction φ generalizing α with
  | eq i j => exact Expressible.eq _ _
  | mem i j => exact Expressible.member _ _
  | pred i => exact Expressible.member _ _
  | neg p ih => exact (ih x f g).neg
  | conj p q l r => exact (l x f g).conj (r x f g)
  | ex p ih =>
    have c : Expressible (fun M (v : α → Z) => ∃ y ∈ M,
        RelL M (v x) (v f) y ∧
        p.sat (sectionL M (v x) (v f)) (· ∈ v f) (bindVar y (v ∘ g))) := by
      apply Expressible.bound
      apply Expressible.conj (rel_code _ _ _)
      have e := ih (some x) (some f) (Option.map g)
      refine Block.change e ?_
      intro W v
      rw [show v ∘ Option.map g = bindVar (v none) ((v ∘ some) ∘ g)
        from funext fun i => by cases i <;> rfl]
      rfl
    refine Block.change c ?_
    intro W v
    constructor
    · rintro ⟨y,k,t,r⟩
      exact ⟨y,mem_sep.mpr ⟨k,t⟩,r⟩
    rintro ⟨y,h,r⟩
    exact ⟨y,(mem_sep.mp h).1,(mem_sep.mp h).2,r⟩

def Witness (φ : Form (Option ι)) : Block.Predicate (Fin 2) ι :=
  fun M v u y => RelL M (v 0) (v 1) y ∧
    φ.sat (sectionL M (v 0) (v 1)) (· ∈ v 1) (bindVar y u)

theorem witness_code (φ : Form (Option ι)) : Block.Described (Witness φ) := by
  intro β f g y
  apply Expressible.conj (rel_code _ _ _)
  refine Block.change (truth_code φ (f 0) (f 1) (fun i => Option.elim i y g)) ?_
  intro W v
  rw [show v ∘ (fun i => Option.elim i y g) = bindVar (v y) (v ∘ g)
    from funext fun i => by cases i <;> rfl]
  rfl

def Cover (M X F A B : Z) {ι : Type} : Form ι → Prop
  | .eq _ _ | .mem _ _ | .pred _ => True
  | .neg p => Cover M X F A B p
  | .conj p q => Cover M X F A B p ∧ Cover M X F A B q
  | .ex p => Cover M X F A B p ∧ Block.Collects (Witness p) M ![X,F] A B

theorem cover_code [fi : Fintype ι] (φ : Form ι) (x f a b : α) :
    Expressible (fun M v => Cover M (v x) (v f) (v a) (v b) φ) := by
  induction φ generalizing fi with
  | eq | mem | pred =>
    exact Block.change (Expressible.eq x x) (fun _ _ => by simp [Cover])
  | neg p ih => exact ih
  | conj p q l r => exact l.conj r
  | ex p ih =>
    apply Expressible.conj ih
    refine Block.change (Block.collects_code (P := Witness p) (witness_code p) ![x,f] a b) ?_
    intro W v
    rw [show v ∘ ![x,f] = ![v x,v f] from funext fun i => by fin_cases i <;> rfl]

theorem Cover.mono {φ : Form ι} (h : Cover M X F A B φ) (l : C ⊆ A) (r : B ⊆ D) :
    Cover M X F C D φ := by
  induction φ with
  | eq | mem | pred => exact True.intro
  | neg p ih => exact ih h
  | conj p q i j => exact ⟨i h.1,j h.2⟩
  | ex p ih =>
    refine ⟨ih h.1,fun u hu e => ?_⟩
    obtain ⟨y,k,t⟩ := h.2 u (fun i => l (hu i)) e
    exact ⟨_,r k,t⟩

theorem cover_exists [fi : Fintype ι] (m : ModelsZF M) (hx : X ∈ M) (hf : F ∈ M)
    (ha : A ∈ M) (φ : Form ι) : ∃ B ∈ M, Cover M X F A B φ := by
  induction φ generalizing fi with
  | eq | mem | pred => exact ⟨_,m.empty,True.intro⟩
  | neg p ih => exact ih
  | conj p q i j =>
    obtain ⟨_,hb,u⟩ := i
    obtain ⟨_,hc,v⟩ := j
    exact ⟨_,m.un hb hc,u.mono (fun _ h => h) (fun _ h => mem_union.mpr (.inl h)),
      v.mono (fun _ h => h) (fun _ h => mem_union.mpr (.inr h))⟩
  | ex p ih =>
    obtain ⟨_,hb,u⟩ := ih
    obtain ⟨C,hc,v⟩ := Block.collection (P := Witness p) m ha (witness_code p)
      (show InModel M ![X,F] by intro i; fin_cases i; exact hx; exact hf)
    refine ⟨_,m.un hb hc,u.mono (fun _ h => h) (fun _ h => mem_union.mpr (.inl h)),?_⟩
    intro z hz k
    obtain ⟨_,h,t⟩ := v _ hz k
    exact ⟨_,mem_union.mpr (.inr h),t⟩

end
end UniversalDet.Foundations.Construct
