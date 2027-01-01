import MLRelift

/-! Represent a uniform first-order test on a generic as a relation
    in the ground, closed under strengthening its input conditions. -/
namespace UniversalDet.MitchellChoice.Relabel
noncomputable section
open ZFSet Forcing Iteration TA Search.Code Reread
variable {D P R G t A : Z} {α : Type} [Fintype α]

def OpenRight (R A : Z) :=
  ∀ x p q, pair x p ∈ A → relates R q p → pair x q ∈ A

def Mention (φ : Form (Option α)) : Binary (Three α) :=
  fun M v x q => ∃ u ∈ M, Trace Collects M (v none) x u ∧
    forces M (v (some none)) (v (some (some none))) q φ
      (bindVar u (fun i => v (some (some (some i)))))

omit [Fintype α] in
theorem mention_code (φ : Form (Option α)) : Definable (Mention φ) := by
  intro β f x y
  unfold Mention
  apply Expressible.bound
  apply Expressible.conj
  · apply trace_code collects_code
  let u := fun i => some (f (some (some (some i))))
  have h := forces_code φ (some (f (some none))) (some (f (some (some none)))) (some y)
    (put none u)
  simp only [compose_put] at h
  exact h

theorem internal {U : Z} (m : ModelsZF D) (k : U ∈ D) {F : Binary α}
    (c : Definable F) {v : α → Z} (hv : InModel D v) : filterPairs U (F D v) ∈ D := by
  let f := Fintype.equivFin α
  have code : Definable (α := Fin (Fintype.card α)) (fun M w => F M (w ∘ f)) := by
    intro β h x y
    exact c (h ∘ f) x y
  have u : InModel D (v ∘ f.symm) := fun i => hv _
  have z := internal_pairs m k (@code) u
  have e : (v ∘ f.symm) ∘ f = v := funext fun i => congrArg v (f.symm_apply_apply i)
  change filterPairs U (F D ((v ∘ f.symm) ∘ f)) ∈ D at z
  rwa [e] at z

theorem uniform_pull (b : Base D P R) (top : IsTop P R t)
    {V : Z → Z → Z → (α → Z) → Prop}
    (defn : Expressible (fun W (v : Two α → Z) =>
      V W (v (some none)) (v none) (v ∘ some ∘ some)))
    {v : α → Z} (hv : InModel D v) :
    ∃ A ∈ D, A ⊆ prod P P ∧ OpenRight R A ∧ ∀ g, Generic D P R g →
      ∀ x ∈ P, x ∈ Iteration.pull P A g ↔ V (extension D g) g x v := by
  obtain ⟨N,n,valN⟩ := uniformGeneric b top
  obtain ⟨φ,eq⟩ := defn
  have ht := b.point top.1
  let z := bindVar N (check t ∘ v)
  have hz : InModel D z :=
    (show InModel D (check t ∘ v) from fun i => check_mem b.model ht (hv i)).cons n
  let w := bindVar t (bindVar P (bindVar R z))
  have k := b.order.conditions
  have hw : InModel D w := ((hz.cons b.order.order).cons k).cons ht
  let A := filterPairs (prod P P) (Mention φ D w)
  have code : Definable (Mention φ) := mention_code φ
  have hA : A ∈ D := internal b.model (b.model.product k k) (@code) hw
  have sub : A ⊆ prod P P := by unfold A filterPairs; exact sep_subset
  have hit (x q : Z) (hx : x ∈ P) (hq : q ∈ P) :
      pair x q ∈ A ↔ forces D P R q φ (bindVar (check t x) z) := by
    rw [show A = filterPairs (prod P P) (Mention φ D w) from rfl,
      pair_filterPairs,and_iff_right (pair_mem_prod.mpr ⟨hx,hq⟩)]
    have a := b.point hx
    constructor
    · rintro ⟨u,hu,h,f⟩
      rw [(check_iff b.model ht a hu).mp h] at f
      exact f
    intro f
    have c := check_mem b.model ht a
    exact ⟨_,c,(check_iff b.model ht a c).mpr rfl,f⟩
  refine ⟨A,hA,sub,?_,?_⟩
  · intro x p q h r
    obtain ⟨hx,hp⟩ := pair_mem_prod.mp (sub h)
    exact (hit _ _ hx (b.left r)).mpr (b.monotone r ((hit _ _ hx hp).mp h))
  intro g gen x hx
  have y : val g ∘ z = bindVar g v := by
    funext i
    cases i with
    | none => exact valN _ gen
    | some i => exact val_check (top.member gen) _
  have r := b.truth gen φ _ (hz.cons (check_mem b.model ht (b.point hx)))
  rw [val_bind,y,val_check (top.member gen)] at r
  have hv' : InModel (extension D g) v := fun i => b.ground gen (hv i)
  have e := eq _ (b.zf gen).trans (fun _ => False) _
    ((hv'.cons (b.generic_mem gen)).cons (b.ground gen (b.point hx)))
  rw [Iteration.pull,mem_sep,and_iff_right hx]
  refine Iff.trans ?_ (r.symm.trans e)
  exact exists_congr fun q => and_congr_right fun h => hit _ _ hx (gen.cond _ h)

#print axioms uniform_pull
end
end UniversalDet.MitchellChoice.Relabel
