import Literature.Intersection
namespace UniversalDet.Literature
noncomputable section
open ZFSet Search.Code Search.Code.Small Measure TA Boundary Forcing Integration
variable {D K A B C I J L U V F G H X Y R P Q x y z a b i j s t : Z}
set_option maxHeartbeats 1100000
open Classical
variable {W M N : Z}
namespace Fusion
open Pullback
variable {S T E R' U' V' O : Z}

variable {α β : Type}

theorem rel_formula (φ : Form α) (i : β) (r : α → Ref β) :
    Expressible (fun _ v => Holds (v i) φ (read v ∘ r)) := by
  induction φ generalizing β with
  | eq a b => exact atom _ _ (· = ·) Expressible.eq
  | mem a b => exact atom _ _ (· ∈ ·) Expressible.member
  | pred a => exact ⟨.neg (.eq i i),fun _ _ _ _ _ => iff_false_intro fun h => h rfl⟩
  | neg _ ih => exact (ih i r).neg
  | conj _ _ ih jh => exact (ih i r).conj (jh i r)
  | ex φ ih =>
    change Expressible (fun _ v => ∃ x ∈ v i, Holds (v i) φ (bindVar x (read v ∘ r)))
    apply Expressible.bounded i
    let u := fun j => Option.elim j (.inl none) (shift some ∘ r)
    have e (v : Option β → Z) : read v ∘ u = bindVar (v none) (read (v ∘ some) ∘ r) := by
      funext j
      rcases j with _|k
      · rfl
      exact read_shift some v (r k)
    simpa only [e,Function.comp_apply] using ih (some i) u

theorem finite_sep [Fintype α] (m : ModelsZF D) (a : A ∈ D)
    {p : (Option α → Z) → Prop} (e : Expressible fun _ v => p v)
    (v : α → Z) (hv : InModel D v) : A.sep (fun x => p (bindVar x v)) ∈ D := by
  let f := Fintype.equivFin α
  have t : (v ∘ f.symm) ∘ f = v := by funext i; simp
  obtain ⟨φ,u⟩ := e
  apply m.chooseSubset a sep_subset (v ∘ f.symm) (fun i => hv (f.symm i))
    (Comparison.Hull.rename (Option.map f) φ)
  intro z h
  rw [mem_sep,and_iff_right h,Holds,Comparison.Hull.sat_rename,Comparison.Hull.bind_comp,t]
  exact (u _ m.trans _ _ (hv.cons (m.trans _ a h)))

theorem finite_reflect [Fintype α] (h : Hull H Y)
    {p : (Option α → Z) → Prop} (e : Expressible fun _ v => p v)
    (v : α → Z) (hv : InModel H v) (b : ∃ x ∈ Y, p (bindVar x v)) :
    ∃ x ∈ H, p (bindVar x v) := by
  obtain ⟨φ,u⟩ := e
  have d : InModel Y v := fun i => h.sub (hv i)
  have w (x) (y : x ∈ Y) := u Y h.trans (fun _ => False) _ (d.cons y)
  obtain ⟨x,a,s⟩ := b
  obtain ⟨z,t,r⟩ := Comparison.Hull.witnesses_finite h.tv hv φ ⟨x,a,(w _ a).mpr s⟩
  exact ⟨z,t,(w _ (h.sub t)).mp r⟩

theorem app (a : IsFunc I L F) (b : i ∈ I) : checkApp F i = ev F i :=
  checked ⟨_,pair_at a b,fun _ t => (ev_eq (isFunc_iff.mp a).2.1 t).symm⟩

end Fusion

end
end UniversalDet.Literature
