import Foundations.FilterSeed
import UniversalDet.IterationInterpret

/-! Separation along an elementary image. If the test of membership
at one seed is represented by a set in J, then every bounded formula
tested there with images of parameters also gives a subset in J. -/
namespace UniversalDet.Foundations.AtSeed
noncomputable section
open ZFSet Search.Code Iteration
variable {α β : Type} {J M D E X z : Z} {j : Image M}

theorem sep [Fintype α] {P : Z → (Option α → Z) → Prop} (c : Expressible P)
    (m : ModelsZF J) (hx : X ∈ J) {v : α → Z} (hv : InModel J v) :
    X.sep (fun x => P J (bindVar x v)) ∈ J := by
  let e := Fintype.equivFin α
  obtain ⟨p,h⟩ := c
  apply m.chooseSubset hx sep_subset (v ∘ e.symm) (fun i => hv _)
    (Search.Code.rename (Option.map e) p)
  intro x hX
  have a : bindVar x (v ∘ e.symm) ∘ Option.map e = bindVar x v := by
    funext i
    cases i with
    | none => rfl
    | some i => exact congrArg v (e.symm_apply_apply i)
  unfold Holds
  rw [sat_rename,a,mem_sep,and_iff_right hX]
  exact h _ m.trans _ _ (hv.cons (m.trans _ hx hX))

theorem transfer [Fintype α] {P : Z → (α → Z) → Prop} (c : Expressible P)
    (m : ModelsZF M) (j : Image M) {v : α → Z} (hv : InModel M v) :
    P M v ↔ P j.target (j.map ∘ v) := by
  obtain ⟨p,h⟩ := c
  exact (h M m.trans _ _ hv).symm.trans ((finite_transfer j.elem p hv).trans
    (h _ j.trans _ _ (fun i => j.elem.maps (hv i))))

abbrev Test (α : Type) := Z → Z → (α → Z) → Prop

def Code (R : Test α) :=
  ∀ {ι : Type} (a x : ι) (f : α → ι), Expressible (fun _ v => R (v a) (v x) (v ∘ f))

def Represents (J D E : Z) (j : Image M) (z : Z) :=
  z ∈ j.map D ∧ ∀ A ∈ J, A ⊆ D → (A ∈ E ↔ z ∈ j.map A)

variable {R : Test α} {v : α → Z}

theorem tagged [Fintype α] (c : Code R) (m : ModelsZF M) (j : Image M)
    (hd : D ∈ M) (hx : X ∈ M) (hv : InModel M v)
    (mem : D.sep (fun a => R a X v) ∈ M) (hz : z ∈ j.map D) :
    z ∈ j.map (D.sep (fun a => R a X v)) ↔ R z (j.map X) (j.map ∘ v) := by
  let A := D.sep fun a => R a X v
  have q : Expressible (fun _ (w : Option (Option (Option α)) → Z) =>
      ∀ a ∈ w none, a ∈ w (some none) ↔ R a (w (some (some none))) (w ∘ some ∘ some ∘ some)) := by
    apply Expressible.boundedAll
    apply Expressible.iff
    · firstOrder
    exact c none (some (some (some none))) (some ∘ some ∘ some ∘ some)
  have src : ∀ a ∈ D, a ∈ A ↔ R a X v := by
    intro a h
    rw [show A = D.sep (fun a => R a X v) from rfl,mem_sep,and_iff_right h]
  have r : ∀ a ∈ j.map D, a ∈ j.map A ↔ R a (j.map X) (j.map ∘ v) :=
    (transfer q m j (((hv.cons hx).cons mem).cons hd)).mp src
  exact r _ hz

theorem separation [Fintype α] (m : ModelsZF M) (d : ModelsZF J) (sub : J ⊆ M)
    (hd : D ∈ J) (he : E ∈ J) (t : Represents J D E j z) (c : Code R)
    (hx : X ∈ J) (hv : InModel J v) :
    X.sep (fun x => R z (j.map x) (j.map ∘ v)) ∈ J := by
  let P := fun x => ∃ A ∈ E, (∀ a ∈ A, a ∈ D) ∧ ∀ a ∈ D, a ∈ A ↔ R a x v
  have q : Expressible (fun _ (w : Option (Option (Option α)) → Z) =>
      ∃ A ∈ w (some none), (∀ a ∈ A, a ∈ w (some (some none))) ∧
        ∀ a ∈ w (some (some none)), a ∈ A ↔ R a (w none) (w ∘ some ∘ some ∘ some)) := by
    apply Expressible.bounded
    apply Expressible.conj
    · firstOrder
    apply Expressible.boundedAll
    apply Expressible.iff
    · firstOrder
    exact c none (some (some none)) (some ∘ some ∘ some ∘ some ∘ some)
  suffices X.sep (fun x => R z (j.map x) (j.map ∘ v)) = X.sep P by
    rw [this]
    exact sep q d hx ((hv.cons hd).cons he)
  ext x
  rw [mem_sep,mem_sep]
  apply and_congr_right
  intro h
  have u := d.trans _ hx h
  have k : D.sep (fun a => R a x v) ∈ J :=
    sep (c (ι := Option (Option α)) none (some none) (some ∘ some)) d hd (hv.cons u)
  rw [← tagged c m j (sub hd) (sub u) (fun i => sub (hv i)) (sub k) t.1,
    ← t.2 _ k sep_subset]
  refine ⟨fun b => ⟨_,b,fun _ a => (mem_sep.mp a).1,fun _ a =>
    mem_sep.trans (and_iff_right a)⟩,?_⟩
  rintro ⟨A,b,l,e⟩
  have eq : A = D.sep (fun a => R a x v) := by
    ext a
    exact ⟨fun h => mem_sep.mpr ⟨l a h,(e a (l a h)).mp h⟩,
      fun h => (e a (mem_sep.mp h).1).mpr (mem_sep.mp h).2⟩
  rwa [← eq]

end
end UniversalDet.Foundations.AtSeed
