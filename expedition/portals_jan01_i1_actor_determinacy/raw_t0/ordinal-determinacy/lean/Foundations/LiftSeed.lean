import Foundations.LiftTerm

/-! The elementary map between internal power sets gives a coherent
family of tests, one at each element of J. The source and the model
providing the tests may be distinct. -/
namespace UniversalDet.Foundations.Lift
noncomputable section
open ZFSet Search.Code Search.Code.Small Iteration Order Preserve Tower Stretch Companion
variable {M Q I J K L U V W D X Y A B C F G R S T E H N O P a b c x y z p q t s r w u v : Z}
variable {α β κ δ η ζ : Ord} {ι : Type}
variable {j k : Z → Z}

structure Scale (Q I R J : Z) (j : Z → Z) : Prop where
  source : ModelsZFC Q
  host : ModelsZF R
  lo : I ∈ Q
  hi : J ∈ R
  dom : Level omegaZ I
  cod : Level omegaZ J
  elem : Elementary (fun _ => False) (ambient Q I) (ambient R J) j
  image : j I = J
  fixed : ∀ x ∈ I, j x = x

theorem small_trans (m : ModelsZF M) (i : I ∈ M) (t : I.IsTransitive) :
    (ambient M I).IsTransitive := by
  intro x hx y hy
  exact Tower.lower m i t (mem_powerset.mp (mem_inter.mp hx).1 hy)

def Large (I : Z) (j : Z → Z) (a : Z) (P : Z → Prop) := a ∈ j (I.sep P)

namespace Scale
variable (d : Scale Q I R J j)
include d

theorem small : I ∈ ambient Q I := small_mem d.lo (fun _ r => r)
theorem left : (ambient Q I).IsTransitive := small_trans d.source.1 d.lo d.dom.trans
theorem right : (ambient R J).IsTransitive := small_trans d.host d.hi d.cod.trans

theorem lift {n : ℕ} {P : Z → (Fin n → Z) → Prop} {v : Fin n → Z}
    (c : Expressible P) (i : InModel (ambient Q I) v) :
    P (ambient Q I) v ↔ P (ambient R J) (j ∘ v) :=
  c.transfer d.elem d.left d.right v i

theorem large_all (h : a ∈ J) {P : Z → Prop} (e : ∀ x ∈ I, P x) : Large I j a P := by
  have t : I.sep P = I := by ext x; rw [mem_sep]; exact and_iff_left_of_imp (e x)
  unfold Large
  rwa [t,d.image]

theorem large_some (h : a ∈ J) {P : Z → Prop} (i : I.sep P ∈ Q) (l : Large I j a P) :
    ∃ x ∈ I, P x := by
  have c : Expressible (fun _ (v : Fin 2 → Z) => ∃ x ∈ v 0, x ∈ v 1) := by firstOrder
  have u := d.lift (v := ![I,I.sep P]) c (by
    intro k; fin_cases k; exact d.small; exact small_mem i sep_subset)
  obtain ⟨x,b,r⟩ := u.mpr ⟨a,show a ∈ j I by rwa [d.image],l⟩
  exact ⟨_,b,(mem_sep.mp r).2⟩

theorem large_not (h : a ∈ J) {P : Z → Prop} (i : I.sep P ∈ Q) :
    Large I j a (fun x => ¬ P x) ↔ ¬ Large I j a P := by
  have c : Expressible (fun _ (v : Fin 3 → Z) =>
    ∀ x ∈ v 0, x ∈ v 1 ↔ x ∉ v 2) := by firstOrder
  have e := d.lift (v := ![I,I \ (I.sep P),I.sep P]) c (by
    intro k; fin_cases k; exact d.small
    exact small_mem (d.source.1.difference d.lo i) (fun _ l => (mem_sdiff.mp l).1)
    exact small_mem i sep_subset)
  have q := e.mp (fun x hx => mem_sdiff.trans (and_iff_right hx))
  have p : I.sep (fun x => ¬ P x) = I \ (I.sep P) := by
    ext x; rw [mem_sdiff,mem_sep,mem_sep]; tauto
  unfold Large
  rw [p]
  exact q a (show a ∈ j I by rwa [d.image])

theorem large_and (h : a ∈ J) {P T : Z → Prop} (i : I.sep P ∈ Q) (t : I.sep T ∈ Q) :
    Large I j a (fun x => P x ∧ T x) ↔ Large I j a P ∧ Large I j a T := by
  have c : Expressible (fun _ (v : Fin 4 → Z) =>
    ∀ x ∈ v 0, x ∈ v 1 ↔ x ∈ v 2 ∧ x ∈ v 3) := by firstOrder
  have e := d.lift (v := ![I,I.sep P ∩ I.sep T,I.sep P,I.sep T]) c (by
    intro k; fin_cases k; exact d.small
    exact small_mem (d.source.1.intersection i t) (fun _ l => (mem_sep.mp (mem_inter.mp l).1).1)
    exact small_mem i sep_subset; exact small_mem t sep_subset)
  have q := e.mp (fun _ _ => mem_inter)
  have p : I.sep (fun x => P x ∧ T x) = I.sep P ∩ I.sep T := by
    ext x; simp only [mem_inter,mem_sep]; tauto
  unfold Large
  rw [p]
  exact q a (show a ∈ j I by rwa [d.image])

end Scale
end
end UniversalDet.Foundations.Lift
