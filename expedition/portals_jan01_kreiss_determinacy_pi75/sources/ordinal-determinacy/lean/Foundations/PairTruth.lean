import Foundations.Catalog

/-! Obtain one condition for a formula with two named values and
any finite tuple of ground parameters. -/
namespace UniversalDet.Foundations.Persist
noncomputable section
open ZFSet Search.Code Search.Code.Small Successor Forcing Iteration Order
variable {M V P R p q r g h t X Y D A : Z} {δ : Ord}
variable {ι : Type} [Fintype ι] {N : Z}

theorem pair_truth (b : Base M P R) (ht : IsTop P R t) (gen : Generic M P R g)
    {F : Z → Z → Z → (ι → Z) → Prop}
    (code : Expressible (fun W (v : Option (Option ι) → Z) =>
      F W (v none) (v (some none)) (fun i => v (some (some i)))))
    (hn : N ∈ M) (ha : A ∈ M) {v : ι → Z} (hv : InModel M v)
    (h : F (extension M g) (val g N) (val g A) v) :
    ∃ p ∈ g, ∀ h, Generic M P R h → p ∈ h → F (extension M h) (val h N) (val h A) v := by
  obtain ⟨φ,e⟩ := code
  let w := bindVar N (bindVar A (check t ∘ v))
  have hc : InModel M (check t ∘ v) := fun i => check_mem b.model (b.point ht.1) (hv i)
  have hw : InModel M w := (hc.cons ha).cons hn
  have eval (h) (hg : Generic M P R h) :
      Holds (extension M h) φ (val h ∘ w) ↔ F (extension M h) (val h N) (val h A) v := by
    have eq : (fun i => (val h ∘ w) (some (some i))) = v :=
      funext fun i => val_check (ht.member hg) _
    have z := e _ (b.transitive h) (fun _ => False) (val h ∘ w)
      (fun i => (eval_extension M h _).mpr ⟨_,hw i,rfl⟩)
    change _ ↔ F _ _ _ (fun i => (val h ∘ w) (some (some i))) at z
    rw [eq] at z
    exact z
  obtain ⟨p,hp,f⟩ := (b.truth gen φ w hw).mp ((eval g gen).mpr h)
  exact ⟨p,hp,fun h hh k => (eval h hh).mp (b.sound hh k _ _ hw f)⟩

end
end UniversalDet.Foundations.Persist
