import AbcConjecture.NumberFields.Effective.Scale.StatementPrerequisites
import AbcConjecture.NumberFields.Effective.Scale.Arithmetic
import AbcConjecture.Foundations.Heights.Variables.Basic

open scoped NNReal BigOperators
noncomputable section
namespace AbcNumberFields.E.Scale
open AbcFoundations AbcFoundations.Heights HCone AbcNumberFields.E.Rep AbcNumberFields.E.Exact
open AbcNumberFields.G (Blk BlockVariableName)

theorem isConfiguration_of_fresh {β : Type} [Fintype β] {V : β → IVar} {w : β → ℝ} {I : Finset Name}
    (h : Fresh V w I) : IsConfiguration₂ V w 0 :=
  ⟨fun b => ⟨I, h.1 b⟩, le_of_eq (by rw [h.2, totalVariation_self])⟩

theorem refExistsOf : ReferenceRepExistsOf := by
  intro kits rungCombinatoricsOf₂ standardRepLaws₂ A d n ι _ _ K dep τ hstd hshape
  obtain ⟨confComp, confSized, -, -, -, -, -, freshExists, freshConf, -⟩ := kits.var
  have laws := rungCombinatoricsOf₂ K dep τ hstd.num hshape
  have rp := standardRepLaws₂ K hstd.num (EffectiveVariableIndex K dep)
  obtain ⟨VY, I₁, -, hVY⟩ := freshExists (∅ : Finset Name) (sz K dep ∘ Sum.inl)
  obtain ⟨VN, I₂, hdisj, hVN⟩ := freshExists I₁ (sz K dep ∘ Sum.inr)
  have hconf₀ := freshConf VY (sz K dep ∘ Sum.inl) 0 0 VN (fun _ _ => 0) (sz K dep ∘ Sum.inr)
    (fun _ => 0) I₁ I₂ hVN hdisj (by intro b x y h; rfl) hVY.1 (isConfiguration_of_fresh hVY)
    (fun _ => le_rfl) (by simp [pr])
  have hconf : IsConfiguration₂ (Sum.elim VY VN) (sz K dep) 0 := by
    convert hconf₀ using 1
    all_goals first
      | (funext x ω; cases x <;> simp)
      | (funext x; cases x <;> rfl)
      | simp
  have hconfY : IsConfiguration₂ (Sum.elim VY VN ∘ Sum.inl) (sz K dep ∘ Sum.inl) 0 :=
    confComp _ _ _ hconf ⟨Sum.inl, Sum.inl_injective⟩
  have hconfF : IsConfiguration₂ (Sum.elim VY VN ∘ base K dep τ) (sz K dep ∘ base K dep τ) 0 :=
    confComp _ _ _ hconf ⟨base K dep τ, laws.base_inj⟩
  obtain ⟨y₀, -, hy₀, -⟩ := hstd.exK (Sum.elim VY VN ∘ Sum.inl) (sz K dep ∘ Sum.inl) (aY K dep τ)
    (fun x => ⟨(laws.size (.inl x)).1, confSized _ _ _ hconfY x⟩) laws.card.2.1 laws.sum.1
  obtain ⟨yp, hslim, hyp, -⟩ := hstd.exK (Sum.elim VY VN) (sz K dep) (aP K dep τ)
    (fun x => ⟨(laws.size x).1, confSized _ _ _ hconf x⟩) laws.card.1 laws.sum.2.1
  choose Θ hΘ using fun ω => hstd.exK (Sum.elim VY VN ∘ base K dep τ) (sz K dep ∘ base K dep τ)
    (th K dep τ ω) (fun x => ⟨(laws.size _).1, confSized _ _ _ hconfF x⟩) laws.card.2.2 (laws.sum.2.2 ω)
  have ha0 : ∀ x : EffectiveVariableIndex K dep × Fin n, x.1 ∉ Set.range Sum.inl → a0 K dep τ x = 0 := by
    rintro ⟨x | x, j⟩ h
    · exact absurd ⟨x, rfl⟩ h
    · rfl
  exact ⟨{
    I := I₁
    I' := I₂
    Z := Sum.elim VY VN
    y₀ := y₀
    yp := yp
    Θ := Θ
    disj := hdisj
    depY := fun x => hVY.1 x
    depW := fun x => hVN.1 x
    conf := hconf
    confF := hconfF
    rep₀ := hy₀
    rep₀' := rp.ext Sum.inl _ _ _ _ _ _ _ Sum.inl_injective (fun _ _ => rfl) ha0 hy₀
    repP := ⟨hslim, hyp⟩
    repΘ := fun ω => (hΘ ω).2.1
    repΘ' := fun ω => rp.ext (base K dep τ) _ _ _ _ _ _ _ laws.base_inj (laws.thI_base ω).1
      (laws.thI_base ω).2 (hΘ ω).2.1 }⟩

end AbcNumberFields.E.Scale
