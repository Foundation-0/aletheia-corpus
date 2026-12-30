import AbcConjecture.NumberFields.RootDiscriminantBound.StageHypotheses
import AbcConjecture.NumberFields.RootDiscriminantBound.UnitArithmetic
import AbcConjecture.NumberFields.Effective.IntegerVariables.Main
import AbcConjecture.Foundations.Heights.Variables.Basic

open scoped NNReal BigOperators
noncomputable section
namespace AbcNumberFields.DegreeFree.Layer.Bounded
open AbcFoundations AbcFoundations.Heights
open AbcNumberFields.E (IVar IsConfiguration₂ Fresh)
open AbcNumberFields.G (Blk BlockVariableName)

private theorem jointLaw_close_zero_of_eq_prod {β : Type} [Fintype β] {V : β → IVar} {w : β → ℝ} {I : Finset Name}
    (h : Fresh V w I) : IsConfiguration₂ V w 0 :=
  ⟨fun b => ⟨I, h.1 b⟩, le_of_eq (by rw [h.2, totalVariation_self])⟩

private theorem zX_le_fl_of_forall_le {A : Host} {n : ℕ} {K : Ctx A n} (hK : K.Nums) {σ : Type} {z : σ → ℝ}
    (hz : ∀ α, K.zX ≤ z α) (l : σ × K.C) : K.zX ≤ K.fl z l := by
  have hI : (l.2.card : ℝ) ≤ K.r := by
    exact_mod_cast (Finset.card_le_univ l.2).trans_eq (Fintype.card_fin _)
  have hoff : 0 ≤ offset K.x l.2 :=
    mul_nonneg (mul_nonneg zero_le_two hK.zs.2.2.2.2.2) (sub_nonneg.2 hI)
  exact (hz l.1).trans (le_add_of_nonneg_right hoff)

theorem refExistsOf : ReferenceRepExistsOf := by
  intro rungCombinatoricsOf₂ hasK stdRepExtension copies A n ι _ _ K dep τ hstd hshape
  obtain ⟨confComp, -, -, -, -, -, -, freshExists, freshConf, -⟩ := AbcNumberFields.E.varTop
  have laws := rungCombinatoricsOf₂ K dep τ hstd.num hshape
  obtain ⟨VY, I₁, -, hVY⟩ := freshExists (∅ : Finset Name) (K.fl (sz K dep ∘ Sum.inl))
  obtain ⟨VN, I₂, hdisj, hVN⟩ := freshExists I₁ (K.fl (sz K dep ∘ Sum.inr))
  have hconf₀ := freshConf VY (K.fl (sz K dep ∘ Sum.inl)) 0 0 VN (fun _ _ => 0)
    (K.fl (sz K dep ∘ Sum.inr)) (fun _ => 0) I₁ I₂ hVN hdisj (by intro b x y h; rfl) hVY.1
    (jointLaw_close_zero_of_eq_prod hVY) (fun _ => le_rfl) (by simp [AbcFoundations.JetTheory.pr])
  set Z : VariableIndex K dep × K.C → IVar := Sum.elim VY VN ∘ Equiv.sumProdDistrib _ _ _ with hZ
  have hconf : IsConfiguration₂ Z (K.fl (sz K dep)) 0 := by
    have := confComp _ _ _ hconf₀ (Equiv.sumProdDistrib (UpperChainIndex K dep) (BlockVariableName dep) K.C).toEmbedding
    convert this using 1
    · funext l ω
      rcases l with ⟨x | x, c⟩ <;> simp [hZ]
    · funext l
      rcases l with ⟨x | x, c⟩ <;> rfl
    · simp
  have hconfY : IsConfiguration₂ (Z ∘ Prod.map Sum.inl id) (K.fl (sz K dep ∘ Sum.inl)) 0 :=
    confComp _ _ _ hconf ⟨Prod.map Sum.inl id, Sum.inl_injective.prodMap Function.injective_id⟩
  have hconfF : IsConfiguration₂ (Z ∘ Prod.map (base K dep τ) id) (K.fl (sz K dep ∘ base K dep τ)) 0 :=
    confComp _ _ _ hconf ⟨Prod.map (base K dep τ) id, laws.base_inj.prodMap Function.injective_id⟩
  obtain ⟨y₀, -, hy₀, -⟩ := hasK K hstd (Z ∘ Prod.map Sum.inl id) (sz K dep ∘ Sum.inl) (aY K dep τ)
    hconfY (fun x => (laws.size (.inl x)).1) laws.card.2.1 laws.sum.1
  obtain ⟨yp, hslim, hyp, -⟩ := hasK K hstd Z (sz K dep) (aP K dep τ) hconf
    (fun x => (laws.size x).1) laws.card.1 laws.sum.2.1
  have hsizeF : ∀ α : BlockVariableName dep, K.Size (Kind.int α) ((sz K dep ∘ base K dep τ) α) := fun α => by
    rw [← laws.kind.2 α]
    exact (laws.size _).1
  choose Θ hΘ using fun ω => hasK K hstd (Z ∘ Prod.map (base K dep τ) id) (sz K dep ∘ base K dep τ)
    (th K dep τ ω) hconfF hsizeF laws.card.2.2 (laws.sum.2.2 ω)
  have ha0 : ∀ x : VariableIndex K dep × Fin n, x.1 ∉ Set.range Sum.inl → a0 K dep τ x = 0 := by
    rintro ⟨x | x, j⟩ h
    · exact absurd ⟨x, rfl⟩ h
    · rfl
  have hy₀' : K.IsStandardRep Z (K.rows _) (a0 K dep τ) y₀ (K.er 60) 100 1 :=
    stdRepExtension K hstd.num Sum.inl Z _ _ _ _ _ _ hconf.1 Sum.inl_injective (fun _ => rfl)
      (fun _ _ => rfl) ha0 hy₀
  have hcard : Fintype.card (VariableIndex K dep × K.C) ≤ K.Q ^ 15 * 2 ^ K.r := by
    rw [Fintype.card_prod, Fintype.card_finset, Fintype.card_fin]
    exact Nat.mul_le_mul_right _ laws.card.1
  obtain ⟨U, h, hU⟩ := copies K hstd.num Z (K.fl (sz K dep)) (K.rows _) (a0 K dep τ) y₀ hconf
    (zX_le_fl_of_forall_le hstd.num fun x => (laws.size x).2) hcard hy₀'
  exact ⟨{
    I := I₁
    I' := I₂
    Z := Z
    y₀ := y₀
    yp := yp
    Θ := Θ
    U := U
    h := h
    disj := hdisj
    depY := fun x c => hVY.1 (x, c)
    depW := fun x c => hVN.1 (x, c)
    conf := hconf
    confF := hconfF
    rep₀ := hy₀
    rep₀' := hy₀'
    repP := ⟨hslim, hyp⟩
    repΘ := fun ω => (hΘ ω).2.1
    repΘ' := fun ω => stdRepExtension K hstd.num (base K dep τ) Z _ _ _ _ _ _ hconf.1 laws.base_inj
      laws.kind.2 (laws.thI_base ω).1 (laws.thI_base ω).2 (hΘ ω).2.1
    copies := hU }⟩

end AbcNumberFields.DegreeFree.Layer.Bounded
