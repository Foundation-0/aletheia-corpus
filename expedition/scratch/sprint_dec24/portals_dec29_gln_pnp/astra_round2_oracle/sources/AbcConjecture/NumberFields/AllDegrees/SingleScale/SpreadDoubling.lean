import AbcConjecture.NumberFields.AllDegrees.SingleScale.Implications
import AbcConjecture.Foundations.JetTheory.FiniteVariables.Conjugacy
import AbcConjecture.Foundations.JetTheory.FiniteVariables.Independence
import AbcConjecture.Foundations.HadamardValuedLattices.ConeLemmas
import AbcConjecture.Foundations.HadamardValuedLattices.GeodesicLemmas

open scoped NNReal BigOperators
noncomputable section
namespace AbcNumberFields.DegreeFree.Layer
open AbcFoundations AbcFoundations.Heights HCone Hadamard
open AbcFoundations.JetTheory (pair SameLaw)

namespace SpreadDouble
variable {Γ : Type}
theorem sameLaw_swap {E₁ E₂ E₃ E₄ : NameSampleSpace → Γ} (h : Indep (pair E₄ E₃) (pair E₂ E₁)) (h₄₃ : Indep E₄ E₃) (h₂₁ : Indep E₂ E₁)
    (l : SameLaw E₃ E₁) : SameLaw (pair (pair E₄ E₃) (pair E₂ E₁)) (pair (pair E₄ E₁) (pair E₂ E₃)) := by
  have all : ∀ a b c d : Γ, pr (fun ω => (E₄ ω = a ∧ E₃ ω = b) ∧ E₂ ω = c ∧ E₁ ω = d) =
      pr (fun ω => E₄ ω = a) * pr (fun ω => E₁ ω = b) * (pr (fun ω => E₂ ω = c) * pr fun ω => E₁ ω = d) := fun a b c d => by
    have e := h.2.2 (a, b) (c, d)
    simp only [Prod.mk.injEq] at e
    rw [e, h₄₃.2.2, h₂₁.2.2, l b]
  rintro ⟨⟨a, b⟩, c, d⟩
  simp only [Prod.mk.injEq]
  refine (all a b c d).trans (Eq.trans ?_ ((all a d c b).symm.trans (JetTheory.FiniteVariables.prob_congr₂ fun ω => by tauto)))
  ring

theorem renameValues_inv_renameValues (g : GG) (E : NameSampleSpace → Γ) : variableMap₂ g⁻¹ (variableMap₂ g E) = E :=
  funext fun ω => congrArg E (g.1.symm_apply_apply ω)
end SpreadDouble
open SpreadDouble

theorem spreadDoubleOf : SpreadDoubleOf := by
  intro K _ W Γ E x δ loc fix spread
  have same : ∀ a b : GG, variableMap₂ a E = variableMap₂ b E → a • x = b • x := fun a b e => by
    have := fix (b⁻¹ * a) ((congrArg (variableMap₂ b⁻¹) e).trans (renameValues_inv_renameValues b E))
    rwa [mul_smul, inv_smul_eq_iff] at this
  have apart : ∀ a b : GG, Indep (variableMap₂ a E) (variableMap₂ b E) → dist (b • x) (a • x) ≤ δ := fun a b h => by
    have h' := h.variableMap₄ b⁻¹
    rw [renameValues_inv_renameValues] at h'
    have := spread (b⁻¹ * a) h'
    rwa [← _root_.dist_smul b, mul_smul, smul_inv_smul] at this
  refine ⟨fun h => ?_, fun g g' h₂₁ h => ?_⟩
  · obtain ⟨I, hE, hh⟩ := JetTheory.FiniteVariables.exists_common₂ loc (loc.variableMap₅ h)
    obtain ⟨g, I', disj, exch⟩ := JetTheory.exists_exchange_disjoint I ∅
    rw [Finset.union_empty] at disj
    have hg := exch.dependsOn (Finset.disjoint_empty_left _) (Z := E) (by rwa [Finset.empty_union])
    rw [Finset.empty_union] at hg
    have d₁ := spread g (JetTheory.indep_of_disjoint hg hE disj)
    have d₂ := apart g h (JetTheory.indep_of_disjoint hg hh disj)
    linarith [dist_triangle_right x (h • x) (g • x)]
  · have h' : Indep (pair (variableMap₂ (g' * g) E) (variableMap₂ g' E)) (pair (variableMap₂ g E) E) := h
    have d₁₃ : dist x (g' • x) ≤ δ :=
      spread g' (h'.mono (JetTheory.FiniteVariables.funOf_snd _ _) (JetTheory.FiniteVariables.funOf_snd _ _))
    have d₂₄ : dist (g • x) ((g' * g) • x) ≤ δ :=
      apart _ g (h'.mono (JetTheory.FiniteVariables.funOf_fst _ _) (JetTheory.FiniteVariables.funOf_fst _ _))
    obtain ⟨γ, hγ⟩ := JetTheory.conj' (h'.1.pair h'.2.1) (((loc.variableMap₅ (g' * g)).pair loc).pair ((loc.variableMap₅ g).pair (loc.variableMap₅ g')))
      (sameLaw_swap h' (h₂₁.variableMap₄ g') h₂₁ (JetTheory.FiniteVariables.sameLaw_varMove loc g'))
    have e₄ : γ • (g' * g) • x = (g' * g) • x :=
      (mul_smul γ _ x).symm.trans (same _ _ (funext fun ω => congrArg (·.1.1) (congrFun hγ ω)))
    have e₃ : γ • g' • x = x :=
      (mul_smul γ _ x).symm.trans (fix _ (funext fun ω => congrArg (·.1.2) (congrFun hγ ω)))
    have e₂ : γ • g • x = g • x := (mul_smul γ _ x).symm.trans (same _ _ (funext fun ω => congrArg (·.2.1) (congrFun hγ ω)))
    have e₁ : γ • x = g' • x := same _ _ (funext fun ω => congrArg (·.2.2) (congrFun hγ ω))
    have box : ∀ (a : GG) (y z : W.M.F), a • (y ⊞₂ z) = a • y ⊞₂ a • z := W.mv_box
    have diag : dist (g' • x ⊞₂ g • x) (x ⊞₂ (g' * g) • x) = dist (x ⊞₂ g • x) (g' • x ⊞₂ (g' * g) • x) := by
      rw [← _root_.dist_smul γ (x ⊞₂ g • x), box, box, e₁, e₂, e₃, e₄]
    have left : ∀ z : W.M.F, dist (x ⊞₂ z) (g' • x ⊞₂ z) ≤ δ := fun z =>
      (dist_box _ _ _ _).trans (by rwa [dist_self, add_zero])
    have right : ∀ y : W.M.F, dist (y ⊞₂ g • x) (y ⊞₂ (g' * g) • x) ^ 2 ≤ δ ^ 2 := fun y =>
      pow_le_pow_left₀ dist_nonneg ((dist_box _ _ _ _).trans (by rwa [dist_self, zero_add])) 2
    have δ0 : 0 ≤ δ := dist_nonneg.trans d₁₃
    have q := quad (x ⊞₂ g • x) (g' • x ⊞₂ g • x) (x ⊞₂ (g' * g) • x) (g' • x ⊞₂ (g' * g) • x)
    have prod := mul_le_mul (left (g • x)) (left ((g' * g) • x)) dist_nonneg δ0
    rw [box, ← mul_smul]
    refine (pow_le_pow_iff_left₀ dist_nonneg (by positivity) two_ne_zero).1 ?_
    rw [mul_pow, Real.sq_sqrt zero_le_two]
    rw [diag] at q
    linarith [right x, right (g' • x)]

end AbcNumberFields.DegreeFree.Layer
