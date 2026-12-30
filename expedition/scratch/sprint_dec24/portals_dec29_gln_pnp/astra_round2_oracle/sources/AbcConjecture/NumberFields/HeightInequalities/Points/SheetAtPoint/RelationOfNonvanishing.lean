import AbcConjecture.NumberFields.HeightInequalities.Points.SheetAtPoint.Statements.Generic
import AbcConjecture.NumberFields.HeightInequalities.Towers.NormalFields.SheetAtPointGeneric

noncomputable section
namespace AbcNumberFields.Extra.Points.ComponentAtPointOf
open MvPolynomial NumberField AbcVojtaHyperbolicity AbcNumberFields.V AbcNumberFields.V.EffectiveHeightInequalities
open AbcNumberFields.V.EffSharp.Adjunction (subst)
open AbcNumberFields.V.EffSharp.Adjunction.EtaleRelativeOf (coeff_subst bounded_paramSplit_coeff)

namespace RelationOfNonvanishing

theorem evalAt_algebraMap {F γ ι S : Type} [Field F] [CommRing S] [Algebra F S] (c : γ → F) (t : ι → S)
    (f : MvPolynomial (γ ⊕ ι) ℤ) : evalAt (algebraMap F S ∘ c) t f = aeval t (subst c f) := by
  induction f using MvPolynomial.induction_on with
  | C a => simp [evalAt, subst]
  | add p q hp hq => simp only [subst, map_add] at *; rw [hp, hq]
  | mul_X p k hp =>
    rcases k with k | k <;> simp [evalAt, subst] at hp ⊢ <;> rw [hp]

theorem ht_coeff_subst_le {F γ ι : Type} [Field F] [NumberField F] [Fintype γ] {G : ℕ → ℕ} (hQ : QuotHeight G)
    (c : γ → F) {q : MvPolynomial (γ ⊕ ι) ℤ} {N : ℕ} (hq : Bounded N q) (α : ι →₀ ℕ) :
    ht ((subst c q).coeff α) ≤ G N * (1 + ∑ k, ht (c k)) := by
  rw [coeff_subst]
  refine hQ N F γ c _ ⟨_, 1, bounded_paramSplit_coeff hq α, ?_, by simp, by simp⟩
  exact ⟨by simp, by simp; exact Nat.one_le_two_pow⟩

end RelationOfNonvanishing

open RelationOfNonvanishing in
theorem relationOfNonvanishing (G : ℕ → ℕ) (hQ : QuotHeight G) : RelationOfNonvanishing G := by
  intro F γ K _ _ _ _ _ s N c T q t hq hgen hz
  refine ⟨subst c q, fun h => hgen ?_,
    (AbcNumberFields.V.Four.SheetAtPointGeneric.totalDegree_subst_le c q).trans hq.1, ht_coeff_subst_le hQ c hq, ?_⟩
  · rw [evalAt_algebraMap, h, map_zero]
  · have := evalAt_algebraMap (S := F) c t q
    rw [Algebra.algebraMap_self, RingHom.coe_id, Function.id_comp] at this
    rw [← MvPolynomial.coe_aeval_eq_eval]
    exact this.symm.trans hz

end AbcNumberFields.Extra.Points.ComponentAtPointOf
