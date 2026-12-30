module
public import AbcConjecture.NumberFields.HeightInequalities.Vojta.Stages.StatementsAtPoint

@[expose] public section

noncomputable section
namespace AbcNumberFields.Extra.Vojta.Stages
open AbcFoundations AbcFoundations.WittJets.WittPolynomials MvPolynomial AbcNumberFields.SharpDiscriminant.Rat

namespace DenBarNeZero

theorem coeff_zero_evalTwo {R S σ : Type} [CommRing R] [CommRing S] {p : ℕ} [Fact p.Prime]
    (f : R →+* WittVector p S) (z : σ → WittVector p S) (P : MvPolynomial σ R) :
    (eval₂ f z P).coeff 0 = eval₂ (WittVector.constantCoeff.comp f) (fun a => (z a).coeff 0) P := by
  have h := hom_eval₂ P f WittVector.constantCoeff z
  simpa [WittVector.constantCoeff_apply] using h

theorem ev_coeff_zero (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (n : ℕ) {α β : Type} (hn : 0 < n)
    (den : MvPolynomial α (WittVector p K)) (y : α ⊕ β → WittVector p K) :
    ev K (fun _ : α ⊕ β => n) y ((wittEval p K (fun a => uni p _ K (.inl a)) den).coeff 0) =
      (eval (y ∘ Sum.inl) den).coeff 0 := by
  rw [wittEval, coe_eval₂Hom, coeff_zero_evalTwo, ← AlgHom.coe_toRingHom, hom_eval₂, MvPolynomial.eval,
    coe_eval₂Hom, coeff_zero_evalTwo]
  congr 1
  · ext c
    simp [WittVector.constantCoeff_apply, WittVector.map_coeff]
  · funext a
    simp only [uni, WittVector.coeff_mk, hn, dite_true, ev, Function.comp_apply, AlgHom.coe_toRingHom]
    exact aeval_X _ _

end DenBarNeZero

open DenBarNeZero in
theorem denBarNeZero : DenBarNeZero := by
  intro p _ K _ n α β den x hn hx hbar
  have key := congrArg (ev K (fun _ : α ⊕ β => n) (Sum.elim x 0)) hbar
  rw [denBar, map_pow, ev_coeff_zero p K n hn, map_zero] at key
  exact pow_ne_zero _ hx key

end AbcNumberFields.Extra.Vojta.Stages
