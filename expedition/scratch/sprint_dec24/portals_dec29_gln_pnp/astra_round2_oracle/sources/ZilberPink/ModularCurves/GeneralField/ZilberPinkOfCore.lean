import Mathlib
import ZilberPink.ModularCurves.GeneralField.ReductionStatements
import ZilberPink.ModularCurves.JInvariant.Lemmas

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ZilberPinkModularCurves.C

namespace PairConditionAndIsogenyProducts

theorem isNormalisedSpecialPair_or_both_isCM (hJ : ZilberPinkModularCurves.J.ModularRelPreservesCM) {n : ℕ} {x : Fin n → ℂ} {i k : Fin n} (h : IsSpecialPair x i k) :
    IsNormalisedSpecialPair x i k ∨ (i ≠ k ∧ IsNormalisedSpecialPair x i i ∧ IsNormalisedSpecialPair x k k) := by
  unfold IsSpecialPair at h
  by_cases hik : i = k
  · left
    unfold IsNormalisedSpecialPair
    rw [if_pos hik] at h ⊢
    exact h
  · rw [if_neg hik] at h
    obtain ⟨N, hN⟩ := h
    by_cases hc : IsCMValue (x i)
    · right
      refine ⟨hik, ?_, ?_⟩
      · unfold IsNormalisedSpecialPair
        rw [if_pos rfl]
        exact hc
      · unfold IsNormalisedSpecialPair
        rw [if_pos rfl]
        exact (hJ N _ _ hN).1 hc
    · left
      unfold IsNormalisedSpecialPair
      rw [if_neg hik]
      exact ⟨hc, N, hN⟩

def zt {K : Type} [Field K] [Algebra K ℂ] {n : ℕ} (p : Ideal (MvPolynomial (Fin n) K))
    (t : Fin n × Fin n × Fin n × Fin n) : Set (Fin n → ℂ) :=
  {x | x ∈ ComplexZeroSet p ∧ s(t.1, t.2.1) ≠ s(t.2.2.1, t.2.2.2) ∧ IsNormalisedSpecialPair x t.1 t.2.1 ∧
    IsNormalisedSpecialPair x t.2.2.1 t.2.2.2}

theorem notSpecialOn_of {K : Type} [Field K] [Algebra K ℂ] {n : ℕ}
    {p : Ideal (MvPolynomial (Fin n) K)} (h : NotSpecial p) (T : Finset (Fin n)) :
    NotSpecialOn T p :=
  ⟨fun i _ c hc => h.1 i c hc, fun i _ k _ N hik => h.2 i k N hik⟩

theorem diag_ne {n : ℕ} {a b : Fin n} (h : a ≠ b) : s(a, a) ≠ s(b, b) := by
  intro he
  rw [Sym2.eq_iff] at he
  rcases he with ⟨h1, -⟩ | ⟨h1, -⟩ <;> exact h h1

end PairConditionAndIsogenyProducts

open PairConditionAndIsogenyProducts in
theorem zilberPinkOverField_of_core_of_preservesCM (hC : CurveCoreBoundOfAbc) (hJ : ZilberPinkModularCurves.J.ModularRelPreservesCM) : ZilberPinkGeneralField := by
  intro A B hA hU K _ _ _ n p hp hdim hNS
  have hfin : ∀ t : Fin n × Fin n × Fin n × Fin n, (zt p t).Finite := by
    intro t
    by_cases hne : s(t.1, t.2.1) ≠ s(t.2.2.1, t.2.2.2)
    · exact (hC A B hA hU K n p hp (le_of_eq hdim) t.1 t.2.1 t.2.2.1 t.2.2.2 hne
        (notSpecialOn_of hNS _)).subset (fun x hx => ⟨hx.1, hx.2.2.1, hx.2.2.2⟩)
    · exact Set.finite_empty.subset (fun x hx => (hne hx.2.1).elim)
  refine (Set.finite_iUnion hfin).subset ?_
  rintro x ⟨hx, i, k, i', k', hne, h1, h2⟩
  rw [Set.mem_iUnion]
  rcases isNormalisedSpecialPair_or_both_isCM hJ h1 with g1 | ⟨hik, ga, gb⟩
  · rcases isNormalisedSpecialPair_or_both_isCM hJ h2 with g2 | ⟨hik', ga', gb'⟩
    · exact ⟨(i, k, i', k'), hx, hne, g1, g2⟩
    · exact ⟨(i', i', k', k'), hx, diag_ne hik', ga', gb'⟩
  · exact ⟨(i, i, k, k), hx, diag_ne hik, ga, gb⟩

theorem zilberPinkGeneralFieldOfCore_holds : ZilberPinkGeneralFieldOfCore := fun hC hJ => zilberPinkOverField_of_core_of_preservesCM hC hJ

theorem zilberPinkOverField_of_core (hC : CurveCoreBoundOfAbc) : ZilberPinkGeneralField := zilberPinkOverField_of_core_of_preservesCM hC ZilberPinkModularCurves.J.modularRelPreservesCM_holds

end ZilberPinkModularCurves.C
