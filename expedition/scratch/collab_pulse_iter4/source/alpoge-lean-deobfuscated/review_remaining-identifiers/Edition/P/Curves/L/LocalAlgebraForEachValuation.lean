/- Reading edition
A nonzero element with valuation below one has order at least one.
This bounds the set of exceptional valuations on the component function
field and gives the local germ data for the reduced pole divisor.
-/

import P.Curves.C.CurveArithmeticDependencyAssembly

noncomputable section

namespace ArithmeticCore.SmoothCurveData

open MilnorWood2

namespace exists_reduced_pole_divisor

theorem one_le_order_of_valuation_lt_one2 (hPl : FieldProperties) {k L : Type} [Field k] [PerfectField k] [Field L]
    [Algebra k L]
    (h1 : IsOneVariableFunctionField k L) (Q : ValuationSubring L) (hQ : Over k Q) (τ : L) (h0 : τ ≠ 0)
    (hlt : Q.valuation τ < 1) : 1 ≤ valuationQuotientDimension k Q τ := by
  obtain ⟨-, -, -, hW⟩ := hPl k L h1
  obtain ⟨-, hb⟩ := hW Q hQ
  obtain ⟨hτ, hfd⟩ := hb τ
  have h1b : (1 : L) ∈ valuationBallSubmodule k Q 1 := ((hb 1).1 1).2 le_rfl
  have := hfd h0
  unfold valuationQuotientDimension
  refine Module.finrank_pos_iff_exists_ne_zero.2 ⟨Submodule.Quotient.mk ⟨1, h1b⟩, ?_⟩
  rw [Ne, Submodule.Quotient.mk_eq_zero, Submodule.submoduleOf, Submodule.mem_comap,
    Submodule.subtype_apply, hτ, map_one]
  exact not_le.2 hlt

end exists_reduced_pole_divisor

theorem exists_reduced_pole_divisor : ReducedPoleDivisorOfDegreeTheory := by
  intro hPl hPlSecond _ hPlFourth hExpandEq hPlLast M Γ ψ hψ
  classical
  have hA : ∀ Q : ValuationSubring Γ.L, ∃ A : Subalgebra M.O M.K,
      Over M.residueField4 Q → IsComponentGerm Γ Q A := by
    intro Q
    by_cases h : Over M.residueField4 Q
    · obtain ⟨A, hA⟩ := hPlFourth M Γ Q h
      exact ⟨A, fun _ => hA⟩
    · exact ⟨⊥, fun h' => (h h').elim⟩
  choose A hA using hA
  have ht : ∀ Q : ValuationSubring Γ.L, ∃ t : Γ.V, Over M.residueField4 Q →
      GeneratesPoleIdeal ψ (A Q) t.1 ∧ Γ.V.valuation t.1 = 1 := by
    intro Q
    by_cases h : Over M.residueField4 Q
    · obtain ⟨⟨t, htSpec⟩, hTSnd⟩ := hExpandEq M Γ Q (A Q) ψ (hA Q h) hψ
      have h1 := (hTSnd t htSpec).1
      exact ⟨⟨t, (Γ.V.valuation_le_one_iff t).1 h1.le⟩, fun _ => ⟨htSpec, h1⟩⟩
    · exact ⟨1, fun h' => (h h').elim⟩
  choose t ht using ht
  have hRhoNe : ∀ Q, Over M.residueField4 Q → Γ.ρ (t Q) ≠ 0 := by
    intro Q hQ
    have hu : IsUnit (t Q) := (Γ.V.valuation_eq_one_iff (t Q)).2 (ht Q hQ).2
    exact (hu.map Γ.ρ).ne_zero
  have hmem : ∀ Q, Over M.residueField4 Q → Γ.ρ (t Q) ∈ Q := by
    intro Q hQ
    have h := (hA Q hQ).image
    have : Γ.ρ (t Q) ∈ Γ.ρ '' {f : Γ.V | f.1 ∈ A Q} := ⟨t Q, (ht Q hQ).1.1, rfl⟩
    rw [h] at this
    exact this
  have h1 := (hPlSecond M Γ).2.1
  set T : Set (ValuationSubring Γ.L) :=
    {Q | Over M.residueField4 Q ∧ Q.valuation (Γ.ρ (t Q)) < 1} with hTDef
  have hbound : ∀ s : Finset (ValuationSubring Γ.L), (s : Set _) ⊆ T →
      s.card ≤ Module.finrank (IntermediateField.adjoin M.F {ψ}) M.K := by
    intro s hs
    have hinj : Function.Injective fun i : s => A i.1 := by
      intro i j hij
      apply Subtype.ext
      apply SetLike.coe_injective
      rw [← (hA i.1 (hs i.2).1).image, ← (hA j.1 (hs j.2).1).image]
      simp only at hij
      rw [hij]
    have hD := hPlLast M s (fun _ => Γ) (fun i => i.1) (fun i => A i.1) ψ
      (fun i => hA i.1 (hs i.2).1) hinj hψ (fun i => t i.1) (fun i => (ht i.1 (hs i.2).1).1)
    refine le_trans ?_ hD
    calc s.card = ∑ _i : s, 1 := by simp
      _ ≤ _ := Finset.sum_le_sum fun i _ =>
        exists_reduced_pole_divisor.one_le_order_of_valuation_lt_one2              hPl h1 i.1 (hs i.2).1 _ (hRhoNe _ (hs i.2).1) (hs i.2).2
  have hfin : T.Finite := by
    by_contra hinf
    obtain ⟨s, hs, hcard⟩ := Set.Infinite.exists_subset_card_eq hinf
      (Module.finrank (IntermediateField.adjoin M.F {ψ}) M.K + 1)
    have := hbound s hs
    omega
  refine ⟨⟨A, t, hfin.toFinset, fun Q hQ => ⟨hA Q hQ, (ht Q hQ).1⟩, ?_, ?_⟩⟩
  · intro Q hQ
    exact ((Set.Finite.mem_toFinset hfin).1 hQ).1
  · intro Q hQ
    refine ⟨hRhoNe Q hQ, hmem Q hQ, ?_⟩
    rw [Set.Finite.mem_toFinset]
    exact ⟨fun h => ⟨hQ, h⟩, fun h => h.2⟩

end ArithmeticCore.SmoothCurveData
