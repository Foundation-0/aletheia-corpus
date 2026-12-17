/- Reading edition
Combines auxiliary field and growth estimates to derive a bound for point data with
selected coordinates and a nondegeneracy hypothesis.
-/

module
public import P.Consequences.I.IntegralTranslatesFromFieldwiseCovers
public import P.Consequences.G.GrowthBoundsForIntegralPointTransfer

@[expose] public section

noncomputable section
namespace ArithmeticResults.LogCotangent2
open NumberField Module MvPolynomial ArithmeticCore.V.Vojta


open IntegralApproximationReduction in
theorem generic_coordinate_estimate_of_aux : IntegralApproximationReduction := by
  intro hAC hIS G G' hLift hT hRS hFP hSLe hGAux S g θ hS K₀ _ _ _ _ Z basePoint ζ T₀ hBoundedPoint hZNondeg Ω C _ _ _ _ _ _ _ _ _ _ _ _ _ P o ξ Γ
  classical
  obtain ⟨q, hqb, hqSpec, hqAux⟩ :=
    integral_transfer_of_arithmetic_shifts hAC hIS hLift hT hRS hFP hSLe S g θ hS K₀ Z basePoint ζ T₀ hBoundedPoint hZNondeg Ω C P o ξ Γ
  have hIdLe : id ≤ G := fun x => le_growth_function2 hLift.1 x
  have hg3 : g ≤ G^[3] g := Function.monotone_iterate_of_id_le hIdLe (Nat.zero_le 3) g
  obtain ⟨N, s, hNSpec, hN, hs, hcov⟩ :=
    hGAux S (G^[3] g) θ (dataAndLawsOfSize_mono3 hg3 hS) K₀ Z basePoint ζ T₀ (bounded_point_mono hg3 hBoundedPoint) hZNondeg q hqb hqSpec
  have h4 : G (G^[3] g) = G^[4] g := (Function.iterate_succ_apply' G 3 g).symm
  let J : Finset (Fin N) := Finset.univ.filter fun j =>
    ∀ τ, ∃ x, (P - S.const Ω (S.act2 τ (s j))).Has2 x ∧ x basePoint = 1 ∧ aeval x q ≠ 0
  have hJt := fun j : J => hqAux (s j) (hNSpec j) (hs j).1 (fun l => h4 ▸ (hs j).2 l) (Finset.mem_filter.1 j.2).2
  choose n o' y hn hOMem6 hy hyS hYProp9 hY5 using hJt
  let e := J.equivFin
  refine ⟨J.card, fun i => n (e.symm i), fun i => o' (e.symm i), fun i => y (e.symm i), ?_,
    fun i => ⟨hn _, hOMem6 _, hy _, hyS _, hYProp9 _⟩, fun O hE hO => ?_⟩
  · exact (Finset.card_le_univ J).trans ((Fintype.card_fin N).le.trans (hN.trans (h4 ▸ iterate_le_lift_of_le_iterate hLift (by have := three_mul_iterate_twenty_add_le hLift.1 g; omega))))
  · obtain ⟨j, hj⟩ := exists_integral_translate_of_cover S P ξ Γ.has_transfer O hE hO s basePoint q hcov
    have hjMem : j ∈ J := Finset.mem_filter.2 ⟨Finset.mem_univ _, fun τ => by
      obtain ⟨x, h1, h2, h3, -⟩ := hj τ
      exact ⟨x, h1, h2, h3⟩⟩
    refine ⟨e ⟨j, hjMem⟩, ?_⟩
    simp only [Equiv.symm_apply_apply]
    exact hY5 ⟨j, hjMem⟩ O hE hj

end ArithmeticResults.LogCotangent2
