/- Reading edition
Proves that a chart containing the identity yields homogeneous polynomial relations whose
contraction with the coordinate variables vanishes, satisfying the required cotangent
compatibility.
-/

module
public import P.Consequences.A.AdditivityOfInfinitesimalChartCoordinates
public import P.Consequences.K.KaehlerDifferentialsAndChartLinearization

@[expose] public section

noncomputable section
namespace ArithmeticResults.LogCotangent2
open MvPolynomial TrivSqZeroExt

theorem chart_cotangent_relations_holds : InfinitesimalFormExistence := by
  intro k _ r ι ρ T o e h0
  refine ⟨InfinitesimalFormExistence.additive_at_identity_of_zero_chart T h0, ?_⟩
  have hex : ∀ b, ∃ c : Fin (r + 1) → Fin (r + 1) → MvPolynomial (Fin (r + 1)) k, T.IsChartIndex b →
      ∀ (R : Type) [CommRing R] [Algebra k R] (x y : Fin (r + 1) → R) (P Q : T.CoordinateFamily (DualNumber R)),
        T.FieldInequalityAt P b (fun l => inl (x l) + inr (y l)) → T.FieldInequalityAt Q b (fun l => inl (x l)) →
        T.FieldInequalityAt (P - Q) o fun a => inl (algebraMap k R (e a)) + inr (∑ l, aeval x (c a l) * y l) := by
    intro b
    by_cases hb : T.IsChartIndex b
    · obtain ⟨c, hc⟩ := InfinitesimalFormExistence.exists_polynomial_infinitesimal_difference T h0 hb
      exact ⟨c, fun _ => hc⟩
    · exact ⟨0, fun h => absurd h hb⟩
  choose c₀ hc₀ using hex
  let N : ℕ := Finset.univ.sup fun t : Fin (r + 1) × Fin (r + 1) × Fin (r + 1) => (c₀ t.1 t.2.1 t.2.2).totalDegree
  have hN : ∀ b a l, (c₀ b a l).totalDegree ≤ N := fun b a l =>
    Finset.le_sup (f := fun t : Fin (r + 1) × Fin (r + 1) × Fin (r + 1) => (c₀ t.1 t.2.1 t.2.2).totalDegree)
      (Finset.mem_univ (b, a, l))
  choose C hHomogTerm hEvalOnChart using fun a b l : Fin (r + 1) => exists_homogeneous_chart_extension (c₀ b a l) b N (hN b a l)
  refine ⟨N + 1, fun a b l => X b * C a b l - if l = b then ∑ j, X j * C a b j else 0, ?_, ?_, ?_⟩
  · intro a b l
    refine IsHomogeneous.sub ?_ ?_
    · simpa [add_comm] using (isHomogeneous_X k b).mul (hHomogTerm a b l)
    · split_ifs
      · exact IsHomogeneous.sum _ _ _ fun j _ => by simpa [add_comm] using (isHomogeneous_X k j).mul (hHomogTerm a b j)
      · exact isHomogeneous_zero _ _ _
  · intro a b
    simp only [sub_mul, Finset.sum_sub_distrib, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true,
      sub_eq_zero, Finset.sum_mul]
    exact Finset.sum_congr rfl fun j _ => by ring
  · intro R _ _ b x y P Q hP hQ
    by_cases hb : T.IsChartIndex b
    swap
    · exact InfinitesimalFormExistence.chart_of_invalid_chart T hP hb _ _ _
    have hxb : x b = 1 := by simpa using congrArg TrivSqZeroExt.fst (T.pointLift hQ).1
    have hyb : y b = 0 := by simpa using congrArg TrivSqZeroExt.snd (T.pointLift hP).1
    refine InfinitesimalFormExistence.chart_coords_congr T (hc₀ b hb R x y P Q hP hQ) (funext fun a => ?_)
    have h : ∀ l, aeval x (X b * C a b l - if l = b then ∑ j, X j * C a b j else 0) * y l =
        aeval x (c₀ b a l) * y l := by
      intro l
      by_cases hl : l = b
      · subst hl; simp [hyb]
      · simp [hl, hxb, hEvalOnChart a b l R x hxb]
    simp only [h]

end ArithmeticResults.LogCotangent2
