/- Reading edition
Combines chart relations, bracket compatibility and a global subtraction law to prove the
projective model group statement, starting from a chart covering the identity.
-/

module
public import P.Consequences.I.InvariantDifferentialsFromDualNumbers

@[expose] public section

noncomputable section
namespace ArithmeticResults.LogCotangent2
open MvPolynomial

theorem projModel_group_law_holds : CotangentRealizationReduction := by
  intro hF hC hL k _ r ι ρ hρ T hT
  obtain ⟨o, e, h0⟩ := T.cover (0 : T.CoordinateFamily k)
  obtain ⟨ht, M, c, hhom, hMSpec, hCSpec⟩ := hF k r ι ρ T o e h0
  obtain ⟨n, law, hLaw⟩ := hL k r ι ρ T
  let ω : importedLogForms ρ :=
    { M := M, g := r + 1, c := c, Λ := fun _ => ∅, homogeneous := hhom
      unit := fun L _ _ x _ _ b _ l hl => absurd hl (Finset.notMem_empty l)
      linearRelation2 := fun L _ _ x _ _ a b hb => by
        have h1 : ∑ l, aeval x (c a b l) * x l = 0 := by simpa using congrArg (aeval x) (hMSpec a b)
        simp [logValue2, h1]
      glue := fun L _ _ x y hxy _ a b b' hb hb' => by
        rw [← CotangentRealizationReduction.normalized_sum_eq_logValue (hhom a b) (hMSpec a b) hb,
          ← CotangentRealizationReduction.normalized_sum_eq_logValue (hhom a b') (hMSpec a b') hb']
        exact CotangentRealizationReduction.normalized_sum_eq_on_overlap T hρ hT hCSpec hxy hb hb' a }
  have hΛ : ∀ b, ω.Λ b = ∅ := fun _ => rfl
  let E : ∀ (L : Type) [Field L] [Algebra k L], T.CoordinateFamily L ≃ ω.RationalPoint2 L := fun L _ _ =>
    CotangentRealizationReduction.pointsEquiv T hρ hΛ hT
  have hE : ∀ (L : Type) [Field L] [Algebra k L] (P : T.CoordinateFamily L) x, (E L P).Has2 x ↔ T.Has2 P x := fun L _ _ P x =>
    CotangentRealizationReduction.change_point_equiv_has_iff T hρ hΛ hT P x
  have hHasTransfer : ∀ (L : Type) [Field L] [Algebra k L] (P : ω.RationalPoint2 L) x, P.Has2 x → T.Has2 ((E L).symm P) x :=
    fun L _ _ P x h => (hE L _ x).mp (by rwa [Equiv.apply_symm_apply])
  have hat : ∀ (L : Type) [Field L] [Algebra k L] (P : T.CoordinateFamily L) (b : Fin (r + 1)) x, T.Has2 P x → ω.InChart2 b x →
      T.FieldInequalityAt P b x := fun L _ _ P b x h hb => by
    simpa [hb.2.1] using PolynomialSubtractionLawExistence.chart_rep_of_normalize T h (hT b) (by simp [hb.2.1])
  let grp : ∀ (L : Type) [Field L] [Algebra k L], AddCommGroup (ω.RationalPoint2 L) := fun L _ _ => (E L).symm.addCommGroup
  have hsub : ∀ (L : Type) [Field L] [Algebra k L] (P Q : ω.RationalPoint2 L),
      (grp L).sub P Q = E L ((E L).symm P - (E L).symm Q) := fun _ _ _ _ _ => rfl
  let G : ω.importedGroupLaw :=
    { group := grp, n := n, law := law
      complete := fun L _ _ P Q x y hP hQ => (hLaw L _ _ x y (hHasTransfer L P x hP) (hHasTransfer L Q y hQ)).1
      sound := fun L _ _ P Q x y hP hQ j l h => by
        rw [hsub]
        exact (hE L _ _).mpr ((hLaw L _ _ x y (hHasTransfer L P x hP) (hHasTransfer L Q y hQ)).2 j l h)
      invariant := fun L _ _ P Q x y z o₁ o₂ hO hP hQ hz h₁ h₂ h₃ a D => by
        rw [hsub] at hz
        exact CotangentRealizationReduction.differential_value_sub T h0 ht hCSpec (hat L _ o₁ x (hHasTransfer L P x hP) h₁) (hat L _ o₂ y (hHasTransfer L Q y hQ) h₂)
          (hat L _ hO z ((hE L _ z).mp hz) h₃) a D }
  refine ⟨ω, G, fun L _ _ b x hx D hD l => ?_, fun L _ _ b x hx a D D' => ?_, hΛ, fun L _ _ => ?_⟩
  · obtain ⟨P, hP⟩ := T.exists_point_of_chart_solution (hT b) hx.2.1 hx.2.2
    exact CotangentRealizationReduction.deriv_eq_zero_of_values_eq_zero T h0 hCSpec hP D hD l
  · exact hC k r ι ρ T o e c h0 ht hCSpec L b x (hT b) hx.2.1 hx.2.2 a D D'
  · refine ⟨{ E L with map_add' := fun P Q => ?_ }, fun P x => hE L P x⟩
    show E L (P + Q) = E L ((E L).symm (E L P) + (E L).symm (E L Q))
    simp

end ArithmeticResults.LogCotangent2
