/- Reading edition
Derives a rational period map from base theta data and subvariety dimension inputs, notes
that the zero subalgebra consists of symmetric matrices, and assembles further rationality
statements.
-/

import P.SpecialSubvarieties.P.ProductEmbeddingsAndPeriodMaps
import P.SpecialSubvarieties.Z.ZilberPinkLevelProperties
import P.Shimura.S.SegreCoordinatesAndFieldDefinedLoci
import P.Shimura.M.MixedLocusSubvarietiesAndDimensions

set_option autoImplicit false
namespace ShimuraComponentBounds.SubvarietyBasicProperties
open PureShimura2 MixedShimura3 MixedShimura3.MixedDatum
theorem integralMatrixAction (a : OptimalSubvarietyInputs) {g r M : ℕ} {B : MixedDatum g} {κ : Type} [Fintype κ] {θ : Vec2 B.D.n ℝ → κ → ℂ} {𝒯} (b : B.D.Base M θ 𝒯) (M0 : 0 < M)
    (h3 : 3 ∣ M) (go : ∃ c 𝒯, MixedShimura2.Good g M c 𝒯) (normExponent : ∃ 𝒯, Siegel2.F.ImportedModel (B.X r) (stateAt (MixedShimura2.co M) θ) 𝒯)
    (al : ∀ (l : B.L r) x, TorsionMatrixCompatibility l x → Siegel2.F.Subvariety2 (B.X r) (Siegel2.F.coordForm (stateAt (MixedShimura2.co M) θ)) (levelOrbit M (pairedLocus l x)) ∧
      Siegel2.F.dim (B.X r) (Siegel2.F.coordForm (stateAt (MixedShimura2.co M) θ)) (levelOrbit M (pairedLocus l x)) = hFinMod l x) : RationalPeriodMap B r M θ := by
  refine ⟨⟨M0, h3, go, _, b⟩, normExponent, fun x u z v => ?_, al⟩
  obtain ⟨c, 𝒮, go⟩ := go
  obtain ⟨_, normExponent⟩ := normExponent
  have hBound := a.b.hMLeB2 g r M c 𝒮 go
  refine ⟨fun p => ?_, ?_⟩
  · obtain ⟨p1, p2⟩ := MixedShimura3.M.proportional_of_segre_proportional p (normExponent.ne _ v)
    obtain ⟨γ, c, e⟩ := hBound.sep _ u.1 _ v.1 p1
    obtain ⟨δ, d, e'⟩ := (b.sep _ u.2 _ v.2).1 p2
    exact ⟨γ, c, δ, d, x, rfl, Prod.ext e e'⟩
  · rintro ⟨γ, c, δ, d, y, rfl, rfl⟩
    exact MixedShimura3.T.tensor_proportional2 (((hBound.mem γ).1 c).2 _ u.1) ((b.sep _ u.2 _ v.2).2 ⟨δ, d, rfl⟩)
theorem hyPolar {r : ℕ} : ∀ S ∈ (⊥ : MixedShimura2.Sub r), S.IsSymm := fun S u => by rw [show S = 0 from u]; exact Matrix.isSymm_zero
theorem theta_base_compat (a : OptimalSubvarietyInputs) (f : MixedCoordinateModels.IsTrivialOn 7) : RationalPeriodMapAtLevel := fun g M l r B κ _ θ 𝒯 b =>
  have h3 := MixedCoordinateModels.residue_zero_iff_exists_nsmul l
  (f.lb.hKappaInput g M l r ⊥ hyPolar).elim fun 𝒟 =>
    integralMatrixAction a b l.1 h3 (f.lb.good g M l) (f.quadratic_limit_of_bounded_defect g M l r ⊥ 𝒟 h3 B κ θ 𝒯 b).1 (f.level_locus_subvariety_and_dim g M l r ⊥ 𝒟 h3 B κ θ 𝒯 b)
theorem main_theorem12 (a : OptimalSubvarietyInputs) (heights_statement_holds : FormCharacterization) (quadratic_limit_of_bounded_defect : CoordinateComparisonAndActionGraphs) (al : SliceSubvarietyAndDimension) : RationalPeriodMapEventually := fun g =>
  MixedShimura2.EventuallyOnPositiveMultiples.mono (MixedShimura2.EventuallyOnPositiveMultiples.conj2 (MixedShimura2.EventuallyOnPositiveMultiples.conj2 (a.b.frobBase g) (a.b.stabilizer2 g)) (MixedShimura2.EventuallyOnPositiveMultiples.conj2 (quadratic_limit_of_bounded_defect g) (level_locus_subvariety_and_dim a heights_statement_holds quadratic_limit_of_bounded_defect al g)))
    fun _ M0 ⟨⟨go, mu⟩, quadratic_limit_of_bounded_defect, al⟩ h3 r B κ _ θ 𝒯 b => (mu r ⊥ hyPolar).elim fun 𝒟 =>
      integralMatrixAction a b M0 h3 go (quadratic_limit_of_bounded_defect r ⊥ 𝒟 h3 B κ θ 𝒯 b).1 (al r ⊥ 𝒟 h3 B κ θ 𝒯 b)
end ShimuraComponentBounds.SubvarietyBasicProperties
