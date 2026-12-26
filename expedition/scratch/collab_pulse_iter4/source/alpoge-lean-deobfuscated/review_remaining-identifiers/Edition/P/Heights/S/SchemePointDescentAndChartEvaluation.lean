/- Reading edition
Shows that section evaluation commutes with scalar extension, descends invariant complex
points to algebraic points, and detects chart membership from nonzero evaluations.
-/

import P.AdditionalResults.S.SpecPointsAndTranslationMaps
import P.AdditionalResults.G.GaloisEquivarianceOfAnalyticMaps
import P.AdditionalResults.E.EtaleIdentityChartsAndDimension
import P.Heights.S.SchemeChartsAndAnalyticPeriodChanges
set_option autoImplicit false

noncomputable section
namespace CanonicalHeights2.P.SchemeChartsAndPeriods
open CategoryTheory AlgebraicGeometry
open AbelianVarietyArithmetic (AbelianVariety3 ComplexSubfield AlgNumbers)
open diagonalEqualizer.stepFiber (KernelTestBounds conjugateMap)

theorem map_mem_open_and_eval {K R R' : Type} [Field K] [CommRing R] [CommRing R'] (A : AbelianVariety3 K) {i : K →+* R} {i' : K →+* R'} (ψ : R →+* R') (h : ψ.comp i = i')
    (P : Hypotheses.CoordinateFamily A i) {U : A.X.left.Opens} (m : ⊤ ≤ P.schemeHom ⁻¹ᵁ U) :
    ⊤ ≤ (Hypotheses.CoordinateFamily.map A ψ h P).schemeHom ⁻¹ᵁ U ∧ ∀ s, Hypotheses.ev (Hypotheses.CoordinateFamily.map A ψ h P).schemeHom U s = ψ (Hypotheses.ev P.schemeHom U s) := by
  rw [Hypotheses.map_point_morphism]
  exact Hypotheses.ComplexUniformization.top_le_preimage_and_ev_spec_map m ψ

theorem exists_geometric_point_of_fixed {K : ComplexSubfield} {A : AbelianVariety3 K} {e : AlgNumbers →+* ℂ} (P : KernelTestBounds A e) (h : ∀ (σ : RingAut ℂ) (k : ∀ z, σ (e z) = e z), conjugateMap A (fun z _ => k z) P = P) :
    ∃ P' : Hypotheses.GeometricPoint2 A, Hypotheses.CoordinateFamily.map A e rfl P' = P := by
  obtain ⟨y, hy⟩ := diagonalEqualizer.stepFiber.exists_descent_of_aut_invariant e P.schemeHom fun σ k => (Hypotheses.map_point_morphism A _ _ P).symm.trans (congrArg Hypotheses.CoordinateFamily.schemeHom (h σ k))
  have := diagonalEqualizer.stepFiber.specMap_epi_of_field e
  have w : y ≫ A.X.hom = Hypotheses.specMap2 (algebraMap K AlgNumbers) := composeLeft (algebraMap K AlgNumbers) e A.X.hom y ((congrArg (· ≫ A.X.hom) hy).trans (Over.w P.hom))
  let P' : Hypotheses.GeometricPoint2 A := Additive.ofMul (Over.homMk (U := Hypotheses.spec (algebraMap K AlgNumbers)) (V := A.X) y w)
  exact ⟨P', Hypotheses.CoordinateFamily.ext ((Hypotheses.map_point_morphism A e rfl P').trans hy)⟩

theorem ev_one_of_mem_open {R : Type} [Field R] {Y : Scheme.{0}} (P : Spec (.of R) ⟶ Y) (U : Y.Opens) (h : ⊤ ≤ P ⁻¹ᵁ U) : Hypotheses.ev P U 1 = 1 :=
  (dif_pos h).trans (one2 P U h)

theorem mem_chart_of_ev_ne_zero {R : Type} [Field R] {Y : Scheme.{0}} (P : Spec (.of R) ⟶ Y) {U U' : Y.Opens} (h : ⊤ ≤ P ⁻¹ᵁ U) (s : Γ(Y, U)) (n : Hypotheses.ev P U s ≠ 0)
    (e : U ⊓ U' = Y.basicOpen s) : ⊤ ≤ P ⁻¹ᵁ U' :=
  (top_le_preimage_iff_closedPoint_mem P U').2 ((e.ge.trans inf_le_right) ((top_le_preimage_iff_closedPoint_mem P _).1 (top_le_preimage_basicOpen_of_eval_ne_zero P U h s fun z => n ((dif_pos h).trans z))))

end CanonicalHeights2.P.SchemeChartsAndPeriods
