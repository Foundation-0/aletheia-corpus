/- Reading edition
Combines normalized exponential and theta uniformization data with compatible Galois
actions to obtain transformation laws on torsion points and construct a period
representation.
-/

import P.Periods.C.ConcreteEstimateInterfaces
import P.Periods.A.ArithmeticThetaSystemHomomorphisms
import P.Periods.P.PeriodScalingAndInvariantThetaSystems
import P.Periods.G.GaloisEquivarianceOfPeriodForms
import P.Periods.C.CombinedThetaCoordinateProperties

namespace PeriodLatticeRealization.ConcreteEstimates.LawExists

open Transcendence.K Torsion5 AbelianVarietyGalois CategoryTheory AlgebraicGeometry Matrix

open private pair_consistency_of_continuous from P.Periods.G.GaloisEquivarianceOfPeriodForms

variable {K : ComplexSubfield} [NumberField K] {A : AbelianVariety3 K} {e : AlgNumbers →+* ℂ} {m k : ℕ} {c : importedCharts A.X (Fin m)}
  {U : A.X.left.Opens} {t : Fin (dim A) → Γ(A.X.left, U)} {u : (Fin (dim A) → ℂ) →+ CoordinateFamily A (e.comp (algebraMap K AlgNumbers))}

omit [NumberField K] in
theorem uniformization_of_normalized_exp (hu : IsNormalizedExponential (U := U) t u) (Z : ThetaCoordinateUniformization c u k) : diagonalEqualizer.stepFiber.ExplicitRepresentation (diagonalEqualizer.stepFiber.model5 A) Z.Ω Z.cover :=
  ⟨rfl, Z.siegelProof, ⟨fun a z => ThetaArithmetic.T.mem_lattice_iff_eq_integral_shift.2 (Z.kernel a z), k, Z.ne_zero, fun _ hl =>
    (ThetaArithmetic.T.mem_lattice_iff_eq_integral_shift.1 hl).elim fun l' h => h ▸ Z.exponent l'⟩, U, t, u, Z.linear, ⟨hu.1, hu.2, hu.3, hu.4⟩,
    Z.det_ne_zero, Z.coverEq⟩

omit [NumberField K] in
theorem quadratic_packing_normal_form (Z : ThetaCoordinateUniformization c u k)
    {φ : AbelianVarietyArithmetic.Invariant2 (e '' K) →* Module.End ℤ (CoordinateFamily A (e.comp (algebraMap K AlgNumbers)))} (ga : Jacobian2.J.GaloisUniformization Z.Ω Z.cover φ)
    (mor : ∀ σ P, (φ σ P).schemeHom = specMap2 (σ.1 : ℂ →+* ℂ) ≫ P.schemeHom) (σ : AbelianVarietyArithmetic.Invariant2 (e '' K)) :
    ∃ F, IsHolomorphicAtIdentity Z.Ω 1 F ∧ (∀ l, Z.cover l = 0 → translateWitt 1 (16 • l) F = F) ∧ ∀ n : ℕ, n ≠ 0 →
      ∃ (U : V (Fin (dim A)) →ₗ[ℝ] V (Fin (dim A))) (d : ℂ), ∀ a, Z.cover (n • a) = 0 →
        φ σ (Z.cover a) = Z.cover (U a) ∧ σ.1 (thetaChar Z.Ω (4 • a)) = d * F (4 • U a) ∧
          ∀ b, Z.cover (n • b) = 0 → σ.1 (ex (16 * sym a b)) = ex (16 * sym (U a) (U b)) := by
  have hSigmaFix : ∀ z ∈ K, σ.1 (e z) = e z := fun z hz => σ.2 _ ⟨z, hz, rfl⟩
  obtain ⟨B, F, int, hConj, law⟩ := Jacobian2.J.GaloisTorsion.conj ga hSigmaFix
  have pr := Jacobian2.J.GaloisTorsion.pairing_consistent_of_linear_lift hSigmaFix int fun n n₀ => (law n n₀).imp fun U ⟨_, h⟩ a o => ⟨(h a o).1, (h a o).2.2⟩
  obtain ⟨w, hw, period, conj⟩ := galois_theta_values_proportional Z ga mor hSigmaFix
  have pair := pair_consistency_of_continuous ga hSigmaFix hw period conj
  obtain rfl := Jacobian2.J.GaloisTorsion.consistent_pairing_unique ga hSigmaFix pr pair
  have eq (a b) : ThetaArithmetic.T.IntegralBilinearForms.hbStep (dim A) a b = 16 * sym a b := rfl
  refine ⟨F, (hConj eq).1, (hConj eq).2, fun n n₀ => (law n n₀).imp fun U => .imp fun d h a o =>
    ⟨(h a o).1.2, (h a o).2.1, fun b q => ((h a o).2.2 b q).trans ?_⟩⟩
  rw [eq, Complex.ofReal_mul, Complex.ofReal_ofNat]

theorem exists_period_representation4 (hu : IsNormalizedExponential (U := U) t u) (Z : ThetaCoordinateUniformization c u k) :
    ∃ X : ThetaCoverData (dim A) k (CoordinateFamily A (e.comp (algebraMap K AlgNumbers))) (Invariant2 (e '' K)), X.Ω = Z.Ω ∧ X.map = Z.cover ∧
      ∀ σ P, (X.action σ P).schemeHom = specMap2 (σ.1 : ℂ →+* ℂ) ≫ P.schemeHom := by
  obtain ⟨φ, ga, mor, -⟩ := exists_galois_action (uniformization_of_normalized_exp hu Z)
  have hValEq : AbelianVarietyGalois.Invariant2 (e '' K) = AbelianVarietyArithmetic.Invariant2 (e '' K) := by ext; rfl
  let f := (MulEquiv.subgroupCongr hValEq).toMonoidHom
  let X : ThetaCoverData (dim A) k (CoordinateFamily A (e.comp (algebraMap K AlgNumbers))) (AbelianVarietyGalois.Invariant2 (e '' K)) :=
    { Ω := Z.Ω
      map := Z.cover
      action := φ.comp f
      siegelProof := Z.siegelProof
      ne_zero := Z.ne_zero
      surjective := (uniformization_of_normalized_exp hu Z).jet_block_map_eq_top
      integral := Z.kernel
      exponent := Z.exponent
      conjugate := fun σ => quadratic_packing_normal_form Z ga mor (f σ) }
  exact ⟨X, rfl, rfl, fun σ P => mor (f σ) P⟩

end PeriodLatticeRealization.ConcreteEstimates.LawExists
