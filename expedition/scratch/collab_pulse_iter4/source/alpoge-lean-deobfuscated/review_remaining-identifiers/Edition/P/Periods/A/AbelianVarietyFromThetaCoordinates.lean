/- Reading edition
Constructs an abelian variety from a periodic projective parametrization with algebraic
torsion values and Galois stability, identifying its exponential kernel and geometric
point coordinates.
-/

import P.Periods.A.AffineLiftsAndAdditiveThetaConjugation
import P.Periods.C.CyclotomicAndPeriodGaloisActions
import P.Periods.T.TorsionGaloisActionOnModels

namespace PeriodLatticeRealization

open AbelianVarietyGalois

theorem galois_action_criterion (K : ComplexSubfield) [NumberField K] {e : AlgNumbers →+* ℂ} {g m : ℕ} {f : (Fin g → ℂ) → Fin m → ℂ} {Λ}
    (h : IsProjectiveLatticeEmbedding f Λ) (alg : ∀ (n : ℕ) z, n ≠ 0 → n • z ∈ Λ → ∃ y, LatticeDescription e y (f z))
    (bounded_images_form_sublattice : ∀ σ : AbelianVarietyGalois.Invariant2 (e '' K),
      (∃ a : ℂ, σ.1 ∘ f 0 = a • f 0) ∧ ∀ z, ∃ z', ∃ a : ℂ, σ.1 ∘ f z = a • f z') :
    ∃ (A : AbelianVariety3 K) (F : UniformizationData A e g) (c : importedCharts A.X (Fin m)) (T : (Fin g → ℂ) ≃ₗ[ℂ] (Fin g → ℂ)),
      (∀ z, F.exp (T z) = 0 ↔ z ∈ Λ) ∧ (∀ y z, LatticeDescription e y (f z) → ∃ P, CoordinateFamily.map A e rfl P = F.exp (T z)) ∧
        (∀ (P : GeometricPoint2 A) y z, CoordinateFamily.map A e rfl P = F.exp (T z) → (c.IsChartCoordinates P.schemeHom y ↔ LatticeDescription e y (f z))) ∧
        ∀ (P : GeometricPoint2 A) (y : Fin m → AlgNumbers) (s : absoluteGaloisGroup K), c.IsChartCoordinates P.schemeHom y →
          (s • P = P ↔ ∀ i j, s.1 (y i / y j) = y i / y j) := by
  have tor : Torsion5.ThetaCoordinateProperties e Λ f := ⟨h.1, h.2, h.4, h.3, h.5, fun z n n₀ k =>
    (alg n z n₀ k).elim fun y ⟨c, _, q⟩ => ⟨c, y, q⟩⟩
  obtain ⟨B, c, u, hu⟩ := tor.exists_abelian_variety_uniformization K fun σ hσ => by
    let τ : AbelianVarietyGalois.Invariant2 (e '' K) := ⟨σ, by rintro _ ⟨x, hx, rfl⟩; exact hσ x hx⟩
    refine exists_quotient_hom tor (bounded_images_form_sublattice τ).2 (fun w => ?_) (bounded_images_form_sublattice τ).1
    obtain ⟨z, a, q⟩ := (bounded_images_form_sublattice τ⁻¹).2 w
    refine ⟨z, (σ a)⁻¹, funext fun i => ?_⟩
    rw [Pi.smul_apply, smul_eq_mul, eq_inv_mul_iff_mul_eq₀ ((map_ne_zero σ).2 (Torsion5.aut_scale_ne_zero tor q)), ← map_mul]
    exact (congrArg σ (congrFun q i)).symm.trans (σ.apply_symm_apply _)
  obtain rfl : dim ⟨B.X, B.grp, B.proper, B.integral⟩ = g := (hu.dim tor).trans (by simp)
  obtain ⟨F⟩ := ((exists_period_data_and_finite_fixers K).2 ⟨B.X, B.grp, B.proper, B.integral⟩ e).1
  obtain ⟨T, hT⟩ := hu.exp tor (w := F.exp) ⟨F.uniformization2.1, F.uniformization2.2, F.uniformization2.3, F.uniformization2.4⟩
  have rep (z) : F.exp (T.symm.toLinearEquiv z) = u z := (hT _).trans (congrArg u (by simp))
  refine ⟨⟨B.X, B.grp, B.proper, B.integral⟩, F, ⟨c.U, c.t, c.isAffineOpen_chart, c.cover, c.one, c.inf, c.mul, c.gen⟩,
    T.symm.toLinearEquiv, fun z => ?_, fun y z ⟨a, _, q⟩ => ?_, fun P y z hP => ⟨fun k => ?_, fun ⟨a, a₀, q⟩ => ?_⟩,
    fun P y s (k : c.FieldInequalityAt P.schemeHom y) => ?_⟩
  · rw [rep]
    exact SetLike.ext_iff.1 hu.ker _
  · rw [rep]
    exact (hu.exists_geometric_point_iff_algebraic_coords z).2 ⟨a, y, q⟩
  · obtain ⟨a, q⟩ := ((hP.trans (rep z)).symm ▸ hu.co z).smul.1 (Torsion5.ProjectiveCoordCover.FieldInequalityAt.map c e k)
    exact ⟨(a : ℂ)⁻¹, inv_ne_zero a.ne_zero, (eq_inv_smul_iff₀ a.ne_zero).2 q.symm⟩
  · obtain ⟨Q, hQ, hQ'⟩ := Torsion5.ProjectiveCoordCover.FieldInequalityAt.exists_factor_of_surjective c (algebraMap K AlgNumbers) e (P := (u z).hom)
      ((hu.co z).smul.2 ⟨Units.mk0 a⁻¹ (inv_ne_zero a₀), (eq_inv_smul_iff₀ a₀).2 q.symm⟩)
    obtain rfl : Q = P := Torsion5.map_injective_of_injective2 B e ((Hypotheses.CoordinateFamily.ext hQ').trans (hP.trans (rep z)).symm)
    exact hQ
  · have k' : c.FieldInequalityAt (s • P).schemeHom fun i => s.1 (y i) := Torsion5.ProjectiveCoordCover.FieldInequalityAt.map c (s.1 : AlgNumbers →+* AlgNumbers) k
    refine ⟨fun q i j => ?_, fun q => Torsion5.ProjectiveCoordCover.FieldInequalityAt.ext c (P := (s • P).hom) (Q := P.hom) k' ?_⟩
    · obtain ⟨a, ha⟩ := k.smul.1 (q ▸ k')
      rw [map_div₀, congrFun ha i, congrFun ha j]
      exact mul_div_mul_left _ _ a.ne_zero
    · obtain ⟨j, -, u, -⟩ := id k
      refine k.smul.2 ⟨Units.mk0 _ (div_ne_zero ((map_ne_zero s.1).2 u.ne_zero) u.ne_zero), funext fun i => ?_⟩
      have := q i j
      rw [map_div₀, div_eq_iff ((map_ne_zero s.1).2 u.ne_zero)] at this
      exact this.trans (div_mul_comm ..)

end PeriodLatticeRealization
