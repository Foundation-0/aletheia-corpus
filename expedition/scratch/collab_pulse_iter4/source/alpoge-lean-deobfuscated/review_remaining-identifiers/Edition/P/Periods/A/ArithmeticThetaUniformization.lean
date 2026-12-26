/- Reading edition
Use a Galois-invariant polarization to get theta data at levels 16, 32, … and prove the dense
multiples criterion. Elimination and arithmetic bounds give a uniform factorial parameter.
-/

import P.Periods.W.WeightedTangentUniformBoundAssembly
import P.Periods.C.CoreStatementTriple
import P.Periods.S.SymplecticProjectionFromOrbitZeros
import P.Periods.T.ThetaHeightFromTraceModels
import P.Periods.D.DescentOfProjectedThetaImages
import P.Periods.P.PolarizationAndPeriodCovers

namespace PeriodLatticeRealization

open AbelianVarietyGalois Transcendence.K MvPolynomial CategoryTheory AlgebraicGeometry Matrix NumberField

open private IsComplexStructure.exists_polarization_of_hermitian from P.Periods.P.PolarizationAndPeriodCovers in
theorem UniformizationData.exists_invariant_polarization {K : ComplexSubfield} [NumberField K] {A : AbelianVariety3 K} {e g} (F : UniformizationData A e g) {χ}
    (hχ : IsCyclotomicCharacter χ) : ∃ E k, k ≠ 0 ∧ IsPolarizationForm F.complex E k ∧ ∀ s, ScalesPolarization (F.law s) (χ s) E E := by
  obtain rfl := F.dim_eq
  have x : Hypotheses.IsNormalizedExponential (X := diagonalEqualizer.stepFiber.model5 A) F.parameter F.exp := ⟨F.uniformization2.1, F.uniformization2.2, F.uniformization2.3, F.uniformization2.4⟩
  obtain ⟨H, pos, int⟩ := ThetaArithmetic.T.exists_posDef_integral_on_kernel x (Hypotheses.exponential_kernel_is_lattice _ _ _ _ _ _ x)
  have mem (a) : F.exp (F.period.col a) = 0 := (F.kernel _).2 ⟨Pi.single a 1, (mulVec_single_one _ a).symm.trans
    (congrArg _ (funext fun i => by simp [Pi.single_apply]))⟩
  obtain ⟨E, hE⟩ := IsComplexStructure.exists_polarization_of_hermitian F.periodLattice4 pos fun a b => int _ (mem a) _ (mem b)
  exact (polarized_period_galois_compat K A e _ F χ hχ E 0 hE).exists_invariant_polarization

theorem theta_uniformization_exists : ThetaUniformizationExistence2 := by
  refine ⟨fun g hg => ⟨16 * reductionConstant g, hg, by omega, dvd_mul_right _ _⟩, fun K _ A e => ?_⟩
  obtain ⟨⟨χ, hχ⟩, h⟩ := exists_period_data_and_finite_fixers K
  obtain ⟨F⟩ := (h A e).1
  obtain ⟨D, k, k₀, hD, inv⟩ := F.exists_invariant_polarization hχ
  exact ⟨k, fun N => exists_level_data_of_invariant_form K A e _ F χ D k N hχ hD k₀ inv⟩

variable {K : ComplexSubfield} {A : AbelianVariety3 K} {σ : K →+* ℂ} {e : AlgNumbers →+* ℂ} {g k N m : ℕ}

private theorem map_map2 {R R' R'' : Type} [CommRing R] [CommRing R'] [CommRing R''] {i : K →+* R} {i' : K →+* R'}
    {i'' : K →+* R''} {ψ : R →+* R'} {ψ' : R' →+* R''} {χ : R →+* R''} (w : ψ'.comp ψ = χ) (h : ψ.comp i = i')
    (h' : ψ'.comp i' = i'') (h'' : χ.comp i = i'') (P : CoordinateFamily A i) :
    CoordinateFamily.map A ψ' h' (CoordinateFamily.map A ψ h P) = CoordinateFamily.map A χ h'' P := diagonalEqualizer.FixingAutomorphisms.map_map_of_comp_eq2 (A := diagonalEqualizer.stepFiber.model5 A) w h h' h'' P

private theorem map_id2 (P : CoordinateFamily A σ) : CoordinateFamily.map A (RingHom.id ℂ) σ.id_comp P = P := CoordinateFamily.ext (by
  change specMap2 (RingHom.id ℂ) ≫ P.schemeHom = _
  simp [specMap2])

private theorem ThetaUniformization3.eval_map_eq_zero_iff (X : ThetaUniformization3 A σ g k N m) {τ : ℂ →+* ℂ} {h : τ.comp σ = σ} {x x'}
    (move : CoordinateFamily.map A τ h (X.uniformizationHom x) = X.uniformizationHom x') {Q : MvPolynomial (Fin m) ℂ} {n : ℕ} (hQ : Q.IsHomogeneous n) :
    eval (X.form · x') (map τ Q) = 0 ↔ eval (X.form · x) Q = 0 := by
  obtain ⟨κ, hKappa, q⟩ := (X.map_eq_uniformization_iff_matches τ h (P := X.uniformizationHom x) (X.unitFactor2 x) x').1 move
  rw [q, eval_smul_of_isHomogeneous (hQ.map τ), mul_eq_zero_iff_left (pow_ne_zero n hKappa), ← map_eval, map_eq_zero]

open private dense_sequence_meets_nonempty_open from P.Periods.G.GenusOneThetaModelsFromDenseOrbits in
private theorem ThetaUniformization3.dense_multiples_of_avoids_proper_subvarieties [NumberField K] (X : ThetaUniformization3 A (e.comp (algebraMap K AlgNumbers)) g k N m)
    (N₀ : N ≠ 0) (hN : Even N) {P : CoordinateFamily A (RingHom.id K)} (off : AvoidsProperSubvarietyMultiples P) : HasDenseMultiples P := by
  intro O hO
  obtain ⟨a, ha⟩ := X.uniformization_surjective2 (CoordinateFamily.map A _ (RingHom.comp_id _) P)
  let c := X.toChartAtlas
  refine (dense_sequence_meets_nonempty_open ⟨c.1, c.2, c.3, c.4, c.5, c.6, c.7, c.8⟩ (u := fun x => (X.uniformizationHom x).hom)
    X.uniformization_surjective2 X.unitFactor2 (z := (· • a)) (fun Q n hQ zero w => by_contra fun ne => ?_) hO).imp fun j hj => ?_
  swap
  · rw [map_nsmul, ha, ← map_nsmul] at hj
    exact fun x _ => Subsingleton.elim (specMap2 (e.comp (algebraMap K AlgNumbers)) default) x ▸
      hj (Set.mem_univ (default : Spec (.of ℂ)))
  have n₀ : n ≠ 0 := by
    rintro rfl
    have e (x) : eval x Q = eval 0 Q := by simpa using (eval_smul_of_isHomogeneous hQ 0 x).symm
    exact ne ((e _).trans ((e _).symm.trans (zero 0)))
  let S := (fun Q x => eval (X.form · x) Q) '' {Q | Q.IsHomogeneous n ∧ ∀ j : ℕ, eval (X.form · (j • a)) Q = 0}
  have fix (τ : ℂ →+* ℂ) (h) : CoordinateFamily.map A τ h (X.uniformizationHom a) = X.uniformizationHom a := by
    rw [ha]
    exact map_map2 h _ _ _ P
  have key {τ : ℂ →+* ℂ} {h x x'} (move : CoordinateFamily.map A τ h (X.uniformizationHom x) = X.uniformizationHom x') (z : ∀ F ∈ S, F x' = 0) :
      ∀ F ∈ S, F x = 0 := by
    rintro _ ⟨G, ⟨hG, G₀⟩, rfl⟩
    exact (X.eval_map_eq_zero_iff move hG).1 (z _ ⟨_, ⟨hG.map τ, fun j => (X.eval_map_eq_zero_iff (h := h)
      (by rw [map_nsmul, map_nsmul, fix]) hG).2 (G₀ j)⟩, rfl⟩)
  have k₀ := X.ne_zero
  have hImageIff (x) : X.uniformizationHom x ∈ X.uniformizationHom '' {x | ∀ F ∈ S, F x = 0} ↔ ∀ F ∈ S, F x = 0 :=
    ⟨fun ⟨_, z, q⟩ => key ((map_id2 _).trans q.symm) z, fun z => ⟨x, z, rfl⟩⟩
  obtain ⟨p, δ, hp, p₁, δ₀, hDelta0, ⟨x, hx⟩, hNorm⟩ := exists_invariant_orbit_projection X.siegelProof (even_two_mul k)
    (by positivity) (S := S) (q := n * N ^ 2) (by
      rintro _ ⟨G, hG, rfl⟩
      exact IsWeightedAutomorphic.isSection_eval_homogeneous2 X.isSection2 hG.1) (by positivity) ⟨_, ⟨Q, ⟨hQ, zero⟩, rfl⟩, Function.ne_iff.2 ⟨w, ne⟩⟩
    (a := a) (by
      rintro _ ⟨G, hG, rfl⟩
      exact hG.2) X.uniformization_surjective2 (fun l => by
      rw [Nat.cast_mul, mul_smul, Nat.cast_smul_eq_nsmul, map_nsmul, X.uniformization_k_smul_int_eq_zero, smul_zero]) hImageIff
  obtain ⟨B, φ, sub, lt, mem⟩ := X.exists_lower_dim_of_stable_projection N₀ hN hp p₁ δ₀ hDelta0 fun τ h => by
    have h' : (τ.symm : ℂ →+* ℂ).comp _ = _ := RingHom.ext fun z => τ.symm_apply_eq.2 (RingHom.congr_fun h z).symm
    have left (y) := (map_map2 (A := A) τ.symm_comp h h' _ y).trans (map_id2 y)
    refine hNorm ((CoordinateFamily.map A _ h).toAddEquiv (CoordinateFamily.map A _ h') (AddMonoidHom.ext left) (AddMonoidHom.ext fun y =>
      (map_map2 τ.comp_symm h' h _ y).trans (map_id2 y))) (fix _ h) fun y => ?_
    obtain ⟨y, rfl⟩ := X.uniformization_surjective2 y
    obtain ⟨y', q⟩ := X.uniformization_surjective2 (CoordinateFamily.map A _ h (X.uniformizationHom y))
    rw [AddMonoidHom.toAddEquiv_apply, ← q, hImageIff, hImageIff]
    exact ⟨key q.symm, key ((congrArg (CoordinateFamily.map A _ h') q).trans (left _))⟩
  exact off B φ δ sub (lt.trans_eq X.dim_eq.symm) δ₀ (mem _ x (by rw [map_map2 rfl _ _ (RingHom.comp_id _), map_nsmul, ← ha, hx]))

theorem rational_point_criteria : DenseMultiplesCriterion := by
  intro K _ A P
  have := AlgebraicClosure.isAlgebraic ℚ
  let e : AlgNumbers →+* ℂ := (IsAlgClosed.lift : AlgNumbers →ₐ[ℚ] ℂ)
  refine ⟨fun off => ?_, fun simple infinite B φ n sub lt n₀ ⟨Q, hQ⟩ => ?_⟩
  · obtain ⟨k, h⟩ := theta_uniformization_exists.2 K A e
    obtain ⟨m, ⟨X⟩⟩ := h 16 (by decide) dvd_rfl
    exact X.dense_multiples_of_avoids_proper_subvarieties (by decide) (by decide) off
  obtain ⟨U, t, u, hu⟩ := exists_normalized_exponential B (e.comp (algebraMap K AlgNumbers))
  have : IsEmpty (Fin (dim B)) := simple B φ sub lt ▸ inferInstance
  obtain rfl : Q = 0 := Hypotheses.map_injective_of_field (diagonalEqualizer.stepFiber.model5 B) e rfl (hu.surj.subsingleton.elim _ _)
  exact infinite (isOfFinAddOrder_iff_nsmul_eq_zero.2 ⟨n, n₀.bot_lt, Hypotheses.map_injective_of_field (diagonalEqualizer.stepFiber.model5 A)
    (algebraMap K AlgNumbers) rfl (hQ.symm.trans ((map_zero φ).trans (map_zero _).symm))⟩)

open Witnesses in
theorem exists_bounded_theta_uniformization {e : ℕ → ℕ} {C : ℕ → ℕ → ℕ} (h : HeightFunctions.EliminationBound e C) {b n : ℕ} [NumberField K]
    (deg : Module.finrank ℚ K ≤ min b n) (hDiscrLe : (discr K).natAbs ≤ n) (good : HasGoodReductionAbove b n A) (i : AlgNumbers →+* ℂ)
    (N₀ : N ≠ 0) (hN : 16 ∣ N) : ∃ m, Nonempty (ThetaUniformization3 A (i.comp (algebraMap K AlgNumbers)) (dim A)
      (dimensionAdjustedFactorialBound b (searchBound b n (uniformLevelHeightBound e C b))).factorial N m) := by
  obtain ⟨⟨χ, hχ⟩, frames⟩ := exists_period_data_and_finite_fixers K
  obtain ⟨F⟩ := (frames A i).1
  obtain ⟨E, hE, inv⟩ := (uniform_bounds_of_weighted_tangent e C h b n _ le_rfl).exists_polarization2 K A i _ F (le_min_iff.1 deg).1 good.1
    ⟨(le_min_iff.1 deg).2, hDiscrLe⟩ good.2 χ hχ
  exact exists_level_data_of_invariant_form K A i _ F χ E _ N hχ hE (Nat.factorial_ne_zero _) inv N₀ hN

end PeriodLatticeRealization
