/- Reading edition
Uses density of rational period combinations and Galois compatibility on torsion to
construct scheme isomorphisms and affine charts for period representations.
-/

import P.Periods.T.ThetaUniformizationHeightCriteria
import P.Periods.C.ConstantBoundConsequences
import P.Periods.P.PeriodRescalingAndTorsionValues

namespace PeriodLatticeRealization

open AbelianVarietyGalois Transcendence.K CategoryTheory AlgebraicGeometry Matrix

variable {K : ComplexSubfield} {A A' : AbelianVariety3 K} {e : AlgNumbers →+* ℂ} {g k : ℕ} {ι : Type}

private theorem importedCharts.normalized_exponential_chart_compat (c : importedCharts A.X ι) {σ U} {t : Fin g → _} {u : _ →+ CoordinateFamily A σ}
    (x : IsNormalizedExponential (U := U) t u) {y : (Fin g → ℂ) → ι → ℂ} (hy : Continuous y) (y₀ : ∀ z, y z ≠ 0) {D} (hD : Dense D)
    (h : ∀ z ∈ D, c.IsChartCoordinates (u z).schemeHom (y z)) (z : Fin g → ℂ) : c.IsChartCoordinates (u z).schemeHom (y z) := by
  let c' : Torsion5.ProjectiveCoordCover A.X ι :=
    { U := c.domain, t := c.ratio, isAffineOpen_chart := c.affine, cover := c.cover, one := c.ratio_self2, inf := c.inf_eq,
      mul := c.ratio_mul, gen := c.generate }
  obtain ⟨-, j, hj, -⟩ := c'.exists_coords_of_local_ring (u z).schemeHom
  have key (i) : y z i = y z j * ev (u z).schemeHom (c.domain j) (c.ratio j i) := by
    obtain ⟨o, d⟩ := x.holomorphic (c.domain j) (c.ratio j i)
    refine Set.EqOn.of_subset_closure (f := fun w => y w i)
      (g := fun w => y w j * ev (u w).schemeHom (c.domain j) (c.ratio j i)) (fun w hw => ?_) (by fun_prop)
      (((continuous_apply j).comp hy).continuousOn.mul d.continuousOn) Set.inter_subset_left
      (hD.open_subset_closure_inter o) hj
    obtain ⟨k₁, k₂⟩ := Torsion5.ProjectiveCoordCover.FieldInequalityAt.chart2 c' (h w hw.2) j
    exact k₂ (k₁.1 hw.1) i
  exact ⟨j, hj, Ne.isUnit fun n => y₀ z (funext fun i => by rw [key, n, zero_mul, Pi.zero_apply]), key⟩

private theorem UniformizationData.dense_range_rational_periods (F : UniformizationData A e g) :
    DenseRange fun q : symplecticIndex g → ℚ => F.period *ᵥ fun i => (q i : ℂ) :=
  F.periodLattice4.2.2.denseRange.comp (DenseRange.piMap fun _ => Rat.denseRange_cast (𝕜 := ℝ)) (by fun_prop)

variable [NumberField K]

open private UniformizationData.exists_int_matrix_of_kernel_map IsComplexStructure.eq_one_of_mul_eq_self UniformizationData.is_of_fin_add_order_torsion
  from P.Periods.P.PeriodEquivalenceAndProjectivePresentations in
private theorem UniformizationData.exists_iso_of_compatible_uniformizations (F : UniformizationData A e g) (F' : UniformizationData A' e g)
    (T : (Fin g → ℂ) ≃ₗ[ℂ] (Fin g → ℂ)) (kernel : ∀ z, F'.exp (T z) = 0 ↔ F.exp z = 0)
    (action : ∀ (s : absoluteGaloisGroup K) (P : GeometricPoint2 A) (P' : GeometricPoint2 A') z w, IsOfFinAddOrder P → CoordinateFamily.map A e rfl P = F.exp z →
      CoordinateFamily.map A' e rfl P' = F'.exp (T z) → CoordinateFamily.map A e rfl (s • P) = F.exp w → CoordinateFamily.map A' e rfl (s • P') = F'.exp (T w)) :
    ∃ f : A.X ≅ A'.X, ∀ q : symplecticIndex g → ℚ, (F.exp (F.period *ᵥ fun i => (q i : ℂ))).schemeHom ≫ f.hom.left =
      (F'.exp (T (F.period *ᵥ fun i => (q i : ℂ)))).schemeHom := by
  obtain ⟨a, ha⟩ := UniformizationData.exists_int_matrix_of_kernel_map F F' (LinearMap.toMatrix' T.toLinearMap) fun z hz => by
    rw [LinearMap.toMatrix'_mulVec]
    exact (kernel z).2 hz
  obtain ⟨b, hb⟩ := UniformizationData.exists_int_matrix_of_kernel_map F' F (LinearMap.toMatrix' T.symm.toLinearMap) fun z hz => by
    rw [LinearMap.toMatrix'_mulVec]
    exact (kernel _).1 ((congrArg F'.exp (T.apply_symm_apply z)).trans hz)
  have unit : IsUnit a := by
    refine IsUnit.of_mul_eq_one_right b (IsComplexStructure.eq_one_of_mul_eq_self F.periodLattice4 ?_)
    rw [show (b * a).map ((↑) : ℤ → ℂ) = b.map (↑) * a.map (↑) from Matrix.map_mul (f := Int.castRingHom ℂ),
      ← Matrix.mul_assoc, ← hb, Matrix.mul_assoc, ← ha, ← Matrix.mul_assoc, ← LinearMap.toMatrix'_comp]
    simp
  have linear := (intertwiner_iff_period_matrix_map F.periodLattice4 F'.periodLattice4).2 ⟨_, ha⟩
  obtain ⟨φ, -, hφ⟩ := F.exists_hom_of_complex_intertwiner F' linear
  have value : ∀ q, CoordinateFamily.map A' e rfl (φ (F.torsion q)) = F'.exp (T (F.period *ᵥ fun i => (q i : ℂ))) := fun q => by
    have : T (F.period *ᵥ fun i => (q i : ℂ)) =
        LinearMap.toMatrix' T.toLinearMap *ᵥ F.period *ᵥ fun i => (q i : ℂ) := (LinearMap.toMatrix'_mulVec _ _).symm
    rw [hφ, F'.map_torsion, this, mulVec_mulVec, ha, ← mulVec_mulVec]
    congr 2
    funext i
    simp [mulVec, dotProduct]
  have inj : Function.Injective (CoordinateFamily.map A' e rfl : GeometricPoint2 A' →+ _) := Hypotheses.map_injective_of_field (diagonalEqualizer.stepFiber.model5 A') e rfl
  obtain ⟨f, ψ, hf, hψ⟩ := (galois_descent_of_period_matrices K A A' e g F F' a linear).2 unit fun s =>
    (UniformizationData.galois_compat_iff_torsion_action hφ hφ s).2 fun N m => by
      choose n hn using fun i => ZMod.intCast_surjective (((F.law s).map (· N) *ᵥ fun i => (m i : ZMod N)) i)
      have hs := (F.torsionSmulIff s N m n).2 (funext hn).symm
      refine inj ?_
      rw [hs, value]
      exact action s _ _ _ _ (UniformizationData.is_of_fin_add_order_torsion F N m) (F.map_torsion _) (value _)
        (hs ▸ F.map_torsion _)
  refine ⟨f, fun q => ?_⟩
  rw [← value, ← F.map_torsion, hφ, ← hψ]
  exact (Category.assoc _ _ _).trans
    (congrArg (specMap2 e ≫ ·) (congrArg CommaMorphism.left (hf (F.torsion q))).symm)

open private importedCharts.comap2 importedCharts.has_chart_coordinates_comap_iff from P.Periods.P.PeriodEquivalenceAndProjectivePresentations in
private theorem UniformizationData.IsUniformizedBy.exists_chart_coords_of_algebraic_torsion [Fintype ι] {F : UniformizationData A e g} {X : ThetaCoverData g k _ _}
    (cover : F.IsUniformizedBy X) {ψ : ι → V (Fin g) → ℂ} (s : X.IsAdapted5 ψ)
    (hTorsionAlg : ∀ i (n : ℕ) x, n ≠ 0 → X.map (n • x) = 0 → IsAlgebraic ℚ (ψ i x)) :
    ∃ c : importedCharts A.X ι, ∀ a, c.IsChartCoordinates (X.map a).schemeHom fun i => ψ i (16 • a) := by
  obtain ⟨f, Λ, h⟩ := s.exists_importedModel
  have tor := h.tor (e := e) hTorsionAlg
  obtain ⟨B, c, u, hu⟩ := tor.exists_abelian_variety_uniformization K fun σ hσ =>
    h.exists_galois_action_on_torsion s tor ⟨σ, by rintro _ ⟨x, hx, rfl⟩; exact hσ x hx⟩
  obtain rfl : dim ⟨B.X, B.grp, B.proper, B.integral⟩ = g := (hu.dim tor).trans (by simp)
  obtain ⟨F'⟩ := ((exists_period_data_and_finite_fixers K).2 ⟨B.X, B.grp, B.proper, B.integral⟩ e).1
  obtain ⟨T, hT⟩ := hu.exp tor (w := F'.exp) ⟨F'.uniformization2.1, F'.uniformization2.2, F'.uniformization2.3, F'.uniformization2.4⟩
  obtain ⟨N, N₀, hN⟩ := cover.1
  obtain ⟨P, hP⟩ := X.siegelProof.exists_differential_equiv_rat
  let L := N.toLinearEquiv' (N.invertibleOfIsUnitDet N₀.isUnit)
  have val (z) : F'.exp (L.symm.trans T.symm.toLinearEquiv z) = u (L.symm z) := (hT _).trans (congrArg u (by simp))
  have rep : ∀ z, ∃ a, F.exp z = X.map a ∧ F'.exp (L.symm.trans T.symm.toLinearEquiv z) = u (remaining_condition X.Ω a) := fun z => by
    obtain ⟨z, rfl⟩ := L.surjective z
    obtain ⟨a, rfl⟩ := P.surjective z
    rw [hP]
    exact ⟨a, (hN a).symm, (val _).trans (congrArg u (L.symm_apply_apply _))⟩
  obtain ⟨φ, hφ⟩ := F.exists_iso_of_compatible_uniformizations F' (L.symm.trans T.symm.toLinearEquiv) (fun z => by
    obtain ⟨a, ha, ha'⟩ := rep z
    rw [ha, ha', ← h.mem_iff]
    exact SetLike.ext_iff.1 hu.ker _) fun γ Q Q' z w fin hQ hQ' hw => by
      obtain ⟨a, ha, ha'⟩ := rep z
      obtain ⟨b, hb, hb'⟩ := rep w
      obtain ⟨σ, hσ⟩ := ThetaArithmetic.T.exists_places_dvd_norm_prod_le e γ.1
      obtain ⟨n, n₀, hn⟩ := isOfFinAddOrder_iff_nsmul_eq_zero.1 fin
      rw [hb']
      refine (hu.is_galois_of_algebraic_alg_closed (g := γ) hσ (hQ'.trans ha') _).2 (h.quadratic_packing_normal_form s
        (σ := ⟨σ, by rintro _ ⟨x, hx, rfl⟩; rw [hσ, γ.2 x hx]⟩) n₀.ne'
        (by rw [map_nsmul, ← ha, ← hQ, ← map_nsmul, hn, map_zero]) ?_)
      rw [← ha, ← hb, ← hQ, ← hw]
      exact cover.action_map hσ Q
  let c' : importedCharts B.X ι := ⟨c.U, c.t, c.isAffineOpen_chart, c.cover, c.one, c.inf, c.mul, c.gen⟩
  have all := (importedCharts.comap2 c' φ).normalized_exponential_chart_compat F.uniformization2 (y := fun z => f (L.symm z))
    (h.embeds.differentiable.continuous.comp L.symm.toLinearMap.continuous_of_finiteDimensional)
    (fun z => h.embeds.ne_zero _) F.dense_range_rational_periods (by
      rintro _ ⟨q, rfl⟩
      rw [importedCharts.has_chart_coordinates_comap_iff, hφ, val]
      exact hu.co _)
  refine ⟨importedCharts.comap2 c' φ, fun a => ?_⟩
  obtain ⟨d, d₀, hd⟩ := h.value a
  have := all (L (remaining_condition X.Ω a))
  rw [L.symm_apply_apply, hd, importedCharts.has_chart_coordinates_comap_iff] at this
  rw [hN, importedCharts.has_chart_coordinates_comap_iff]
  exact (Torsion5.ProjectiveCoordCover.FieldInequalityAt.smul c this).2 ⟨(Units.mk0 d d₀)⁻¹, (inv_smul_smul₀ d₀ _).symm⟩

theorem exists_level_data_of_invariant_form : ThetaUniformizationExistence := by
  rintro K _ A e g F χ E k _ hχ hE k₀ inv N₀ ⟨n, rfl⟩
  have n₀ : n ≠ 0 := right_ne_zero_of_mul N₀
  have r₀ : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 n₀
  obtain ⟨X, ⟨L, L₀, hL⟩, act⟩ := F.exists_period_representation4 hχ hE k₀ inv
  obtain ⟨Y, hYMem, hact, hY⟩ := X.exists_scaled_cover n₀
  have cover : F.IsUniformizedBy Y := ⟨⟨((n : ℝ)⁻¹ : ℝ) • L, by rw [det_smul_of_tower]; simp [L₀, n₀], fun a => by
    rw [hY, hL, hYMem, periodMap_smul, mulVec_smul, smul_mulVec]
    rfl⟩, hact ▸ act⟩
  have M₀ : 16 * (k * n) * (k * n) ≠ 0 := by positivity
  obtain ⟨B, κ, ω, hBasis, split, low⟩ := cover.exists_split_bounded_translates M₀ (dvd_mul_right _ _)
  obtain ⟨m, -, ψ, s, hψ⟩ := ThetaCoverData.exists_bounded_invariant_system M₀ dvd_rfl split hBasis (fun b => (low b).1) fun b σ => (low b).2 σ.1
  obtain ⟨c, hc⟩ := cover.exists_chart_coords_of_algebraic_torsion s fun i => (hψ i).hTorsionAlg
  obtain ⟨ker, exp⟩ := X.kernel_iff_periodLattice (u := fun z => F.exp (L *ᵥ z)) hL
  have up (x : V (Fin g)) : Y.map (n • x) = F.exp (L *ᵥ remaining_condition X.Ω x) := by
    rw [hY, ← Nat.cast_smul_eq_nsmul ℝ, inv_smul_smul₀ r₀, hL]
  have level (x : V (Fin g)) : 16 • n • x = ((16 * n : ℕ) : ℝ) • x := by rw [Nat.cast_smul_eq_nsmul, mul_smul]
  refine ⟨m, ⟨⟨F.chart2, F.parameter, F.exp, X.Ω, L, c, fun l x => ψ l (((16 * n : ℕ) : ℝ) • x), F.dim_eq, F.uniformization2,
    X.siegelProof, L₀, k₀, ker, exp, fun l => ?_, fun l x hx => funext fun y => ?_, fun b => ?_, fun x => ?_⟩⟩⟩
  · obtain ⟨f, hf, val⟩ := (s.isTheta l).1
    refine ⟨fun z => f (((16 * n : ℕ) : ℂ) • z), by fun_prop, fun x => ?_⟩
    simp only [val, hYMem, Prod.smul_fst, complexify_smul, periodMap_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul,
      Complex.ofReal_natCast]
    congr 2
    push_cast
    ring
  · have := congrFun ((s.isTheta l).2 _ ((up x).trans hx)) (((16 * n : ℕ) : ℝ) • y)
    rw [← this, level, translateWitt, translateWitt, smul_add, sym_smul_left2, sym_smul_right2]
    congr 2
    push_cast
    ring
  · obtain ⟨v, hv⟩ := s.exists_theta_translate_coefficients (t := point2 b) fun y hy => by
      obtain ⟨l, hl⟩ := X.integral _ ((hY y).symm.trans hy)
      rw [(inv_smul_eq_iff₀ r₀).1 hl, PiIExponential.torsionPoint_eq_inv_smul, smul_smul, sym_smul_left2, sym_smul_right2, sym_latticePoint2]
      generalize (PiIExponential.up b).1 ⬝ᵥ l.2 - (PiIExponential.up b).2 ⬝ᵥ l.1 = z
      exact ⟨z, by push_cast; field_simp⟩
    refine (Submodule.mem_span_range_iff_exists_fun ℂ).2 ⟨v, funext fun x => ?_⟩
    rw [theta_const_eq_translate X.siegelProof, ← hYMem, hv, Finset.sum_apply]
    rfl
  · have := hc (n • x)
    rwa [up, level] at this

end PeriodLatticeRealization
