/- Reading edition
Turns compatible period matrices and Galois intertwiners into maps between covers, deduces
isomorphism from inverse maps, and bounds graph equations under a positivity hypothesis.
-/

import P.Periods.P.PeriodMatrixPolarizationForms
import P.Periods.P.PackedGraphClosureForLifts
import P.Periods.P.PeriodEquivalenceAndProjectivePresentations

namespace PeriodLatticeRealization

open Transcendence.K Matrix AbelianVarietyGalois

variable {K : ComplexSubfield} [NumberField K] {A B : AbelianVariety3 K} {e : AlgNumbers →+* ℂ} {g q k m m' : ℕ} {F : UniformizationData A e g}
  {F' : UniformizationData B e g} {Y : ThetaEmbeddedCover g q m (CoordinateFamily A (e.comp (algebraMap K AlgNumbers))) (Invariant2 (e '' K))}
  {Y' : ThetaEmbeddedCover g q m' (CoordinateFamily B (e.comp (algebraMap K AlgNumbers))) (Invariant2 (e '' K))}

omit [NumberField K] in
private theorem UniformizationData.IsAdapted5.action_map2 (h : F.IsAdapted5 Y) {σ : AbelianVarietyGalois.Invariant2 (e '' K)} {s : absoluteGaloisGroup K}
    (hs : ∀ z, σ.1 (e z) = e (s.1 z)) (P : GeometricPoint2 A) : Y.action σ (CoordinateFamily.map A e rfl P) = CoordinateFamily.map A e rfl (s • P) := by
  refine CoordinateFamily.ext ((h.2 _ _).trans ?_)
  change CategoryTheory.CategoryStruct.comp _ (CategoryTheory.CategoryStruct.comp (specMap2 e) P.schemeHom) =
    CategoryTheory.CategoryStruct.comp (specMap2 e) (CategoryTheory.CategoryStruct.comp (specMap2 (s.1 : AlgNumbers →+* AlgNumbers)) P.schemeHom)
  simp only [← AlgebraicGeometry.Spec.map_comp_assoc, ← CommRingCat.ofHom_comp]
  rw [show e.comp (s.1 : AlgNumbers →+* AlgNumbers) = (σ.1 : ℂ →+* ℂ).comp e from RingHom.ext fun z => (hs z).symm]

private theorem inv_mulVec_mulVec {N : Matrix (Fin g) (Fin g) ℂ} (hN : N.det ≠ 0) (z : Fin g → ℂ) :
    N⁻¹ *ᵥ N *ᵥ z = z := by
  rw [mulVec_mulVec, nonsing_inv_mul _ hN.isUnit, one_mulVec]

theorem UniformizationData.IsAdapted5.isomorphic_of_equivariant_period_equiv (h : F.IsAdapted5 Y) (h' : F'.IsAdapted5 Y') {U : V (Fin g) ≃ₗ[ℝ] V (Fin g)}
    (u : Y.IsCompatibleLift2 Y' U) (u' : Y'.IsCompatibleLift2 Y U.symm) : Isomorphic2 A B := by
  obtain ⟨N, hN, map⟩ := h.1
  obtain ⟨N', hN', map'⟩ := h'.1
  obtain ⟨P, hP⟩ := Y.cover.siegelProof.exists_differential_equiv_rat
  obtain ⟨P', hP'⟩ := Y'.cover.siegelProof.exists_differential_equiv_rat
  obtain ⟨T, hT⟩ := u.linear
  have hCoverSurj (z) : ∃ a, N *ᵥ remaining_condition Y.cover.Ω a = z := by
    obtain ⟨a, ha⟩ := P.surjective (N⁻¹ *ᵥ z)
    exact ⟨a, by rw [← hP, ha, mulVec_mulVec, mul_nonsing_inv _ hN.isUnit, one_mulVec]⟩
  have value (a) : toLin' (N' * T * N⁻¹) (N *ᵥ remaining_condition Y.cover.Ω a) = N' *ᵥ remaining_condition Y'.cover.Ω (U a) := by
    rw [toLin'_apply, ← mulVec_mulVec, inv_mulVec_mulVec hN, ← mulVec_mulVec, ← hT, LinearEquiv.coe_coe]
  have inj : Function.Injective (toLin' (N' * T * N⁻¹)) := fun z w hz => by
    obtain ⟨a, rfl⟩ := hCoverSurj z
    obtain ⟨b, rfl⟩ := hCoverSurj w
    have := congrArg (N'⁻¹ *ᵥ ·) hz
    simp only [value, inv_mulVec_mulVec hN', ← hP'] at this
    rw [U.injective (P'.injective this)]
  refine galois_descent_of_period_matrices.isomorphic_of_equivariant_period_equiv F F' (.ofInjectiveEndo _ inj) (fun z => ?_) fun s Q Q' z w fin hQ hQ' hw => ?_
  · obtain ⟨a, rfl⟩ := hCoverSurj z
    rw [LinearEquiv.coe_ofInjectiveEndo, value, ← map, ← map']
    exact ⟨fun o => by simpa using u'.kernel _ o, u.kernel a⟩
  · obtain ⟨a, rfl⟩ := hCoverSurj z
    obtain ⟨b, rfl⟩ := hCoverSurj w
    obtain ⟨n, n₀, hn⟩ := isOfFinAddOrder_iff_nsmul_eq_zero.1 fin
    obtain ⟨σ, hσ⟩ := ThetaArithmetic.T.exists_places_dvd_norm_prod_le e s.1
    let τ : AbelianVarietyGalois.Invariant2 (e '' K) := ⟨σ, by rintro _ ⟨x, m, rfl⟩; rw [hσ, s.2 x m]⟩
    rw [LinearEquiv.coe_ofInjectiveEndo, value, ← map'] at hQ' ⊢
    rw [← map] at hQ hw
    rw [← h'.action_map2 (σ := τ) hσ, hQ']
    exact u.action τ n a b n₀.ne' (by rw [map_nsmul, ← hQ, ← map_nsmul, hn, map_zero])
      (by rw [← hQ, h.action_map2 (σ := τ) hσ, hw])

variable {N N' : Matrix (Fin g) (Fin g) ℂ} {T T' : (symplecticIndex g → ℝ) ≃ₗ[ℝ] V (Fin g)} {E E' a : Matrix (symplecticIndex g) (symplecticIndex g) ℤ}
  {U : V (Fin g) →ₗ[ℝ] V (Fin g)}

omit [NumberField K] in
private theorem UniformizationData.IsPeriodNormalization.exists_int_of_map_eq_zero (form : F.IsPeriodNormalization Y.cover.Ω N T E)
    (map : ∀ x, Y.cover.map x = F.exp (N *ᵥ remaining_condition Y.cover.Ω x)) {x : symplecticIndex g → ℝ} (hx : Y.cover.map (T x) = 0) :
    ∃ c : symplecticIndex g → ℤ, x = fun i => (c i : ℝ) := by
  rw [map, form.linear, F.kernel] at hx
  obtain ⟨c, hc⟩ := hx
  exact ⟨c, F.periodLattice4.2.1 (by simpa using hc)⟩

theorem UniformizationData.IsAdapted5.compatible_map_of_intertwiner (h : F.IsAdapted5 Y) (h' : F'.IsAdapted5 Y') (hN : N.det ≠ 0) (hN' : N'.det ≠ 0)
    (map : ∀ x, Y.cover.map x = F.exp (N *ᵥ remaining_condition Y.cover.Ω x))
    (map' : ∀ x, Y'.cover.map x = F'.exp (N' *ᵥ remaining_condition Y'.cover.Ω x)) (form : F.IsPeriodNormalization Y.cover.Ω N T E)
    (hIsForm2 : F'.IsPeriodNormalization Y'.cover.Ω N' T' E') (linear : IntertwinesComplex F.complex F'.complex a)
    (conjugate : ∀ s, IntertwinesGalois (F.law s) (F'.law s) a a) (hU : ∀ x, U (T x) = T' (a.map (↑) *ᵥ x)) :
    Y.IsCompatibleLift2 Y' U := by
  have kernel (v) (hWitness : Y.cover.map v = 0) : Y'.cover.map (U v) = 0 := by
    obtain ⟨x, rfl⟩ := T.surjective v
    obtain ⟨c, rfl⟩ := form.exists_int_of_map_eq_zero map hWitness
    rw [hU, map', hIsForm2.linear, F'.kernel]
    exact ⟨a *ᵥ c, congrArg _ (funext fun i => by simp [mulVec, dotProduct])⟩
  refine ⟨?_, kernel, fun σ n v v' n₀ hWitness hv' => ?_⟩
  · obtain ⟨M, hM⟩ := (intertwiner_iff_period_matrix_map F.periodLattice4 F'.periodLattice4).1 linear
    refine ⟨N'⁻¹ * M * N, fun v => ?_⟩
    obtain ⟨x, rfl⟩ := T.surjective v
    rw [← mulVec_mulVec, ← mulVec_mulVec, form.linear, mulVec_mulVec _ M, hM, ← inv_mulVec_mulVec hN' (remaining_condition _ _), hU,
      hIsForm2.linear, ← mulVec_mulVec _ F'.period]
    congr 2
    funext i
    simp [mulVec, dotProduct]
  obtain ⟨φ, -, hφ⟩ := F.exists_hom_of_complex_intertwiner F' linear
  have point (c : symplecticIndex g → ℚ) : Y.cover.map (T fun i => c i) = CoordinateFamily.map A e rfl (F.torsion c) := by
    rw [map, form.linear, F.map_torsion]
    simp
  have point' (c : symplecticIndex g → ℚ) : Y'.cover.map (U (T fun i => c i)) = CoordinateFamily.map B e rfl (φ (F.torsion c)) := by
    rw [hU, map', hIsForm2.linear, hφ, F'.map_torsion]
    congr 2
    funext i
    simp [mulVec, dotProduct]
  obtain ⟨γ, hγ⟩ := exists_algebraic_aut_lift e σ.1
  let s : absoluteGaloisGroup K := ⟨γ, fun z hz => e.injective ((hγ z).trans (σ.2 _ ⟨z, hz, rfl⟩))⟩
  have hs (z) : σ.1 (e z) = e (s.1 z) := (hγ z).symm
  obtain ⟨x, rfl⟩ := T.surjective v
  rw [← map_nsmul] at hWitness
  obtain ⟨c, hc⟩ := form.exists_int_of_map_eq_zero map hWitness
  lift n to ℕ+ using Nat.pos_of_ne_zero n₀
  obtain rfl : x = fun i => ((c i / n : ℚ) : ℝ) := funext fun i => by
    have := congrFun hc i
    rw [Pi.smul_apply, nsmul_eq_mul] at this
    push_cast
    rw [← this, mul_div_cancel_left₀ _ (Nat.cast_ne_zero.2 n₀)]
  choose c' hc' using fun i => ZMod.intCast_surjective (((F.law s).map (· n) *ᵥ fun i => (c i : ZMod n)) i)
  have law := (F.torsionSmulIff s n c c').2 (funext hc').symm
  rw [point, h.action_map2 hs, law, ← point, ← sub_eq_zero, ← map_sub] at hv'
  have := kernel _ hv'
  rw [map_sub, map_sub, sub_eq_zero] at this
  rw [point', h'.action_map2 hs, (UniformizationData.galois_compat_iff_torsion_action hφ hφ s).1 (conjugate s) n c, law, ← point', this]

omit [NumberField K] in
theorem ThetaEmbeddedCover.IsCompatibleLift2.exists_graph_equations_of_psd_bound (u : Y.IsCompatibleLift2 Y' U) (hN : N.det ≠ 0)
    (map : ∀ x, Y.cover.map x = F.exp (N *ᵥ remaining_condition Y.cover.Ω x)) (form : F.IsPeriodNormalization Y.cover.Ω N T E)
    (hIsForm2 : F'.IsPeriodNormalization Y'.cover.Ω N' T' E') (hE : IsPolarizationForm F.complex E k) (alt : E'ᵀ = -E')
    (hU : ∀ x, U (T x) = T' (a.map (↑) *ᵥ x)) {H : ℕ}
    (small : (F.complexᵀ * (H • E - aᵀ * E' * a).map ((↑) : ℤ → ℝ)).PosSemidef) :
    ∃ G, Y.ValuesConjugate Y' (4 ^ H) (Y.correspondenceGraph Y' U) G := by
  have split : (4 ^ H • E - aᵀ * E' * a).map ((↑) : ℤ → ℝ) =
      ((4 ^ H - H : ℕ) : ℝ) • E.map (↑) + (H • E - aᵀ * E' * a).map (↑) := by
    ext i j
    rw [Nat.cast_sub (Nat.lt_pow_self (by norm_num)).le]
    simp [-nsmul_eq_mul]
    ring
  obtain ⟨Ω, M, S, hOmegaSpec, hM, second⟩ := F.exists_normalized_period_of_polarization (E := 4 ^ H • E - aᵀ * E' * a)
    (by
      rw [transpose_sub, transpose_smul, transpose_mul, transpose_mul, hE.alternating, alt, transpose_transpose]
      simp [Matrix.mul_assoc, sub_eq_add_neg, add_comm])
    (by
      rw [split, Matrix.mul_add, Matrix.mul_smul]
      exact (hE.positive.smul (Nat.cast_pos.2 (Nat.sub_pos_of_lt (Nat.lt_pow_self (by norm_num))))).add_posSemidef small)
  refine u.exists_matches_of_symplectic_scaling (W := S.toLinearMap ∘ₗ T.symm.toLinearMap) (T := M⁻¹ * N) hOmegaSpec (fun v => ?_) (fun v hWitness => ?_)
    fun v w => ?_
  · obtain ⟨x, rfl⟩ := T.surjective v
    rw [← mulVec_mulVec, form.linear, ← second.linear, inv_mulVec_mulVec hM]
    simp
  · obtain ⟨x, rfl⟩ := T.surjective v
    obtain ⟨c, rfl⟩ := form.exists_int_of_map_eq_zero map hWitness
    simpa using second.integral c
  · obtain ⟨x, rfl⟩ := T.surjective v
    obtain ⟨y, rfl⟩ := T.surjective w
    have cast : (4 ^ H • E - aᵀ * E' * a).map ((↑) : ℤ → ℝ) =
        (4 : ℝ) ^ H • E.map (↑) - (a.map (↑))ᵀ * E'.map (↑) * a.map (↑) := by
      ext i j
      simp [mul_apply, -nsmul_eq_mul]
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply]
    rw [hU, hU, hIsForm2.form, second.form, form.form, cast, sub_mulVec, dotProduct_sub, smul_mulVec, dotProduct_smul,
      ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec x (a.map _)ᵀ, vecMul_transpose, smul_eq_mul]
    ring

end PeriodLatticeRealization
