/- Reading edition
Combines Galois actions on points, torsion pairing transport and integral matrix
congruences to construct period representations compatible with an equivariant
polarization.
-/

import P.Periods.C.CyclotomicCompatibilityOfPeriodForms
import P.Periods.T.ThetaCoversAndHeightBoundedValues

namespace PeriodLatticeRealization

open Matrix AbelianVarietyArithmetic ThetaArithmetic ThetaArithmetic.T Torsion5 Transcendence.K Jacobian2 Jacobian2.J Jacobian2.J.GaloisTorsion diagonalEqualizer diagonalEqualizer.stepFiber
open IntegralBilinearForms (standardProductBasis standard_product_basis_mem_lattice hbStep)
open scoped ComplexOrder

variable {g : ℕ} {Ω : Matrix (Fin g) (Fin g) ℂ} {K : ComplexSubfield} {e : AlgNumbers →+* ℂ}

open CategoryTheory in
theorem exists_galois_action [NumberField K] {A : AbelianVariety3 K} {j : V (Fin g) →+ KernelTestBounds A e} (t : ExplicitRepresentation A Ω j) :
    ∃ φ : AbelianVarietyArithmetic.Invariant2 (e '' K) →* Module.End ℤ (KernelTestBounds A e), J.GaloisUniformization Ω j φ ∧
      (∀ σ P, (φ σ P).schemeHom = Hypotheses.specMap2 (σ.1 : ℂ →+* ℂ) ≫ P.schemeHom) ∧ ∀ (σ : RingAut ℂ) (γ : absoluteGaloisGroup K) B,
        (∀ z, σ (e z) = e (γ.1 z)) → ThetaCompatible j φ B σ → TransportsTorsionPairing j γ σ fun a b => B a b := by
  obtain ⟨k₁, m, m0, k₂⟩ := t.ker
  let io := Hypotheses.CoordinateFamily.map A (i := algebraMap K AlgNumbers) e rfl
  have inj : Function.Injective io := Hypotheses.map_injective_of_field A e rfl
  have alg {n : ℕ} (z : n ≠ 0) {y : KernelTestBounds A e} (q : n • y = 0) : ∃ P, io P = y :=
    Hypotheses.exists_geometric_torsion_lift (Hypotheses.torsion_card_of_geometric_torsion geometric_divisibility_and_torsion) rfl z q
  have fx (σ : AbelianVarietyArithmetic.Invariant2 (e '' K)) : ∀ z ∈ K, σ.1 (e z) = e z := fun z k => σ.2 _ ⟨z, k, rfl⟩
  let φ : AbelianVarietyArithmetic.Invariant2 (e '' K) →* Module.End ℤ (KernelTestBounds A e) :=
    { toFun σ := (conjugateMap A (fx σ)).toIntLinearMap
      map_one' := LinearMap.ext fun P => Hypotheses.CoordinateFamily.ext (by
        change Hypotheses.specMap2 (RingHom.id ℂ) ≫ P.schemeHom = _
        simp [Hypotheses.specMap2])
      map_mul' σ τ := LinearMap.ext fun P => Hypotheses.CoordinateFamily.ext (by
        change Hypotheses.specMap2 ((σ.1 : ℂ →+* ℂ).comp (τ.1 : ℂ →+* ℂ)) ≫ P.schemeHom =
          Hypotheses.specMap2 (σ.1 : ℂ →+* ℂ) ≫ Hypotheses.specMap2 (τ.1 : ℂ →+* ℂ) ≫ P.schemeHom
        simp [Hypotheses.specMap2]) }
  have hGaloisAct (σ : AbelianVarietyArithmetic.Invariant2 (e '' K)) (ν : absoluteGaloisGroup K) (q : ∀ z, σ.1 (e z) = e (ν.1 z)) (P) :
      φ σ (io P) = io (ν • P) := Hypotheses.CoordinateFamily.ext (by
    change Hypotheses.specMap2 (σ.1 : ℂ →+* ℂ) ≫ Hypotheses.specMap2 e ≫ _ =
      Hypotheses.specMap2 e ≫ Hypotheses.specMap2 (ν.1 : AlgNumbers →+* AlgNumbers) ≫ _
    rw [← Category.assoc, ← Category.assoc, Hypotheses.PointMorphisms.specMap_comp, Hypotheses.PointMorphisms.specMap_comp]
    congr 2
    exact RingHom.ext q)
  have ga : J.GaloisUniformization Ω j φ := ⟨t.sg, ⟨k₁, m, m0, k₂⟩,
    fun σ a => t.jet_block_map_eq_top _, fun n y z q => by
      obtain ⟨P, rfl⟩ := alg z q
      obtain ⟨S, hS⟩ := Hypotheses.exists_finite_support_of_point P
      refine ⟨S, fun σ k => ?_⟩
      obtain ⟨ν, hν⟩ := exists_restriction_to_algebraic e (fx σ)
      rw [hGaloisAct σ ν hν, hS ν fun z w => e.injective ((hν z).symm.trans (k z w))],
    fun σ => t.conjugate_compatible (fx σ)⟩
  refine ⟨φ, ga, fun _ _ => rfl, fun σ γ B hσ h => ?_⟩
  have hFixesImage : ∀ z ∈ K, σ (e z) = e z := fun z hz => by rw [hσ, γ.2 z hz]
  exact
    fun n P Q a b a' b' n0 hP hQ ha hb ha' hb' => h n a b a' b' n0
      (by rw [map_nsmul, ← ha, ← map_nsmul, hP, map_zero]) (by rw [map_nsmul, ← hb, ← map_nsmul, hQ, map_zero])
      ⟨GaloisTorsion.smul_up_eq_self hFixesImage, by rw [← ha, ← ha']; exact hGaloisAct _ γ hσ P⟩ ⟨GaloisTorsion.smul_up_eq_self hFixesImage, by rw [← hb, ← hb']; exact hGaloisAct _ γ hσ Q⟩

theorem eq_sixteen_smul_of_congruences {κ : Type} [Fintype κ] [DecidableEq κ] {r : Matrix κ κ ProfiniteIntegers2} {c : ProfiniteIntegers2} {E D : Matrix κ κ ℤ}
    (hr : IsUnit r) (inv : ScalesPolarization r c E E) (h : ∀ n : ℕ+, ∃ R : Matrix κ κ ℤ, R.map (↑) = r.map (· n) ∧
      ∀ i k, (16 * n : ℤ) ∣ (Rᵀ * D * R) i k - 16 * ((c n).val * E i k)) : D = 16 • E := by
  refine ProfiniteIntegers2.map_injective12 (((isUnit_transpose _).2 hr).mul_left_cancel (hr.mul_right_cancel ?_))
  rw [show (16 • E).map ((↑) : ℤ → ProfiniteIntegers2) = 16 • E.map (↑) from map_nsmul (Int.castRingHom _).mapMatrix 16 E,
    Matrix.mul_smul, Matrix.smul_mul, inv]
  ext a b n
  obtain ⟨R, hR, h⟩ := h n
  have u := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ n).2 ((dvd_mul_left _ _).trans (h a b))
  replace hR (a b) : r a b n = R a b := (congrFun₂ hR a b).symm
  simpa [mul_apply, hR] using u.symm

theorem exists_galois_lift_preserving_pairing {A : AbelianVarietyGalois.AbelianVariety3 K} {F : UniformizationData A e g} {χ E} (hχ : IsCyclotomicCharacter χ)
    (inv : ∀ s, ScalesPolarization (F.law s) (χ s) E E) {j : V (Fin g) →+ KernelTestBounds (model5 A) e} {φ} (ga : J.GaloisUniformization Ω j φ)
    (key : ∀ (σ : RingAut ℂ) (γ : absoluteGaloisGroup K) B, (∀ z, σ (e z) = e (γ.1 z)) → ThetaCompatible j φ B σ →
      TransportsTorsionPairing j γ σ fun a b => B a b) {T : (symplecticIndex g → ℝ) →ₗ[ℝ] V (Fin g)} (jet_block_map_eq_top : Function.Surjective T)
    (hjExp : ∀ x, j (T x) = F.exp (F.period *ᵥ fun i => (x i : ℂ))) (zero : ∀ m : symplecticIndex g → ℤ, j (T fun i => m i) = 0)
    (hsym : ∀ x y, sym (T x) (T y) = x ⬝ᵥ E.map (↑) *ᵥ y) (σ : AbelianVarietyArithmetic.Invariant2 (e '' K)) :
    ∃ G, IsHolomorphicAtIdentity Ω 1 G ∧ (∀ l, j l = 0 → translateWitt 1 (16 • l) G = G) ∧ ∀ n : ℕ, n ≠ 0 →
      ∃ (U : V (Fin g) →ₗ[ℝ] V (Fin g)) (d : ℂ), ∀ a, j (n • a) = 0 → φ σ (j a) = j (U a) ∧
        σ.1 (thetaChar Ω (4 • a)) = d * G (4 • U a) ∧
          ∀ b, j (n • b) = 0 → σ.1 (ex (16 * sym a b)) = ex (16 * sym (U a) (U b)) := by
  have hFixesImage : ∀ z ∈ K, σ.1 (e z) = e z := fun z hz => σ.2 _ ⟨z, hz, rfl⟩
  obtain ⟨s, hσ⟩ := exists_restriction_to_algebraic e hFixesImage
  obtain ⟨B, G, int, hBGSpec, law⟩ := GaloisTorsion.conj ga hFixesImage
  have pair := key σ.1 s B hσ (GaloisTorsion.pairing_consistent_of_linear_lift hFixesImage int fun n n0 => (law n n0).imp fun U ⟨_, h⟩ a o => ⟨(h a o).1, (h a o).2.2⟩)
  choose D hD using fun a b => int _ (zero (Pi.single a 1)) _ (zero (Pi.single b 1))
  replace hD (x y) : B (T x) (T y) = x ⬝ᵥ (of D).map (↑) *ᵥ y := by
    rw [← toBilin'_apply', show (of D).map _ = LinearMap.BilinForm.toMatrix' (B.comp T T) from ?_, toBilin'_toMatrix']
    · rfl
    ext a b
    have u (a : symplecticIndex g) : (fun i => ((Pi.single a 1 : _ → ℤ) i : ℝ)) = Pi.single a 1 :=
      funext fun i => by simp [Pi.single_apply]
    simp [← hD, u]
  have hOfD : of D = 16 • E := eq_sixteen_smul_of_congruences ((Group.isUnit _).map F.law) (inv ⟨s.1, s.2⟩) fun n =>
    (pairing_transport_matrix_congruence (s := ⟨s.1, s.2⟩) hχ hσ hjExp hsym hD pair n).imp fun _ h => h.2
  have eq (a b) : B a b = 16 * sym a b := by
    obtain ⟨x, rfl⟩ := jet_block_map_eq_top a
    obtain ⟨y, rfl⟩ := jet_block_map_eq_top b
    rw [hD, hsym, hOfD, show (16 • E).map ((↑) : ℤ → ℝ) = (16 : ℝ) • E.map (↑) from
      ext fun a b => Int.cast_mul 16 (E a b), smul_mulVec, dotProduct_smul, smul_eq_mul]
  refine ⟨G, (hBGSpec eq).1, (hBGSpec eq).2, fun n n0 => (law n n0).imp fun U => .imp fun d h a o =>
    ⟨(h a o).1.2, (h a o).2.1, fun b q => ((h a o).2.2 b q).trans ?_⟩⟩
  rw [eq, Complex.ofReal_mul, Complex.ofReal_ofNat]

theorem UniformizationData.exists_period_representation4 [NumberField K] {A : AbelianVarietyGalois.AbelianVariety3 K} (F : UniformizationData A e g) {χ E k}
    (hχ : IsCyclotomicCharacter χ) (hE : IsPolarizationForm F.complex E k) (k₀ : k ≠ 0)
    (inv : ∀ s, ScalesPolarization (F.law s) (χ s) E E) : ∃ X : ThetaCoverData g k _ _, F.IsUniformizedBy X := by
  obtain ⟨Ω, N, C, hOmegaPos, hN, hP, hC⟩ := exists_polarized_period_normal_form F.periodLattice4 hE.alternating hE.positive
  have det := hE.positive.det_pos.ne'
  have cast (X : Matrix (symplecticIndex g) (symplecticIndex g) ℤ) (R : Type) [CommRing R] : (X.map ((↑) : ℤ → R)).det = X.det :=
    ((Int.castRingHom R).map_det X).symm
  rw [det_mul, cast, mul_ne_zero_iff, Int.cast_ne_zero] at det
  have hDetNe : C.det ≠ 0 := fun z => det.2 (by rw [← hC, det_mul, z, mul_zero])
  obtain ⟨P, hper⟩ := hOmegaPos.exists_differential_equiv_rat
  let T : (symplecticIndex g → ℝ) →ₗ[ℝ] V (Fin g) :=
    (LinearEquiv.sumArrowLequivProdArrow _ _ ℝ ℝ).toLinearMap ∘ₗ (C.map (↑)).mulVecLin
  have hT (x) : N *ᵥ remaining_condition Ω (T x) = F.period *ᵥ fun i => (x i : ℂ) := by
    rw [← hP, ← mulVec_mulVec, ← mulVec_mulVec, fromCols_mulVec, one_mulVec, remaining_condition]
    congr 3 <;> exact funext fun i => by simp [T, hcLe2, mulVec, dotProduct]
  have hTEq (m : symplecticIndex g → ℤ) : T (fun i => m i) = localShiftPoint ((C *ᵥ m) ∘ Sum.inl, (C *ᵥ m) ∘ Sum.inr) := by
    ext <;> simp [T, localShiftPoint, mulVec, dotProduct]
  have inj : Function.Injective N.mulVec := mulVec_injective_iff_isUnit.2 ((isUnit_iff_isUnit_det N).2 hN.isUnit)
  let j : V (Fin g) →+ KernelTestBounds (model5 A) e := (F.exp.comp N.mulVecLin.toAddMonoidHom).comp P.toLinearEquiv.toAddMonoidHom
  have hj (a) : j a = F.exp (N *ᵥ remaining_condition Ω a) := by rw [← hper]; rfl
  have hjExp (x) : j (T x) = F.exp (F.period *ᵥ fun i => (x i : ℂ)) := by rw [hj, hT]
  have zero (m : symplecticIndex g → ℤ) : j (T fun i => m i) = 0 := (hjExp _).trans ((F.kernel _).2 ⟨m, by simp⟩)
  have t : ExplicitRepresentation (model5 A) Ω j := ⟨F.dim_eq, hOmegaPos, ⟨fun a z => by
      obtain ⟨m, hm⟩ := (F.kernel _).1 ((hj a).symm.trans z)
      exact mem_lattice_iff_eq_integral_shift.2 ⟨_, (P.injective (by rw [hper]; exact inj (by rw [hT, hm]; simp))).trans (hTEq m)⟩,
    C.det.natAbs, Int.natAbs_ne_zero.2 hDetNe, fun l hl => by
      obtain ⟨l, rfl⟩ := mem_lattice_iff_eq_integral_shift.1 hl
      have := zero (C.adjugate *ᵥ Sum.elim l.1 l.2)
      rw [hTEq, mulVec_mulVec, mul_adjugate, smul_mulVec, one_mulVec, show localShiftPoint _ = C.det • localShiftPoint l by
        ext <;> simp [localShiftPoint], map_zsmul] at this
      rwa [map_nsmul, natAbs_nsmul_eq_zero]⟩, _, F.parameter, F.exp, N,
    ⟨F.uniformization2.1, F.uniformization2.2, F.uniformization2.3, F.uniformization2.4⟩, hN, hj⟩
  have hsym (x y) : sym (T x) (T y) = x ⬝ᵥ E.map (↑) *ᵥ y := by
    have : E.map ((↑) : ℤ → ℝ) = (C.map (↑))ᵀ * -J (Fin g) ℝ * C.map (↑) := by
      rw [← hC, ← map_J _ (Int.castRingHom ℝ)]
      ext
      simp only [mul_apply, map_apply, transpose_apply, Matrix.neg_apply, Int.cast_sum, Int.cast_mul, Int.cast_neg,
        eq_intCast]
    rw [this, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose, neg_mulVec, J, fromBlocks_mulVec]
    simp [T, sym, dotProduct, neg_mulVec, sub_eq_add_neg, add_comm]
  have jet_block_map_eq_top : Function.Surjective T := (LinearEquiv.sumArrowLequivProdArrow _ _ ℝ ℝ).surjective.comp (mulVec_surjective_iff_isUnit.2
    ((isUnit_iff_isUnit_det _).2 ((cast C ℝ).trans_ne (Int.cast_ne_zero.2 hDetNe)).isUnit))
  obtain ⟨φ, ga, mor, key⟩ := exists_galois_action t
  have exp (l) : j (k • localShiftPoint l) = 0 := by
    obtain ⟨E', hExponent⟩ := hE.exponent
    have q : C * (E' * (Cᵀ * -J (Fin g) ℤ)) = k • 1 := (isRegular_of_isLeftRegular_det
      (IsRegular.of_ne_zero hDetNe).left).right (by
        beta_reduce
        rw [Matrix.mul_assoc, Matrix.mul_assoc, hC, hExponent, Matrix.mul_smul, Matrix.smul_mul, mul_one, one_mul])
    have := zero ((E' * (Cᵀ * -J (Fin g) ℤ)) *ᵥ Sum.elim l.1 l.2)
    rwa [hTEq, mulVec_mulVec, q, smul_mulVec, one_mulVec, show localShiftPoint _ = k • localShiftPoint l by ext <;> simp [localShiftPoint]] at this
  have hFinalAux := exists_galois_lift_preserving_pairing hχ inv ga key jet_block_map_eq_top hjExp zero hsym
  clear_value j
  exact ⟨⟨Ω, j, φ, hOmegaPos, k₀, t.jet_block_map_eq_top, fun a z => mem_lattice_iff_eq_integral_shift.1 (t.ker.1 z), exp, hFinalAux⟩, ⟨N, hN, hj⟩, mor⟩

end PeriodLatticeRealization
