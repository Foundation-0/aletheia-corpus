/- Reading edition
Shows that fixing eight-torsion and the exponential value at 1/8 yields compatible linear
transport of torsion, theta values and exponential pairings over a number field.
-/

import P.AdditionalResults.A.AbelianVarietyTorsionTheorem
import P.AdditionalResults.R.RationalLatticeLiftsAndThetaInvariance
import P.AdditionalResults.F.FiniteSupportOfGeometricPoints
import P.AdditionalResults.E.ExistenceOfComplexUniformization
import P.AdditionalResults.B.BilinearCongruenceAndSymplecticAction

open AbelianVarietyArithmetic Hypotheses ThetaArithmetic.T Transcendence.K Torsion5 Jacobian2 Matrix Module
noncomputable section
namespace diagonalEqualizer.stepFiber

variable {K M : ComplexSubfield} {A B C : AbelianVariety3 K} {e : AlgNumbers →+* ℂ} {ε : ℚ → AlgNumbers} {g : ℕ} {X : Ab M e ε (Fin g)}
  {π : RatCharSpace (Fin g) →+ Hypotheses.GeometricPoint2 A}

variable (ε A) in
def FixingAutomorphisms (γ : absoluteGaloisGroup K) : Prop := (∀ P : Hypotheses.GeometricPoint2 A, 8 • P = 0 → γ • P = P) ∧ γ.1 (ε (1 / 8)) = ε (1 / 8)

variable (X π) in
def HasThetaTransport (γ : absoluteGaloisGroup K) : Prop := ∃ F, IsHolomorphicAtIdentity X.Ω 1 F ∧ (∀ l, π l = 0 → translateWitt 1 (withTensor (16 • l)) F = F) ∧
  ∀ N : ℕ, N ≠ 0 → ∃ (U : RatCharSpace (Fin g) →ₗ[ℚ] RatCharSpace (Fin g)) (d : ℂ), ∀ a, π (N • a) = 0 →
    γ • π a = π (U a) ∧ e (γ.1 (X.θ a)) = d * F (withTensor (U a)) ∧
      ∀ b, π (N • b) = 0 → γ.1 (ε (hyPolar a b)) = ε (hyPolar (U a) (U b))

open CategoryTheory in
theorem TorsionUniformization.theta_transport_of_fixes_level_eight [NumberField K] (h : TorsionUniformization A X π) {γ : absoluteGaloisGroup K} (f : FixingAutomorphisms A ε γ) : HasThetaTransport X π γ := by
  obtain ⟨j, t, hπ⟩ := h.hAnalytic2
  obtain ⟨k₁, m, m0, k₂⟩ := t.ker
  let io := Hypotheses.CoordinateFamily.map A (i := algebraMap K AlgNumbers) e rfl
  replace hπ : ∀ a, io (π a) = j (withTensor a) := hπ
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
  have ga : J.GaloisUniformization X.Ω j φ := ⟨t.sg, ⟨k₁, m, m0, k₂⟩,
    fun σ a => t.jet_block_map_eq_top _, fun n y z q => by
      obtain ⟨P, rfl⟩ := alg z q
      obtain ⟨S, hS⟩ := Hypotheses.exists_finite_support_of_point P
      refine ⟨S, fun σ k => ?_⟩
      obtain ⟨ν, hν⟩ := exists_restriction_to_algebraic e (fx σ)
      rw [hGaloisAct σ ν hν, hS ν fun z w => e.injective ((hν z).symm.trans (k z w))],
    fun σ => t.conjugate_compatible (fx σ)⟩
  obtain ⟨σ, hσ⟩ := extend_field_aut_to_complex e γ.1
  have hSigmaFix : ∀ z ∈ K, σ (e z) = e z := fun z hz => by rw [hσ, γ.2 z hz]
  have pr := symplectic_consistency_of_fix_eight ga ⟨σ, J.GaloisTorsion.smul_up_eq_self hSigmaFix⟩ (fun a ha => by
    rw [map_nsmul] at ha
    obtain ⟨P, hP⟩ := alg (by decide) ha
    rw [← hP, hGaloisAct _ γ hσ, f.1 P (inj (by rw [map_nsmul, hP, ha, map_zero]))]) (by
    have : Complex.I = e (ε (1 / 8)) ^ 4 := by
      rw [X.hFinMod.ex, ex, ← Complex.exp_nat_mul, ← Complex.exp_pi_div_two_mul_I]
      congr 1
      push_cast
      rw [Complex.exp_pi_div_two_mul_I]
      ring
    change σ _ = _
    rw [this, map_pow, hσ, f.2])
  obtain ⟨B, F, a1, a2, a3⟩ := J.GaloisTorsion.conj ga hSigmaFix
  obtain rfl := J.GaloisTorsion.consistent_pairing_unique ga hSigmaFix (J.GaloisTorsion.pairing_consistent_of_linear_lift hSigmaFix a1 fun n n0 => let ⟨U, _, k⟩ := a3 n n0
    ⟨U, fun a ha => ⟨(k a ha).1, (k a ha).2.2⟩⟩) pr
  obtain ⟨f1, f2⟩ := a2 fun _ _ => rfl
  refine ⟨F, f1, fun l hl => ?_, fun N hNTors => ?_⟩
  · rw [to_real_nsmul, Nat.cast_smul_eq_nsmul]
    exact f2 _ ((hπ l).symm.trans (by rw [hl, map_zero]))
  obtain ⟨U, d, hU⟩ := a3 (N * 4) (by positivity)
  have four : ∀ x : V (Fin g), 4 • (4 : ℝ)⁻¹ • x = x := fun x => by module
  have l1 : ∀ a, π (N • a) = 0 → j ((N * 4) • (4 : ℝ)⁻¹ • withTensor a) = 0 := fun a ha => by
    rw [mul_smul, four, ← Nat.cast_smul_eq_nsmul ℝ, ← to_real_nsmul, ← hπ, ha, map_zero]
  have hTorsMul : ∀ a, j (N • a) = 0 → j ((N * 4) • a) = 0 := fun a ha => by
    rw [mul_smul, smul_comm, map_nsmul, ha, smul_zero]
  obtain ⟨U₁, v₁, -⟩ := exists_rational_lattice_map (U := m • U) fun l hl => by
    obtain ⟨_, q⟩ := (hU (m • l) (hTorsMul _ (by rw [map_nsmul, k₂ l hl, smul_zero]))).1
    rw [k₂ l hl, map_zero, map_nsmul] at q
    exact k₁ q.symm
  have v : ∀ a, withTensor (((m : ℚ)⁻¹ • U₁) a) = U (withTensor a) := fun a => by
    rw [LinearMap.smul_apply, with_tensor_rat_smul, v₁, LinearMap.smul_apply, ← Nat.cast_smul_eq_nsmul ℝ,
      Rat.cast_inv, Rat.cast_natCast, inv_smul_smul₀ (Nat.cast_ne_zero.2 m0)]
  have c0 : X.c ≠ 0 := fun c => X.hFinMod.sg.thetaChar_ne_zero
    (X.hFinMod.sg.holomorphic.continuous2.ext_on dense_isRat continuous_const fun x hx => by
      obtain ⟨a, rfl⟩ := RationalLattice.exists_rational_preimage hx
      exact (X.hFinMod.exceptionRateNNReal a).trans (by rw [c, zero_mul]; rfl))
  refine ⟨(m : ℚ)⁻¹ • U₁, (σ X.c)⁻¹ * d, fun a ha => ⟨inj ?_, ?_, fun b hb => e.injective ?_⟩⟩
  · obtain ⟨_, q⟩ := (hU (withTensor a) (hTorsMul _ (by
      rw [← Nat.cast_smul_eq_nsmul ℝ, ← to_real_nsmul, ← hπ, ha, map_zero]))).1
    rw [hπ, v, ← q, ← hπ]
    exact (hGaloisAct _ γ hσ _).symm
  · have := (hU _ (l1 a ha)).2.1
    rw [← map_nsmul, four, X.hFinMod.exceptionRateNNReal, map_mul, hσ] at this
    rw [v, mul_assoc, ← this, inv_mul_cancel_left₀ ((map_ne_zero σ).2 c0)]
  · have := (hU _ (l1 a ha)).2.2 _ (l1 b hb)
    simp only [IntegralBilinearForms.hbStep, LinearMap.mk₂_apply] at this
    simp only [map_smul, PiIExponential.sym_smul_left, PiIExponential.sym_smul_right] at this
    rw [← hσ, X.hFinMod.ex, X.hFinMod.ex, ← Complex.ofReal_ratCast, ← Complex.ofReal_ratCast, ← sym_to_real,
      ← sym_to_real, v, v]
    convert this using 3 <;> push_cast <;> ring

end diagonalEqualizer.stepFiber

end
