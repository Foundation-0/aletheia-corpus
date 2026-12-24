/- Reading edition
Constructs a theta model whose compatible torsion actions simultaneously realize the
Galois action through every linear map in the given family.
-/

import P.AdditionalResults.A.AbstractThetaCharacterAndTorsionPhase
import P.AdditionalResults.I.IntegralSymplecticDualityCriterion
import P.AdditionalResults.R.RationalProjectionsOfComplexStructures
import P.AdditionalResults.B.BlockDecompositionOfPeriodSpaces
import P.AdditionalResults.P.ProductPullbackOfPeriodMaps
import P.AdditionalResults.G.GaloisLiftingForUniformizationFamilies

open AbelianVarietyArithmetic Hypotheses ThetaArithmetic.T Transcendence.K Torsion5 Jacobian2 Matrix Module
noncomputable section
namespace diagonalEqualizer.stepFiber

variable {K M L : ComplexSubfield} [NumberField K] [NumberField M] [NumberField L] {A : AbelianVariety3 K} {e : AlgNumbers →+* ℂ}
  {ε : ℚ → AlgNumbers} {g l : ℕ} {X : Ab M e ε (Fin g)} {π : RatCharSpace (Fin g) →+ Hypotheses.GeometricPoint2 A} {n ι : Type} [Fintype n]
  [DecidableEq n] [Fintype ι] {W : Matrix n n ℂ} {φ : ι → RatCharSpace n →ₗ[ℚ] RatCharSpace (Fin g)}

theorem IsLevelStructure.extendedGroupLaw (z : IsLevelStructure X π W φ l) :
    ∃ c θ, ArithmeticThetaValues e W c ε θ ∧ ∀ γ : absoluteGaloisGroup K, HasCompatibleGaloisLift ε π φ γ → ∀ N : ℕ, N ≠ 0 → ∃ U, ThetaArithmetic.IsCompatibleTorsionAction ε θ γ.1 N U ∧
      ∀ a, N • a ∈ Torsion5.intLattice _ → ∀ i, γ • π (φ i a) = π (φ i (U a)) := by
  classical
  have h := z.exists_model_with_given_periods
  have s := z.sg
  have iso := z.iso
  obtain ⟨d₀, G, y2⟩ : ∃ (d : ℂ) (G : RatCharSpace n → AlgNumbers), ∀ a, thetaChar W (withTensor a) = d * e (G a) :=
    let ⟨_, _, d, _, _, k⟩ := iso.left_common_of_level_four_rigidity s X.hFinMod
    ⟨d, _, k⟩
  obtain ⟨β, hβ⟩ := exists_nonzero_half_translate ⟨s, X.hFinMod.ex, y2⟩ 0
  have hBeta := LatticeResidues.nsmul_torsion_rep_mem two_ne_zero β
  generalize hpq2 β = b at hBeta hβ
  have hGbNe : G b ≠ 0 := fun z => hβ (by simp [algebraicThetaTranslate, z])
  obtain ⟨c, θ, hFinMod, hThetaOne⟩ : ∃ c θ, ArithmeticThetaValues e W c ε θ ∧ θ b = 1 := ⟨d₀ * e (G b), fun a => G a / G b,
    ⟨s, X.hFinMod.ex, fun a => by rw [y2, mul_assoc, ← map_mul, mul_div_cancel₀ _ hGbNe]⟩, div_self hGbNe⟩
  have c0 := left_ne_zero_of_mul (exists_nonzero_half_translate hFinMod 0).choose_spec
  have t' : AbstractTheta 2 ε θ := AbstractTheta.transfer5 e.injective (RingHom.id _) c0 (by
    convert complex_theta_system s two_ne_zero using 2
    exacts [hFinMod.ex _, (hFinMod.exceptionRateNNReal _).symm])
  obtain ⟨R, r₁, r₂⟩ := exists_product_pullback_maps iso s X.hFinMod.sg
  refine ⟨c, θ, hFinMod, fun γ ⟨f, k, hK6, hk⟩ N hN => ?_⟩
  have : Countable AlgNumbers := Cardinal.mk_le_aleph0_iff.1 (by
    have : Algebra.IsAlgebraic ℚ AlgNumbers := AlgebraicClosure.isAlgebraic ℚ
    exact (Algebra.IsAlgebraic.cardinalMk_le_max ℚ AlgNumbers).trans (by simp))
  obtain ⟨σ, hσ⟩ := Transcendence.K.exists_complex_aut_of_embeddings e (e.comp (γ.1 : AlgNumbers →+* AlgNumbers))
  replace hσ : ∀ x, σ (e x) = e (γ.1 x) := hσ
  obtain ⟨F, f₁, f₂, f₃⟩ := h.theta_transport_of_fixes_level_eight f
  have hIsoNe := iso.ne
  obtain ⟨J, hJ⟩ : ∃ J, J = 16 * l * N := ⟨_, rfl⟩
  obtain ⟨U, d, hU⟩ := f₃ (k * (l * J)) (by rw [hJ]; positivity)
  obtain ⟨U', pu, fx⟩ := hk _ U (dvd_mul_right _ _) fun a m => ⟨(hU a m).1, (hU a m).2.2⟩
  have lv : ∀ a, J • a ∈ Torsion5.intLattice _ → ∀ i, π ((k * (l * J)) • φ i a) = 0 := fun a m i => by
    rw [mul_smul, map_nsmul, mul_smul, ← map_nsmul (φ i),
      show π (l • φ i _) = 0 from z.up _ m i, smul_zero]
  have ul : ∀ a ∈ Torsion5.intLattice _, U' a ∈ Torsion5.intLattice _ := fun a m => by simpa using add_mem (fx a (nsmul_mem m 8)) m
  have hTrace := character_sum_eq_product t' (Finset.univ : Finset ι)
  have sg : ∀ a, J • a ∈ Torsion5.intLattice _ → ∀ a', J • a' ∈ Torsion5.intLattice _ → γ.1 (ε (hyPolar a a')) = ε (hyPolar (U' a) (U' a')) :=
    fun a m a' m' => by
      rw [← iso.sum, ← iso.sum (U' a), hTrace, hTrace, map_prod]
      exact Finset.prod_congr rfl fun i _ => by
        rw [pu, pu, (hU _ (lv a m i)).2.2 _ (lv a' m' i)]
  obtain ⟨V', hV⟩ := exists_continuous_real_extension U'
  have m0 : 16 * l ≠ 0 := by positivity
  have := NeZero.mk m0
  have hLattice : ∀ x, ∃ a ∈ Torsion5.intLattice n, withTensor a = localShiftPoint x := fun x =>
    (RationalLattice.exists_rational_preimage (PiIExponential.isRat_latticePoint x)).imp fun a k => ⟨RationalLattice.mem_lattice_iff_eq_shift_point.2 ⟨x, k⟩, k⟩
  have hDvdJ : 16 * l ∣ J := hJ ▸ dvd_mul_right _ _
  obtain ⟨d', hd⟩ := ThetaConjugation.exists_scalar_map_thetaChar_eq (σ := σ) (m := 16 * l) s s ⟨8 * l, by ring⟩ (r₂ _ X.hFinMod.sg.holomorphic).1
    (r₂ F f₁).1 (by
      obtain ⟨β, k⟩ := exists_nonzero_half_translate X.hFinMod 0
      obtain ⟨a, ha⟩ := z.jet_block_map_eq_top fun _ => hpq2 β
      refine Function.ne_iff.2 ⟨withTensor a, Finset.prod_ne_zero_iff.2 fun i _ => ?_⟩
      rw [r₁, ha, X.hFinMod.exceptionRateNNReal]
      intro o
      refine k ?_
      rw [algebraicThetaTranslate, map_mul, mul_left_comm, zero_add, o, mul_zero])
    (fun x => by
      obtain ⟨a, m, q⟩ := hLattice x
      rw [← q, ← withTensor_nsmul]
      refine (r₂ _ X.hFinMod.sg.holomorphic).2 _ fun i => ?_
      obtain ⟨y, p⟩ := RationalLattice.mem_lattice_iff_eq_shift_point.1 (nsmul_mem (iso.den i a m) 8)
      rw [map_nsmul, show 16 * l = 2 * (8 * l) by ring, mul_smul, withTensor_nsmul, mul_smul, p]
      exact theta_invariant_double_lattice X.hFinMod.sg y)
    (fun x => by
      obtain ⟨a, m, q⟩ := hLattice x
      rw [← q, ← withTensor_nsmul]
      refine (r₂ F f₁).2 _ fun i => ?_
      rw [map_nsmul, mul_smul]
      exact f₂ _ (z.up a m i))
    V'.toLinearMap (((Torsion5.intLattice _).comap (nsmulAddMonoidHom J)).map rationalEmbedding.toAddMonoidHom)
    (c := ∏ _i : ι, σ X.c * d)
    (fun x => by
      obtain ⟨a, m, q⟩ := hLattice x
      obtain ⟨a, rfl⟩ := exists_nsmul_preimage two_ne_zero a
      obtain ⟨y, p⟩ := RationalLattice.mem_lattice_iff_eq_shift_point.1 (fx a (LatticeResidues.up (by decide) m))
      refine ⟨y, ?_⟩
      rw [PiIExponential.latticePoint_add, PiIExponential.latticePoint_zsmul, ← p, ← q, Int.cast_ofNat, ← Nat.cast_ofNat (R := ℝ), ← withTensor_nsmul,
        ← withTensor_add, smul_sub, add_sub_cancel, ← map_nsmul]
      exact hV _)
    (fun x x' p => by
      obtain ⟨a, m, q⟩ := hLattice x
      obtain ⟨a', m', q'⟩ := hLattice x'
      obtain ⟨a, rfl⟩ := exists_nsmul_preimage m0 a
      rw [← q, ← q', ← withTensor_nsmul] at p
      obtain rfl : U' a = a' := nsmul_right_injective m0
        ((map_nsmul U' _ _).symm.trans (RationalLattice.rational_to_real_injective ((hV _).symm.trans p)))
      obtain ⟨y, o⟩ := RationalLattice.mem_lattice_iff_eq_shift_point.1 (mem_intLattice_of_integral_pairings (a := a) fun w n => by
        obtain ⟨j, hj⟩ := LatticeResidues.symplectic_pairing_integral m' (ul w n)
        have u := congrArg (fun t => t * t) (sg a (LatticeResidues.up hDvdJ m) w (nsmul_mem n _))
        beta_reduce at u
        rw [← map_mul, ← t'.add, ← t'.add, hj, ← two_mul (j : ℚ), TwistedTheta.char_two_mul_int t', map_eq_one_iff _
          γ.1.injective] at u
        obtain ⟨i, hi⟩ := exists_int_of_ex_two_mul (r := (hyPolar a w : ℚ)) (by
          rw [← map_one e, ← u, hFinMod.ex]
          push_cast
          rw [two_mul])
        exact ⟨i, by exact_mod_cast hi⟩)
      exact ⟨y, by rw [← q, withTensor_nsmul, o]⟩)
    (by
      rintro _ ⟨a, m, rfl⟩
      change σ (∏ i, thetaChar X.Ω (R i (withTensor a))) = _ * ∏ i, F (R i (V' (withTensor a)))
      rw [hV, map_prod, ← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl fun i _ => by
        rw [r₁, r₁, X.hFinMod.exceptionRateNNReal, map_mul, hσ, (hU _ (lv a m i)).2.1, pu, mul_assoc])
    (by
      rintro _ ⟨a, m, rfl⟩ _ ⟨a', m', rfl⟩
      change σ (ex (sym (withTensor a) (withTensor a'))) = ex (sym (V' (withTensor a)) (V' (withTensor a')))
      rw [hV, hV, sym_withTensor, sym_withTensor, Complex.ofReal_ratCast, Complex.ofReal_ratCast, ← hFinMod.ex, ← hFinMod.ex,
        hσ, sg a m a' m'])
    (fun x => (hLattice x).imp fun a k => ⟨nsmul_mem k.1 J, k.2⟩)
    fun β => ⟨hpq2 β, LatticeResidues.up hDvdJ (LatticeResidues.nsmul_torsion_rep_mem m0 β), withTensor_ratTorsionRep2 β⟩
  have key : ∀ a, J • a ∈ Torsion5.intLattice _ → σ c * e (γ.1 (θ a)) = d' * c * e (θ (U' a)) := fun a m => by
    have : σ (thetaChar W (withTensor a)) = d' * thetaChar W (V' (withTensor a)) := hd _ ⟨a, m, rfl⟩
    rwa [hV, hFinMod.exceptionRateNNReal, hFinMod.exceptionRateNNReal, map_mul, hσ, ← mul_assoc] at this
  have hK6 := key b (LatticeResidues.up (Dvd.dvd.trans ⟨8 * l, by ring⟩ hDvdJ) hBeta)
  obtain ⟨w, hwMem, hwPhase, hwSpec⟩ := exists_lattice_shift_trivial_phase t' two_ne_zero fx hBeta
  rw [hwPhase, t'.remaining_condition b w hwMem, hwSpec, hThetaOne, one_mul, map_one, map_one, mul_one, mul_one] at hK6
  have up : ∀ {a : RatCharSpace n}, N • a ∈ Torsion5.intLattice _ → J • a ∈ Torsion5.intLattice _ := LatticeResidues.up (hJ ▸ dvd_mul_left _ _)
  refine ⟨U', ⟨ul, fun a m => ⟨e.injective (mul_left_cancel₀ ((_root_.map_ne_zero σ).2 c0) ?_),
    fun a' m' => sg a (up m) a' (up m')⟩⟩, fun a m i => (hU _ (lv a (up m) i)).1.trans
      (congrArg π (pu i a).symm)⟩
  rw [key a (up m), hK6]

end diagonalEqualizer.stepFiber

end
