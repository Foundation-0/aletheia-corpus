/- Reading edition
Shows scaled theta constants satisfy the abstract addition structure and its partition
condition. Proves theta values have continuous derivatives in the period matrix and the
theta null map has injective derivative when four divides r.
-/

import P.AdditionalResults.S.StandalonePairImportBundle
import P.AdditionalResults.P.PrimitiveRootCompatibility
import P.AdditionalResults.A.AbstractThetaRelationsAndCoordinates
import P.AdditionalResults.I.IntegerMatrixPairAction
import P.AdditionalResults.T.ThetaAdditionFormulaIdentity
import P.AdditionalResults.A.AnalyticParametrizationOfThetaNulls

set_option linter.unusedSectionVars false
open Module Matrix Transcendence.K Torsion5 AbelianVarietyArithmetic
noncomputable section
namespace diagonalEqualizer.K.IsFormulaDefinable

variable {g r : ℕ} {Ω : Matrix (Fin g) (Fin g) ℂ}

theorem thetaNull_derivationSpace (s : CellAssignment Ω) (c : ℂ) : RiemannThetaRelations (fun t : ℚ => ex t) fun a => c * thetaChar Ω (withTensor a) := by
  have t := complex_theta_system s (r := 2) two_ne_zero
  have k : ∀ a : Fin 4 → RatCharSpace (Fin g),
      2 ^ Fintype.card (Fin g) * ∏ i, c * thetaChar Ω (withTensor (a i - (2 : ℚ)⁻¹ • ∑ j, a j)) =
      ∑ b : LayeredIndex (Fin g) 2, ex (hyPolar (hpq2 b) (∑ j, a j) : ℚ) * ∏ i, c * thetaChar Ω (withTensor (a i + hpq2 b)) := fun a => by
    have e : 2 • (2 : ℚ)⁻¹ • ∑ j, a j = ∑ j, a j := by
      rw [← Nat.cast_smul_eq_nsmul ℚ, Nat.cast_ofNat, smul_inv_smul₀ two_ne_zero]
    have := ThetaArithmetic.T.theta_product_eq_character_sum s (r := 2) (m := 4) two_ne_zero (fun _ => 1)
      (by simp) (fun _ => by simp) a ((2 : ℚ)⁻¹ • ∑ j, a j)
      (by simp only [ThetaArithmetic.T.matrixAction_one, e])
    simp only [ThetaArithmetic.T.matrixAction_one, e, Nat.cast_ofNat] at this
    simp only [Finset.prod_mul_distrib, Finset.prod_const, mul_left_comm _ (c ^ _),
      ← Finset.mul_sum, this]
  refine ⟨⟨t.add, t.one, fun a => congrArg _ (t.even a), fun a l h => ?_, 0, fun a => ?_⟩, k⟩
  · exact (congrArg _ (t.remaining_condition a l h)).trans (mul_left_comm _ _ _)
  · simpa only [Pi.zero_apply, zero_add, Nat.cast_ofNat] using k a

theorem scaled_theta_partition_path (s : CellAssignment Ω) {c : ℂ} (h : c ≠ 0) : NonvanishingOnTorsionCosets 2 fun a => c * thetaChar Ω (withTensor a) := fun a => by
  obtain ⟨b, hb⟩ := Function.ne_iff.1 (s.thetaTorsion_ne_zero even_two two_ne_zero ((2 : ℝ)⁻¹ • withTensor a))
  refine ⟨hpq2 b, mem_int_lattice_iff2.2 ⟨(fun i => (b.1 i : ℕ), fun i => (b.2 i : ℕ)), ?_⟩, mul_ne_zero h ?_⟩
  · ext i <;> simp [hpq2, ofIntPair] <;> ring
  · rw [Transcendence.K.scaledTranslatedThetaChar, translateWitt, Nat.cast_ofNat, smul_inv_smul₀ two_ne_zero] at hb
    rw [to_real_add2, to_real_torsion_rep]
    exact right_ne_zero_of_mul hb

theorem exists_continuous_theta_deriv {U : Set ℂ} (hU : IsOpen U) {W : ℂ → Matrix (Fin g) (Fin g) ℂ}
    (hW : ∀ i j, Differentiable ℂ fun u => W u i j) (h : ∀ u ∈ U, CellAssignment (W u)) {τ : ℂ} (hτ : τ ∈ U) :
    ∃ D : V (Fin g) → ℂ, Continuous D ∧ ∀ a, HasDerivAt (fun u => thetaChar (W u) a) (D a) τ := by
  let Φ : ℂ × (Fin g → ℂ) × (Fin g → ℂ) → ℂ := fun z =>
    ex (z.2.1 ⬝ᵥ (W z.1 *ᵥ z.2.1 + z.2.2)) * doubleLowerThreshold (W z.1) (W z.1 *ᵥ z.2.1 + z.2.2)
  have o : IsOpen (U ×ˢ (Set.univ : Set ((Fin g → ℂ) × (Fin g → ℂ)))) := hU.prod isOpen_univ
  have w (i j) : DifferentiableOn ℂ (fun z : ℂ × (Fin g → ℂ) × (Fin g → ℂ) => W z.1 i j)
      (U ×ˢ Set.univ) := ((hW i j).comp differentiable_fst).differentiableOn
  have hDiffOn : DifferentiableOn ℂ (fun z : ℂ × (Fin g → ℂ) × (Fin g → ℂ) => W z.1 *ᵥ z.2.1 + z.2.2)
      (U ×ˢ Set.univ) := differentiableOn_pi.2 fun i => by
    simp only [Pi.add_apply, mulVec, dotProduct]
    exact (DifferentiableOn.fun_sum fun j _ => (w i j).fun_mul (by fun_prop)).fun_add (by fun_prop)
  have hAnalytic : AnalyticOnNhd ℂ Φ (U ×ˢ Set.univ) :=
    (analyticOnNhd_of_differentiableOn2 o (differentiable_ex.comp_differentiableOn
      (DifferentiableOn.fun_sum fun j _ => DifferentiableOn.fun_mul (by fun_prop)
        (differentiableOn_pi.1 hDiffOn j)))).mul (analyticOnNhd_riemannTheta o w hDiffOn fun z hz => h _ hz.1)
  exact ⟨fun a => fderiv ℂ Φ (τ, hcLe2 a.1, hcLe2 a.2) (1, 0), (QuasiPeriodic.continuousOn_first_deriv hAnalytic).comp_continuous
    (f := fun a : V (Fin g) => (τ, hcLe2 a.1, hcLe2 a.2)) (by fun_prop) fun _ => ⟨hτ, trivial⟩,
    fun a => QuasiPeriodic.hasDerivAt_first_variable hAnalytic hτ (hcLe2 a.1, hcLe2 a.2)⟩

theorem thetaNullMap_fderiv_injective (d : 4 ∣ r) (z : r ≠ 0) {u : SymParamSpace g} (s : CellAssignment (toMatrix3 u)) :
    Function.Injective (fderiv ℂ (scaledThetaVector r) u) := by
  refine (injective_iff_map_eq_zero _).2 fun t ht => ?_
  let W : ℂ → Matrix (Fin g) (Fin g) ℂ := fun x => toMatrix3 (u + x • t)
  have hW0 : W 0 = toMatrix3 u := by simp [W]
  have hWDeriv (i j) (x : ℂ) : HasDerivAt (fun x => W x i j) (t.2 s(i, j)) x := by
    simpa [W, toMatrix3] using ((hasDerivAt_id x).mul_const (t.2 s(i, j))).const_add (u.2 s(i, j))
  have hW (i j) : Differentiable ℂ fun x => W x i j := fun x => (hWDeriv i j x).differentiableAt
  have o : IsOpen {x : ℂ | CellAssignment (W x)} :=
    siegel_coords_open_connected.1.preimage (f := fun x : ℂ => u + x • t) (by fun_prop)
  have m : (0 : ℂ) ∈ {x : ℂ | CellAssignment (W x)} := show CellAssignment (W 0) from hW0 ▸ s
  obtain ⟨D, c, hD⟩ := exists_continuous_theta_deriv o hW (fun _ => id) m
  have hExpDeriv (a) : HasDerivAt (fun x : ℂ => Complex.exp (u.1 + x * t.1) * thetaChar (W x) a)
      (Complex.exp u.1 * (t.1 * thetaChar (toMatrix3 u) a + D a)) 0 := by
    refine ((((hasDerivAt_id (0 : ℂ)).mul_const t.1).const_add u.1).cexp.fun_mul (hD a)).congr_deriv ?_
    simp only [id, zero_mul, add_zero, hW0]
    ring
  have l : HasDerivAt (fun x : ℂ => scaledThetaVector r (u + x • t)) 0 0 :=
    ht ▸ (analyticOnNhd_thetaNullMap u s).differentiableAt.hasFDerivAt.hasLineDerivAt t
  have k := deriv_eq_zero_of_dyadic (θ := fun x a => Complex.exp (u.1 + x * t.1) * thetaChar (W x) (withTensor a))
    (Filter.mem_of_superset (o.mem_nhds m) fun x hx => thetaNull_derivationSpace hx _)
    (scaled_theta_partition_path m (Complex.exp_ne_zero _)) (fun a => (hExpDeriv _).differentiableAt) fun a ha => by
      obtain ⟨q, rfl⟩ := d
      obtain ⟨b, y, rfl⟩ := exists_torsion_rep_add_int z (b := a) (by rw [mul_comm, mul_smul]; exact nsmul_mem ha _)
      have := (hasDerivAt_pi.1 l b).const_mul (ex ((y.1 ⬝ᵥ y.2 : ℤ) - sym (localShiftPoint y) (withTensor (hpq2 b))))
      rw [Pi.zero_apply, mul_zero] at this
      refine (this.congr_of_eventuallyEq (Filter.mem_of_superset (o.mem_nhds m) fun x hx => ?_)).deriv
      simp only [Set.mem_ofPred_eq]
      rw [to_real_add2, to_real_of_int_pair, theta_add_int_lattice hx, mul_left_comm]
      rfl
  have e : (fun a => t.1 * thetaChar (toMatrix3 u) a + D a) = fun _ => 0 :=
    Continuous.ext_on (dense_pow_torsion le_rfl) ((s.holomorphic.continuous2.const_mul _).add c) continuous_const (by
      rintro _ ⟨a, ha, rfl⟩
      exact (mul_eq_zero.1 ((hExpDeriv _).deriv.symm.trans (k a ha))).resolve_left (Complex.exp_ne_zero _))
  have t2 : t.2 = 0 := funext fun i => Sym2.inductionOn i fun i j => (hWDeriv i j 0).deriv.symm.trans
    (deriv_period_eq_zero_of_heat (c := -t.1) o (fun i j => (hW i j).differentiableOn) (fun _ => id) m
      (fun a _ => by rw [(hD a).deriv, hW0]; linear_combination congrFun e a) i j)
  obtain ⟨a, ha⟩ := Function.ne_iff.1 s.thetaChar_ne_zero
  have hWConst : W = fun _ => toMatrix3 u := by
    funext x
    ext i j
    simp [W, toMatrix3, t2]
  have hDaZero : D a = 0 := by
    have := hD a
    rw [hWConst] at this
    exact this.unique (hasDerivAt_const _ _)
  have := congrFun e a
  rw [hDaZero, add_zero] at this
  exact Prod.ext ((mul_eq_zero.1 this).resolve_right ha) t2

end diagonalEqualizer.K.IsFormulaDefinable

end
