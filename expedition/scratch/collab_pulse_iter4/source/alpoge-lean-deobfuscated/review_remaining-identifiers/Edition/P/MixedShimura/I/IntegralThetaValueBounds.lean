/- Reading edition
Extends ring homomorphisms to subrings of ℂ cut out by valuations, shows roots of unity
lie in every valuation subring, and bounds integrality of scaled truncated theta values.
-/

import P.Siegel.T.TranscendenceInputAssembly
import P.Siegel.T.ThetaRootsOfUnityAlgebraicity
import P.MixedShimura.T.ThetaCoordinateValuationBounds
import P.MixedShimura.U.UniformLevelAssembly

set_option autoImplicit false
noncomputable section
namespace MixedShimura2.Special2.K
open Matrix Complex Siegel2
open Siegel2.uniformHeightOrSubspace (AuxVar2 toFamily2 signMatrix basisThreePointLimit intToComplex IsCharacteristicCover)
open Siegel2.FrobeniusProjectiveFiltration (integralHull integralClosureSubring baseKernel val intPolyEval ImportedModel diagonalEqualizer HasPermutationExpansion Control encodedChartWitness one_le_two_pow2)
open MvPolynomial (aeval)
variable {g r M m : ℕ}

theorem exists_subring_extension_of_valuations {A : Type} [CommRing A] (j φ : A →+* ℂ) (hj : Function.Injective j) (w : A) (h1 : j w ≠ 0)
    (h2 : φ w ≠ 0) : ∃ (A' : Subring ℂ) (ψ : A' →+* ℂ),
      (∀ x, (∀ O : ValuationSubring ℂ, (∀ a, j a ∈ O) → (j w)⁻¹ ∈ O → x ∈ O) → x ∈ A') ∧ ∀ a, val ψ (j a) = φ a := by
  let R := Localization.Away w
  let j' : R →+* ℂ := IsLocalization.Away.lift w (g := j) h1.isUnit
  let φ' : R →+* ℂ := IsLocalization.Away.lift w (g := φ) h2.isUnit
  have e1 : ∀ a, j' (algebraMap A R a) = j a := IsLocalization.Away.lift_eq w _
  have e2 : ∀ a, φ' (algebraMap A R a) = φ a := IsLocalization.Away.lift_eq w _
  let restrictHom : R →+* FrobeniusProjectiveFiltration.IC (Set.range j') := j'.codRestrict _ fun x => FrobeniusProjectiveFiltration.mem_ic_iff.2 fun O h => h _ ⟨x, rfl⟩
  obtain ⟨ψ, hψ⟩ := FrobeniusProjectiveFiltration.BoxAuxIndex.ext _ _ ℂ restrictHom φ' (fun b => by
    obtain ⟨Q, hQ, h0⟩ := (FrobeniusProjectiveFiltration.mem_ic_range_iff j').1 b.2
    exact ⟨Q, hQ, Subtype.ext ((Polynomial.hom_eval₂ Q restrictHom (FrobeniusProjectiveFiltration.IC _).subtype _).trans h0)⟩) fun x hx => by
      obtain ⟨n, a, h⟩ := IsLocalization.Away.surj w x
      have a1 := congrArg j' h
      have a2 := congrArg φ' h
      rw [map_mul, show j' x = 0 from congrArg Subtype.val hx, zero_mul, e1, ← map_zero j] at a1
      rw [map_mul, map_pow, e2, e2, ← hj a1, map_zero] at a2
      exact (mul_eq_zero.1 a2).resolve_right (pow_ne_zero n h2)
  refine ⟨_, ψ, fun x hx => FrobeniusProjectiveFiltration.mem_ic_iff.2 fun O h => hx O (fun a => h _ ⟨_, e1 a⟩) (h _ ⟨IsLocalization.Away.invSelf w, ?_⟩),
    fun a => by rw [← e1, ← e2]; exact (FrobeniusProjectiveFiltration.val_coe ψ (restrictHom _)).trans (RingHom.congr_fun hψ _)⟩
  have := congrArg j' (IsLocalization.Away.mul_invSelf (S := R) w)
  rw [map_mul, e1, map_one] at this
  exact eq_inv_of_mul_eq_one_right this

theorem pow_mul_inv_pow_le_one {Γ : Type} [LinearOrderedCommGroupWithZero Γ] {a : Γ} (h0 : 0 < a) (h1 : a ≤ 1) {k Y : ℕ} (h : k ≤ Y) :
    a ^ Y * a⁻¹ ^ k ≤ 1 :=
  (mul_le_mul' (pow_le_pow_of_le_one zero_le' h1 h) le_rfl).trans_eq (by rw [← mul_pow, mul_inv_cancel₀ h0.ne', one_pow])

theorem root_of_unity_mem_valuation {l : ℕ} (hl : 0 < l) (k : ℤ) (O : ValuationSubring ℂ) : intToComplex (2 * l) k ∈ O :=
  (O.valuation_le_one_iff _).1 ((pow_eq_one_iff_of_nonneg zero_le' (n := 32 * l ^ 2) (by positivity)).1 (by
    rw [← map_pow, root_of_unity_pow_eq_one2 hl, map_one])).le

theorem exists_integral_theta_bound (hyPolar : ThetaTorsionAxiomsStatement) (tr : HasPairedFlagTransfer) (r : ℕ) : ∃ E : ℕ, ∀ g M m (c₀ : LayeredIndex g M), 4 ∣ M → 0 < M → ∀ T₁ ∈ siegelBlockMatrices g r,
    MixedShimura2.co M T₁ (none, c₀) ≠ 0 → ∀ (σ 𝕃 : Type) [Field 𝕃] [CharZero 𝕃] (T : σ → 𝕃) (ξ : Fin m → 𝕃) (j : 𝕃 →+* ℂ)
    (x : PreservesUpper g r M → Fin m) (w : 𝕃) (N X D Y : ℕ), (∀ c, j (ξ (x c)) = F.embed2 (MixedShimura2.co M) (none, c₀) T₁ c) → 0 < N →
    N ≤ 2 ^ X → (∀ i, diagonalEqualizer T (N * ξ i) X (2 ^ X)) → w ≠ 0 → diagonalEqualizer T w 1 1 → 0 < D →
    (∃ U, isCoveringSet U ∧ ∀ c ∈ U, ∃ f, HasPermutationExpansion f D (2 ^ D) ∧ ξ (x c) * aeval ξ f = w ^ X) → (D + g + X) * E ≤ Y →
    ∀ (L : ℕ) (a : AuxVar2 (g + r)) (y : 𝕃), 0 < L → ∑ j, |a (.inr (Fin.natAdd g j))| ≤ 4 * L * r → j y = hom_isSaturated_mono L c₀ T₁ a →
    (2 * N) ^ Y * w ^ Y * y ∈ integralHull T ∧ diagonalEqualizer T (w * ((2 * N) ^ Y * w ^ Y * y)) (Y + 1 + X * Y) (2 ^ ((2 * X + 3) * Y)) := by
  obtain ⟨e, hEmbed⟩ := exists_uniform_shifted_valuation_bound hyPolar tr
  obtain ⟨e', gb⟩ := exists_theta_valuation_growth hyPolar tr
  refine ⟨(e + e') * (r ^ 2 + 1), ?_⟩
  rintro g M m c₀ h4 hM T₁ hT n0 σ 𝕃 _ _ T ξ j x w N X D Y hx hNPos hXAux hξ hWNeZero hw hDPos ⟨U, hU, inv⟩ hY L a y hL ha hy
  have hJWNeZero : j w ≠ 0 := (map_ne_zero j).2 hWNeZero
  have ja : ∀ f : MvPolynomial (Fin m) ℤ, j (aeval ξ f) = intPolyEval (fun i => j (ξ i)) f := fun f =>
    MvPolynomial.comp_aeval_apply ξ j.toIntAlgHom f
  have pos : ∀ (O : ValuationSubring ℂ) {z : ℂ}, z ≠ 0 → 0 < O.valuation z := fun O z h =>
    zero_lt_iff.2 (O.valuation.ne_zero_iff.2 h)
  have hNNeZero : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hNPos.ne'
  have vb := fun (O : ValuationSubring ℂ) (h1 : ∀ i, j (N * ξ i) ∈ O) (h2 : j w ∈ O) => by
    have hValNInvGe : 1 ≤ (O.valuation N)⁻¹ := (one_le_inv₀ (pos O hNNeZero)).2 (FrobeniusProjectiveFiltration.valuation_natCast_le_one20 _ N)
    have hValWInvPow : 1 ≤ (O.valuation (j w))⁻¹ ^ X :=
      one_le_pow₀ ((one_le_inv₀ (pos O hJWNeZero)).2 ((O.valuation_le_one_iff _).2 h2))
    have hValXiLe : ∀ i, O.valuation (j (ξ i)) ≤ (O.valuation N)⁻¹ := fun i => by
      rw [← mul_one (O.valuation N)⁻¹, le_inv_mul_iff₀ (pos O hNNeZero), ← map_mul, ← map_natCast j, ← map_mul]
      exact (O.valuation_le_one_iff _).2 (h1 i)
    exact hEmbed g r M c₀ h4 hM T₁ hT n0 L hL O ((O.valuation N)⁻¹ ^ D * (O.valuation (j w))⁻¹ ^ X)
      (one_le_mul (one_le_pow₀ hValNInvGe) hValWInvPow) (fun c => hx c ▸ (hValXiLe _).trans
        ((le_self_pow₀ hValNInvGe hDPos.ne').trans (le_mul_of_one_le_right' hValWInvPow))) ⟨U, hU, fun c hc => by
      obtain ⟨f, sf, hfEq5⟩ := inv c hc
      rw [mul_comm (_ ^ D), mul_assoc, inv_pow _ X, le_inv_mul_iff₀ (pow_pos (pos O hJWNeZero) X), mul_one, ← map_pow,
        ← map_pow j, ← hfEq5, map_mul j, map_mul, hx, mul_comm, ja]
      exact mul_le_mul' (FrobeniusProjectiveFiltration.valuation_eval_le_pow_totalDegree hValNInvGe hValXiLe (FrobeniusProjectiveFiltration.PolynomialCoefficientEstimates.weight_polynomial_matrix_bound _ _ _ _ sf).1) le_rfl⟩
  rw [add_mul e, mul_add, add_mul, add_mul, add_mul, add_mul] at hY
  generalize hE : e * (r ^ 2 + 1) = E at hY
  generalize hEDef15 : e' * (r ^ 2 + 1) = E' at hY
  have hScaledMem : (2 * N) ^ Y * w ^ Y * y ∈ integralHull T := FrobeniusProjectiveFiltration.mem_integral_hull_iff.2 fun O hO => by
    obtain ⟨O, rfl⟩ := ValuationGaloisDescent.exists_valuationSubring_comap2 j O
    have h2 : j w ∈ O := FrobeniusProjectiveFiltration.mem_integral_hull_iff.1 hw.1 _ hO
    have := (vb O (fun i => FrobeniusProjectiveFiltration.mem_integral_hull_iff.1 (hξ i).1 _ hO) h2 _ r (sum_abs_upper_tail_zsmul_le M ha)).1
    rw [truncated_theta_smul_eq hM, hE, ← hy] at this
    rw [ValuationSubring.mem_comap, ← O.valuation_le_one_iff]
    simp only [map_mul, map_pow, mul_pow, map_natCast, map_ofNat j, ← pow_mul] at this ⊢
    refine (mul_le_mul' le_rfl this).trans (le_of_eq_of_le (by ac_rfl) (mul_le_one' (mul_le_one'
      (pow_mul_inv_pow_le_one (pos O two_ne_zero) ((O.valuation_le_one_iff _).2 (ofNat_mem O 2)) (show g * E ≤ Y by omega))
      (pow_mul_inv_pow_le_one (pos O hNNeZero) (FrobeniusProjectiveFiltration.valuation_natCast_le_one20 _ N) (show D * E ≤ Y by omega)))
      (pow_mul_inv_pow_le_one (pos O hJWNeZero) ((O.valuation_le_one_iff _).2 h2) (show X * E ≤ Y by omega))))
  refine ⟨hScaledMem, mul_mem hw.1 hScaledMem, fun φ ρ r1 r2 => ?_⟩
  by_cases hAtZero3 : val φ w = 0
  · rw [FrobeniusProjectiveFiltration.val_mul52 φ hw.mem_adjoin (FrobeniusProjectiveFiltration.rational_hull_of_integral hScaledMem), hAtZero3, zero_mul, norm_zero]; positivity
  obtain ⟨A, ψ, mem, hψ⟩ := exists_subring_extension_of_valuations (j.comp (integralClosureSubring T).subtype) φ (j.injective.comp Subtype.val_injective) ⟨w, hw.mem_adjoin⟩ hJWNeZero
    (by rwa [← FrobeniusProjectiveFiltration.val_of_cleared_denominator])
  replace hψ : ∀ b ∈ integralClosureSubring T, j b ∈ A ∧ val ψ (j b) = val φ b := fun b hb =>
    ⟨mem _ fun O h _ => h ⟨b, hb⟩, (hψ ⟨b, hb⟩).trans (FrobeniusProjectiveFiltration.val_of_cleared_denominator φ hb).symm⟩
  have hMLPos : 0 < M * L := Nat.mul_pos hM hL
  have one : ∀ (O : ValuationSubring ℂ), (∀ b : integralClosureSubring T, j b ∈ O) → (j w)⁻¹ ∈ O → ∀ a : AuxVar2 (g + r), hom_isSaturated_mono (M * L) c₀ T₁ a ∈ O ∧
      ∃ m : AuxVar2 g, 1 ≤ O.valuation (hom_isSaturated_mono (M * L) c₀ T₁ (a + ((M * L : ℕ) : ℤ) • toGeometricPoint3 m)) := fun O h1 h2 a => by
    have u : ∀ n : ℕ, n ≠ 0 → O.valuation n = 1 := fun n hn => FrobeniusProjectiveFiltration.valuation_eq_one_of_mem_of_inv_mem15 (Nat.cast_ne_zero.2 hn) (natCast_mem O n)
      (by simpa using h1 ⟨_, FrobeniusProjectiveFiltration.rat_mem_rational_hull T (n : ℚ)⁻¹⟩)
    have := vb O (fun i => h1 ⟨_, (hξ i).mem_adjoin⟩) (h1 ⟨w, hw.mem_adjoin⟩) a (∑ j, |a (.inr (Fin.natAdd g j))|).toNat
      ((Int.self_le_toNat _).trans (le_mul_of_one_le_left (Nat.cast_nonneg _) (by exact_mod_cast (by omega : 1 ≤ 4 * (M * L)))))
    simp only [u N hNPos.ne', show O.valuation 2 = 1 by exact_mod_cast u 2 two_ne_zero,
      FrobeniusProjectiveFiltration.valuation_eq_one_of_mem_of_inv_mem15 hJWNeZero (h1 ⟨w, hw.mem_adjoin⟩) h2, inv_one, one_pow, one_mul] at this
    exact ⟨(O.valuation_le_one_iff _).1 this.1, this.2⟩
  have hMemA : ∀ a, hom_isSaturated_mono (M * L) c₀ T₁ a ∈ A := fun a => mem _ fun O h1 h2 => (one O h1 h2 a).1
  have hXiMem : ∀ i, ξ i ∈ integralClosureSubring T := fun i => FrobeniusProjectiveFiltration.mem_of_natCast_mul_mem hNPos (hξ i).mem_adjoin
  have t0 : 0 < ‖val φ w‖ := norm_pos_iff.2 hAtZero3
  have t1 : ‖val φ w‖ ≤ ρ := by simpa using hw.2 φ ρ r1 r2
  have hOneLeBound : 1 ≤ 2 ^ X * ρ ^ X := one_le_mul_of_one_le_of_one_le (one_le_two_pow2 X) (one_le_pow₀ r1)
  have hNormXiLe : ∀ i, ‖val φ (ξ i)‖ ≤ 2 ^ X * ρ ^ X := fun i => (FrobeniusProjectiveFiltration.norm_val_le_norm_val_natMul φ hNPos (hXiMem i)).trans ((hξ i).2 φ ρ r1 r2)
  obtain ⟨ω, hOmegaGeOne, hω⟩ : ∃ ω, 1 ≤ ω ∧ ω * ‖val φ w‖ = ρ := ⟨_, (one_le_div t0).2 t1, div_mul_cancel₀ _ t0.ne'⟩
  obtain ⟨B, hB⟩ : ∃ B : NNReal, (B : ℝ) = 2 ^ D * (2 ^ X * ρ ^ X) ^ D * ω ^ X := ⟨⟨_, by positivity⟩, rfl⟩
  have hBoundLeB : 2 ^ X * ρ ^ X ≤ B := hB ▸ ((le_self_pow₀ hOneLeBound hDPos.ne').trans (le_mul_of_one_le_left (by positivity) (one_le_two_pow2 D))).trans
    (le_mul_of_one_le_right (by positivity) (one_le_pow₀ hOmegaGeOne))
  have := (gb g r M c₀ h4 hM T₁ hT n0 L hL NNReal (fun z => ‖val ψ z‖₊) A (2 ^ g) B (one_le_pow₀ one_le_two)
    (NNReal.coe_le_coe.1 (hOneLeBound.trans hBoundLeB)) hMemA (fun k => by
      have hRootMem := mem _ fun O _ _ => root_of_unity_mem_valuation hMLPos k O
      exact ⟨hRootMem, NNReal.eq (norm_eq_one_of_pow_eq_one (n := 32 * (M * L) ^ 2)
        (by rw [← FrobeniusProjectiveFiltration.valuation_pow2 ψ hRootMem, root_of_unity_pow_eq_one2 hMLPos, FrobeniusProjectiveFiltration.val_one2]) (by positivity))⟩)
    (fun p hp q hq => by simp only [FrobeniusProjectiveFiltration.val_mul52 ψ hp hq, nnnorm_mul]) (fun p hp f hf e => by
      obtain ⟨i, hi⟩ := Finite.exists_max fun i => ‖val ψ (f i)‖₊
      have := congrArg (fun z => ‖val ψ z‖₊) e
      simp only [show (2 : ℂ) ^ g = (2 ^ g : ℕ) by push_cast; rfl, FrobeniusProjectiveFiltration.val_mul52 ψ (natCast_mem A _) hp, FrobeniusProjectiveFiltration.val_natCast2,
        FrobeniusProjectiveFiltration.val_sum12 ψ _ fun i _ => hf i, nnnorm_mul, Complex.nnnorm_natCast] at this
      refine ⟨i, le_of_mul_le_mul_left (this.trans_le ((nnnorm_sum_le _ _).trans
        ((Finset.sum_le_card_nsmul _ _ _ fun k _ => hi k).trans_eq ?_))) (by positivity)⟩
      simp [pow_add, mul_assoc]) (fun a => by
      obtain ⟨O, h1, h2⟩ := Ideal.image_subset_nonunits_valuationSubring (RingHom.ker ψ) (RingHom.ker_ne_top ψ)
      obtain ⟨m, hm⟩ := (one O (fun b => h1 (hψ b b.2).1) (h1 (mem _ fun _ _ h => h)) a).2
      exact ⟨m, fun h => absurd (O.mem_nonunits_iff.1 (h2 ⟨⟨_, hMemA _⟩,
        (FrobeniusProjectiveFiltration.val_of_cleared_denominator ψ (hMemA _)).symm.trans (nnnorm_eq_zero.1 h), rfl⟩)) (not_lt.2 hm)⟩)
    (fun c => NNReal.coe_le_coe.1 (by rw [← hx, (hψ _ (hXiMem _)).2]; exact (hNormXiLe _).trans hBoundLeB)) ⟨U, hU, fun c hc => by
      obtain ⟨f, sf, hfEq5⟩ := inv c hc
      have := congrArg (fun z => ‖val φ z‖) hfEq5
      simp only [FrobeniusProjectiveFiltration.val_mul52 φ (hXiMem _) (FrobeniusProjectiveFiltration.aeval_mem _ hXiMem f), FrobeniusProjectiveFiltration.val_aeval6 φ hXiMem, FrobeniusProjectiveFiltration.valuation_pow2 φ hw.mem_adjoin, norm_mul,
        norm_pow] at this
      rw [← NNReal.coe_le_coe, ← hx, (hψ _ (hXiMem _)).2, NNReal.coe_mul, hB, coe_nnnorm, NNReal.coe_one]
      refine (one_le_pow₀ r1 (n := X)).trans ?_
      conv_lhs => rw [← hω, mul_pow, ← this, ← mul_assoc, mul_comm, ← mul_assoc]
      gcongr
      exact sf _ _ hOneLeBound hNormXiLe⟩ _ r (sum_abs_upper_tail_zsmul_le M ha)).1
  have hScaledA := hMemA ((M : ℤ) • a)
  rw [truncated_theta_smul_eq hM, ← hy] at this hScaledA
  rw [hEDef15, ← NNReal.coe_le_coe, coe_nnnorm, NNReal.coe_pow, NNReal.coe_mul, hB, NNReal.coe_pow, NNReal.coe_two] at this
  have hProdMem : w * (((2 * N) ^ Y : ℕ) * w ^ Y) ∈ integralClosureSubring T := mul_mem hw.mem_adjoin (mul_mem (natCast_mem _ _) (pow_mem hw.mem_adjoin Y))
  rw [← (hψ _ (mul_mem hw.mem_adjoin (FrobeniusProjectiveFiltration.rational_hull_of_integral hScaledMem))).2, show w * ((2 * N) ^ Y * w ^ Y * y) = w * (((2 * N) ^ Y : ℕ) * w ^ Y) * y
    by push_cast; ring, map_mul, FrobeniusProjectiveFiltration.val_mul52 ψ (hψ _ hProdMem).1 hScaledA, (hψ _ hProdMem).2, FrobeniusProjectiveFiltration.val_mul52 φ hw.mem_adjoin (mul_mem (natCast_mem _ _)
    (pow_mem hw.mem_adjoin Y)), FrobeniusProjectiveFiltration.val_mul52 φ (natCast_mem _ _) (pow_mem hw.mem_adjoin Y), FrobeniusProjectiveFiltration.valuation_pow2 φ hw.mem_adjoin, FrobeniusProjectiveFiltration.val_natCast2, norm_mul,
    norm_mul, norm_mul, norm_pow, Complex.norm_natCast]
  have a1 : (((2 * N) ^ Y : ℕ) : ℝ) ≤ (2 * 2 ^ X) ^ Y := by exact_mod_cast Nat.pow_le_pow_left (Nat.mul_le_mul_left 2 hXAux) Y
  have a2 : (2 ^ D * (2 ^ X * ρ ^ X) ^ D * ω ^ X * 2 ^ g) ^ E' ≤ 2 ^ Y * (2 ^ X * ρ ^ X) ^ Y * ω ^ (Y + 1) * 2 ^ Y := by
    generalize 2 ^ X * ρ ^ X = β at hOneLeBound
    simp only [mul_pow, ← pow_mul]
    gcongr <;> first | exact one_le_two | omega
  calc _ ≤ ‖val φ w‖ * ((2 * 2 ^ X) ^ Y * ‖val φ w‖ ^ Y) * (2 ^ Y * (2 ^ X * ρ ^ X) ^ Y * ω ^ (Y + 1) * 2 ^ Y) :=
        mul_le_mul (by gcongr) (this.trans a2) (norm_nonneg _) (by positivity)
    _ = 2 ^ ((2 * X + 3) * Y) * ((ω * ‖val φ w‖) ^ (Y + 1) * ρ ^ (X * Y)) := by ring
    _ = _ := by rw [hω, ← pow_add]

end MixedShimura2.Special2.K
