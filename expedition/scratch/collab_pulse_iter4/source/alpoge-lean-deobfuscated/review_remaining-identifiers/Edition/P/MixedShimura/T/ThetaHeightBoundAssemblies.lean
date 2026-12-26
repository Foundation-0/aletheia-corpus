/- Reading edition
Combines the valuation parallelogram estimates with a sixth-power exponent bound to derive
height parallelogram bounds, and assembles explicit degree and generator bounds into theta
field statements.
-/

import P.MixedShimura.S.SeminormKernelLatticeGenerators
import P.MixedShimura.T.ThetaWeightParallelogram
import P.MixedShimura.T.ThetaShiftGaloisRelations
import P.MixedShimura.P.PolynomialGrowthAndApproximationBounds
import P.MixedShimura.C.CayleyTransformBlockConstructions
set_option autoImplicit false
noncomputable section
section
namespace MixedShimura2.MixedArithmeticBounds.I
open Matrix Complex MixedShimura2.Special2
open ThetaMatrixArithmetic (logDeriv2 augmentedCoords survives twistedTranslate thetaChar riemannQuarticRelation cellsFromWires)
variable {ι κ κ' : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [Fintype κ'] {E : Matrix ι ι ℤ} {J : Matrix ι ι ℝ}
  {θ : (ι → ℝ) → ℂ}
theorem exists_theta_height_bounds (tr : QuasiQuadraticNormEstimates) (hyPolar : thetaCoordAt) : ∃ e : ℕ, e ≤ 6 ∧ ∀ {E : Matrix ι ι ℤ} {J θ g H c₀}, thetaChar E J θ → riemannQuarticRelation g E θ → arithmeticSubgroup θ → 0 < H →
    valClosure E θ (4 * H) 0 c₀ ≠ 0 → ∀ (P Q : ι → ℝ) (n : ℕ), 0 < n → ∀ (Γ : Type) [LinearOrderedCommGroupWithZero Γ]
      (ν : ℂ →*₀ Γ) t, RulePiece ν t → ∀ C w, C = t ^ 2 ^ Fintype.card ι * supCoordinateValuation ν ![1, 1 / 2] ^ g * supCoordinateValuation ν (coordinateRatio (valClosure E θ (4 * H) 0)) →
      w = wt ν E θ (valClosure E θ (4 * H) 0 c₀) →
      (w (4 * H) (P + Q) * w (4 * H) (P - Q) ≤ C ^ e * (w (4 * H) P * w (4 * H) Q) ^ 2 ∧
        (w (4 * H) P * w (4 * H) Q) ^ 2 ≤ C ^ e * (w (4 * H) (P + Q) * w (4 * H) (P - Q))) ∧
      w (4 * H) P ^ n ^ 2 ≤ C ^ (e * (n ^ 2 + 1)) * w (4 * H) (n • P) ∧ w (4 * H * n) P ≤ C ^ e * w (4 * H) P := by
  obtain ⟨e, β, h⟩ := tr
  refine ⟨e, β, fun {E J θ g H c₀} T q nz H0 h0 P Q n n0 Γ _ ν t p C w hC hw => ?_⟩
  have v : ∀ m : Fin 2 → ℤ, (of fun i => ![P i, Q i]) *ᵥ augmentedCoords m = (m 0 : ℝ) • P + (m 1 : ℝ) • Q := fun m =>
    funext fun i => by simp [mulVec, dotProduct, augmentedCoords, mul_comm]
  have s := hyPolar ι E J θ g H n 2 (of fun i => ![P i, Q i]) 0 c₀ T q nz H0 n0 h0 Γ ν t p
  obtain ⟨φ, ψ, s1, s2, hPhiSpec, hPsiSpec⟩ : ∃ φ ψ, BoxRow (n • AddMonoidHom.inl (ι → ℤ) (Fin 2 → ℤ)) (2 * H)
      (t ^ 2 ^ Fintype.card ι * supCoordinateValuation ν ![1, 1 / 2] ^ g) (supCoordinateValuation ν (coordinateRatio (valClosure E θ (4 * H) 0))) φ ψ ∧ (∀ a, ψ a ≠ 0) ∧
      (∀ m, ψ (0, m) = w (4 * H) ((m 0 : ℝ) • P + (m 1 : ℝ) • Q)) ∧
      ∀ a, ν ((valClosure E θ (4 * H) 0 c₀)⁻¹ * twistedTranslate E (survives (4 * H * n) a) θ P) = φ (a, ![1, 0]) :=
    ⟨_, _, s.1, s.2, fun m => hw ▸ congrArg (supCoordinateValuation ν) (funext fun c => by
      rw [Prod.mk_add_mk, zero_add, add_zero, translatedThetaQuadraticTerm, v, zero_mulVec, dotProduct_zero, exp_zero, mul_one,
        div_eq_inv_mul, show survives (4 * H * n) (fun i => ((n * c i : ℕ) : ℤ)) = survives (4 * H) fun i => ((c i : ℕ) : ℤ) from
          funext fun i => by
            have : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 n0.ne'
            simp only [survives]
            push_cast
            rw [mul_comm (n : ℝ), mul_div_mul_right _ _ this]]
      rfl), fun a => by simp only [translatedThetaQuadraticTerm, v]; simp [div_eq_inv_mul]⟩
  obtain ⟨t1, t2, hDiffRel, -⟩ := h _ _ _ _ _ _ _ _ _ s1 s2
  rw [← hC] at t1 t2 hDiffRel
  refine ⟨by simpa [hPhiSpec, sub_eq_add_neg] using t1 (0, ![1, 0]) (0, ![0, 1]),
    by simpa [hPhiSpec, Nat.cast_smul_eq_nsmul] using (hDiffRel (0, ![1, 0]) n).1, (congrFun₂ hw _ _).trans_le
      (digitIndex_le fun c => (hPsiSpec _).trans_le ?_)⟩
  have a := s1.le (fun i => ((c i : ℕ) : ℤ), ![1, 0]) 0
  have b := t2 (0, ![1, 0]) (fun i => ((c i : ℕ) : ℤ), 0) n n0 ⟨_, rfl⟩
  rw [map_zero, add_zero] at a
  rw [Prod.mk_add_mk, zero_add, add_zero, hPhiSpec] at b
  simpa using a.trans b
theorem height_parallelogram_bound : GlobalSections2 → HeightAxioms → QuasiQuadraticNormEstimates → thetaCoordAt → ThetaNonvanishing4 → ThetaHeightQuadraticStatement := by
  rintro h0 h1 tr hyPolar nz ι _ _ _ ⟨H, rfl⟩ M0 R₀ hB₀ β β'
  obtain ⟨e, hDimBound8, lc⟩ := exists_theta_height_bounds (ι := ι) tr hyPolar
  replace hDimBound8 : e ≤ R₀ := hDimBound8.trans (le_trans (by norm_num) hB₀)
  have hDimLe12 : e * (Fintype.card ι + Fintype.card (ι → Fin (4 * H)) + 2 ^ Fintype.card ι) ≤ GrowthBounds.E 1 R₀ := (GrowthBounds.le_E_succ_of_Le (k := 0) hB₀ (by repeat' first | (apply GrowthBounds.Le.parameterCoord; with_reducible assumption) | (apply GrowthBounds.Le.of_le_E_mono; with_reducible assumption; decide) | (apply GrowthBounds.Le.of_nat2; decide) | (with_reducible first | apply GrowthBounds.Le.add | apply GrowthBounds.Le.mul | apply GrowthBounds.Le.pow | apply GrowthBounds.Le.factorial3 | apply GrowthBounds.Le.card_fin2 | apply GrowthBounds.Le.card_sum2 | apply GrowthBounds.Le.card_prod2 | apply GrowthBounds.Le.card_option2 | apply GrowthBounds.Le.card_subtype2 | apply GrowthBounds.Le.card_fun3 | apply GrowthBounds.Le.survives)))
  refine ⟨e * (Fintype.card ι + Fintype.card (ι → Fin (4 * H)) + (2 ^ Fintype.card ι : ℕ)),
    by exact_mod_cast hDimLe12, fun E J θ g T q hg a0 => ?_⟩
  clear β β' hDimBound8 hDimLe12 hB₀
  replace nz := nz ι E J θ g T q
  obtain ⟨c₀, s0⟩ := Function.ne_iff.1 (ne_zero_and_algebraic_multiple a0).1
  replace lc := fun P Q n n0 Γ (_ : LinearOrderedCommGroupWithZero Γ) ν t p =>
    lc T q nz (by omega) s0 P Q n n0 Γ ν t p _ _ rfl rfl
  have : Nonempty (ι → Fin (4 * H)) := ⟨c₀⟩
  have p0 : 0 ≤ projectiveHeight (valClosure E θ (4 * H) 0) := a0.elim fun t h => ((h0.1 _ _).1 t h).2.trans_eq ((h0.1 _ _).1 t h).1.symm
  obtain ⟨r1, r2⟩ := products_height_le_card_mul h1 a0 p0
  obtain ⟨hImageEq, hImageAux⟩ := half_sum_le h1 a0
  obtain ⟨hRAux, hGrowth2⟩ := (h1.2.1 _ _ hImageEq).2 g
  obtain ⟨hCoordEq, hThetaEstimate⟩ := h1.2.2 _ _ _ _ hRAux r1
  have key : ∀ {α β : Type} [Fintype α] [Fintype β] [Nonempty β] {x : α → ℂ} {y : β → ℂ} {k : ℕ},
      (∀ (Γ : Type) [LinearOrderedCommGroupWithZero Γ] (ν : ℂ →*₀ Γ) t, RulePiece ν t → supCoordinateValuation ν x ≤ (t ^ 2 ^ Fintype.card ι *
        supCoordinateValuation ν ![1, 1 / 2] ^ g * supCoordinateValuation ν (coordinateRatio (valClosure E θ (4 * H) 0))) ^ k * supCoordinateValuation ν y) → HasBoundedAnnihilatingPolynomial y → x ≠ 0 → HasBoundedAnnihilatingPolynomial x ∧ projectiveHeight x ≤ projectiveHeight y + k *
          (Fintype.card ι + Fintype.card (ι → Fin (4 * H)) + (2 ^ Fintype.card ι : ℕ)) * (projectiveHeight (valClosure E θ (4 * H) 0) + 1) :=
    fun {α β} _ _ _ x y k h hy x0 => by
      obtain ⟨b1, b2⟩ := (h1.2.1 _ _ hCoordEq).2 k
      obtain ⟨hNormLe36, hEstimate⟩ := h1.2.2 _ _ _ _ b1 hy
      refine ((h1.1 _ _ x _ (2 ^ Fintype.card ι * k) fun Γ _ ν t p => ?_).2 hNormLe36 x0).imp_right fun b => b.trans ?_
      · rw [sup_val_tensor_mul, coeffNorm_pow_le3, sup_val_tensor_mul, coeffNorm_pow_le3, pow_mul, ← mul_assoc, ← mul_pow, ← mul_assoc]
        exact h Γ ν t p
      · rw [hEstimate, b2, hThetaEstimate, hGrowth2, Nat.cast_mul, add_comm _ (projectiveHeight y), add_assoc, mul_comm _ (k : ℝ), ← mul_add, mul_assoc]
        refine add_le_add le_rfl (mul_le_mul_of_nonneg_left ?_ k.cast_nonneg)
        have := (mul_le_of_le_one_right g.cast_nonneg hImageAux).trans (Nat.cast_le.2 hg)
        have := mul_nonneg (add_nonneg (Fintype.card ι).cast_nonneg (2 ^ Fintype.card ι : ℕ).cast_nonneg) p0
        have := (Fintype.card (ι → Fin (4 * H))).cast_nonneg (α := ℝ)
        linarith
  have sc : ∀ {N P}, HasBoundedAnnihilatingPolynomial ((valClosure E θ (4 * H) 0 c₀)⁻¹ • valClosure E θ N P) → HasBoundedAnnihilatingPolynomial (valClosure E θ N P) := fun h =>
    smul_inv_smul₀ s0 (valClosure E θ _ _) ▸ ((h1.2.1 _ _ h).1 _ s0).1
  have sc' := fun {N P} (h : HasBoundedAnnihilatingPolynomial (valClosure E θ N P)) => (h1.2.1 _ _ h).1 _ (inv_ne_zero s0)
  have ne := fun {N} h h2 P => smul_ne_zero (inv_ne_zero s0) (theta_ne_zero_of_even_level T nz (N := N) h h2 P)
  have hNeZero := ne M0 (Dvd.dvd.mul_right (by norm_num) H)
  have hNormEq27 : ∀ P Q, (fun p : _ × _ => ((valClosure E θ (4 * H) 0 c₀)⁻¹ • valClosure E θ (4 * H) P) p.1 *
      ((valClosure E θ (4 * H) 0 c₀)⁻¹ • valClosure E θ (4 * H) Q) p.2) ≠ 0 := fun P Q => (Function.ne_iff.1 (hNeZero P)).elim fun i hi =>
    (Function.ne_iff.1 (hNeZero Q)).elim fun j hj => Function.ne_iff.2 ⟨(i, j), mul_ne_zero hi hj⟩
  have hPowNeZero : ∀ {α : Type} {x : α → ℂ} (k : ℕ), x ≠ 0 → x ^ k ≠ 0 := fun k h =>
    Function.ne_iff.2 ((Function.ne_iff.1 h).imp fun i => pow_ne_zero k)
  have pr := fun P Q (a : HasBoundedAnnihilatingPolynomial (valClosure E θ (4 * H) P)) (b : HasBoundedAnnihilatingPolynomial (valClosure E θ (4 * H) Q)) => key (fun Γ _ ν t p => by
    rw [sup_val_tensor_mul, coeffNorm_pow_le3, sup_val_tensor_mul]
    exact (lc P Q 1 one_pos Γ _ ν t p).1.1) ((h1.2.1 _ _ (h1.2.2 _ _ _ _ (sc' a).1 (sc' b).1).1).2 2).1
      (hNormEq27 (P + Q) (P - Q))
  have pm := fun P Q a b => (hasBoundedAnnihilating_of_prod h0 (hNeZero _) (hNeZero _) (pr P Q a b).1).imp sc sc
  let G : AddSubgroup (ι → ℝ) :=
    { carrier := {P | HasBoundedAnnihilatingPolynomial (valClosure E θ (4 * H) P)}
      zero_mem' := a0
      add_mem' := fun a b => (pm _ _ a b).1
      neg_mem' := fun {P} a => zero_sub P ▸ (pm _ _ a0 a).2 }
  refine ⟨{ G with smul_mem' := fun x P a => sc ((h0.1 _ _).2.1.2 ⟨hNeZero _, fun i j => ?_⟩) }, fun _ => Iff.rfl,
    fun a => ((h1.1 _ _ _ _ 0 (le_zero_of_root_unity_multiples fun c => ?_)).2 a0 (theta_ne_zero_of_even_level T nz M0 (by omega) _)).1, fun P a => ⟨?_, fun Q b => ?_⟩⟩
  · have := G.zsmul_mem a x.num
    rw [← Int.cast_smul_eq_zsmul ℚ, ← Rat.den_mul_eq_num, mul_smul, Nat.cast_smul_eq_nsmul] at this
    refine .of_pow (pow_pos x.den_pos 2) ?_
    rw [div_pow]
    exact ((h0.1 _ _).2.1.1 (key (fun Γ _ ν t p => by
      rw [coeffNorm_pow_le3]
      exact (lc (x • P) 0 x.den x.den_pos Γ _ ν t p).2.1) (sc' this).1 (hPowNeZero _ (hNeZero _))).1).2 i j
  · obtain ⟨z, d, hOneLeZ2, k⟩ := exists_root_unity_theta_rep T M0 ((fun i => ((c i : ℕ) : ℤ)) + (4 * H) • a)
    have r := ThetaMatrixArithmetic.D.expTwoPiI_pairing_pow_eq_one E M0 one_pos (fun i => ((c i : ℕ) : ℤ)) a
    rw [mul_one, survives_one2] at r
    refine ⟨_ * z, 2 * (4 * H), d, by omega, (mul_pow _ _ _).trans (by rw [r, hOneLeZ2, mul_one]), ?_⟩
    rw [mul_assoc, ← k, scaledChar_add, scaledChar_smul_self M0, valClosure, twistedTranslate, twistedTranslate, add_comm (augmentedCoords a)]
    simp [logDeriv2, expTwoPiI_zero]
  · rintro _ hPos13 ⟨n, rfl⟩
    have := key (fun Γ _ ν t p => (lc P 0 n (pos_of_mul_pos_right hPos13 M0.le) Γ _ ν t p).2.2) (sc' a).1
      (ne hPos13 (Dvd.dvd.mul_right (by omega) n) P)
    exact ⟨sc this.1, (sc' (sc this.1)).2 ▸ (sc' a).2 ▸ this.2⟩
  · obtain ⟨c1, c2⟩ := pm P Q a b
    obtain ⟨d1, d2⟩ := h1.2.2 _ _ _ _ (sc' a).1 (sc' b).1
    obtain ⟨d3, hCoordBound⟩ := h1.2.2 _ _ _ _ (sc' c1).1 (sc' c2).1
    have hDegTwo := ((h1.2.1 _ _ d1).2 2).2
    have hPrSpec := (pr P Q a b).2
    have hKeyApplied := (key (fun Γ _ ν t p => by
      rw [sup_val_tensor_mul, coeffNorm_pow_le3, sup_val_tensor_mul]
      exact (lc P Q 1 one_pos Γ _ ν t p).1.2) d3 (hPowNeZero 2 (hNormEq27 P Q))).2
    rw [hDegTwo, d2, hCoordBound, (sc' a).2, (sc' b).2, (sc' c1).2, (sc' c2).2, Nat.cast_ofNat] at hPrSpec hKeyApplied
    exact abs_le.2 ⟨by linarith, by linarith⟩
end MixedShimura2.MixedArithmeticBounds.I
end
section
namespace MixedShimura2.MixedArithmeticBounds
open Matrix Complex NumberField MixedShimura2.Special2
open ThetaMatrixArithmetic (logDeriv2 normSq2 augmentedCoords survives twistedTranslate thetaChar ArithmeticCompatibleForms Std riemannQuarticRelation cellsFromWires IsRat queryKey realMatrix IntLatticeEnd Small2 reduce2)
variable {ι : Type} [Fintype ι] [DecidableEq ι] {E : Matrix ι ι ℤ} {J : Matrix ι ι ℝ} {θ : (ι → ℝ) → ℂ}
theorem bounded_degree_relation_exists (h1 : HeightAxioms) (p1 : hMulBound6) (cartanForm_map_one : ThetaSiegelLemma) : ThetaLinearRelationStatement := by
  refine fun ι _ _ R₀ hB₀ β => ⟨12 * 2 ^ Fintype.card (Option ι) + 2, (GrowthBounds.le_E_succ_of_Le (k := 0) hB₀ (by repeat' first | (apply GrowthBounds.Le.parameterCoord; with_reducible assumption) | (apply GrowthBounds.Le.of_le_E_mono; with_reducible assumption; decide) | (apply GrowthBounds.Le.of_nat2; decide) | (with_reducible first | apply GrowthBounds.Le.add | apply GrowthBounds.Le.mul | apply GrowthBounds.Le.pow | apply GrowthBounds.Le.factorial3 | apply GrowthBounds.Le.card_fin2 | apply GrowthBounds.Le.card_sum2 | apply GrowthBounds.Le.card_prod2 | apply GrowthBounds.Le.card_option2 | apply GrowthBounds.Le.card_subtype2 | apply GrowthBounds.Le.card_fun3 | apply GrowthBounds.Le.survives))), fun E J θ k _ η N' R w => ?_⟩
  clear β hB₀
  rw [show 4 * R + 3 = 2 * (2 * R + 1) + 1 by ring]
  intro y T hPos13 weight hw G A lo num n
  obtain ⟨N, hN⟩ : ∃ N, N = 2 ^ n * N' := ⟨_, rfl⟩
  have n0 : 0 < N := hN ▸ by positivity
  have : NeZero (2 * N ^ 2) := ⟨by positivity⟩
  have sj : ∀ {P : (ι → ZMod (2 * N ^ 2)) → Prop}, (∀ x, P (reduceIntVector N x)) → ∀ x, P x := fun h x => reduce_val_eq n0 x ▸ h _
  have hMemIccIff : ∀ j : ℤ, j ∈ Finset.Icc (-(R * 2 ^ n : ℤ)) (R * 2 ^ n) ↔ |(j : ℝ) / 2 ^ n| ≤ R := fun j => by
    rw [Finset.mem_Icc, ← abs_le, abs_div, div_le_iff₀ (by positivity), abs_of_pos (a := (2 : ℝ) ^ n) (by positivity)]
    norm_cast
  replace A : ∀ j : Finset.Icc (-(R * 2 ^ n : ℤ)) (R * 2 ^ n), HasBoundedAnnihilatingPolynomial (valClosure E θ N (((j : ℝ) / 2 ^ n) • w)) ∧
      projectiveHeight (valClosure E θ N (((j : ℝ) / 2 ^ n) • w)) ≤ η := fun j => by
    have := A N n0 (hN ▸ dvd_mul_left _ _) (j / 2 ^ n) (by exact_mod_cast (hMemIccIff j).1 j.2)
    exact_mod_cast this
  choose t t0 ht using fun j => (ne_zero_and_algebraic_multiple (A j).1).2
  have f1 : ∀ a : ι → ℤ, survives N (2 ^ n • a) = survives N' a := fun a => hN ▸ survives_mul_nsmul (by positivity) N' a
  have f2 : ∀ a : ι → ℤ, survives N (N • a) = augmentedCoords a := scaledChar_smul_self n0
  have hNormEq27 : ∀ x a p, ‖doubleThetaTranslate E θ N (reduceIntVector N (2 ^ n • a - x)) (reduceIntVector N x) p‖ = ‖twistedTranslate E (survives N' a) θ p‖ := fun x a p => by
    rw [shiftedTheta_cast T n0, shift_shift, ← scaledChar_add, add_sub_cancel, f1, Pi.smul_apply, norm_smul, norm_expTwoPiI2, one_mul]
  let ψ : ℤ × (ι → ℤ) →+ ZMod (2 * N ^ 2) × (ι → ZMod (2 * N ^ 2)) :=
    .prodMap (2 ^ n • Int.castAddHom _) (N • N' • reduceIntVector N)
  have hψ : ∀ i z, ψ (i, z) = (((2 ^ n * i : ℤ) : ZMod _), reduceIntVector N (N • N' • z)) := fun i z =>
    Prod.ext (by simp [ψ]) (by rw [map_nsmul, map_nsmul]; rfl)
  clear_value ψ
  refine (exists_theta_relation_over_field cartanForm_map_one k ψ.range (1, 0) n (2 ^ Fintype.card (Option ι)) (2 * R + 1)
    (fun b : Finset.Icc (-(R * 2 ^ n : ℤ)) (R * 2 ^ n) × _ => ((b.1 : ℤ), b.2))
    (fun a b => t b.1 * doubleThetaTranslate E θ N a b.2 (((b.1 : ℝ) / 2 ^ n) • w)) η (Real.exp (η - R / 2)) (fun i => reduceIntVector N (2 ^ n • y i))
    ⟨(1, 0), by clear * - hψ; simp [hψ]⟩ ?_ (by linarith) (Real.exp_pos _) (fun ⟨j, x⟩ => ?_) (fun σ hσ => ?_) (fun a ξ ⟨j₀, x⟩ j h => ?_)
    ?_ ?_).imp fun ξ ⟨hXiMem11, H⟩ => ⟨hXiMem11, fun j hj a => ?_⟩
  rotate_right
  · have := H (⟨j, Finset.mem_Icc.2 (abs_le.1 hj)⟩, reduceIntVector N (N • N' • a)) j ⟨(0, a), by clear * - hψ; simp [hψ]⟩
    simp only [shiftedTheta_cast T n0, f1, f2] at this
    simp only [shift_apply2 (augmentedCoords _), mul_left_comm (ξ _), ← Finset.mul_sum] at this
    exact (mul_eq_zero.1 ((mul_eq_zero.1 this).resolve_left (t0 _))).resolve_left (expTwoPiI_ne_zero _)
  · refine le_trans (Nat.card_le_card_of_injective (fun x => ⟨fun o => o.elim x.1.1 x.1.2, funext fun o => by
      cases o
      exacts [congrArg Prod.fst x.2, congrFun (congrArg Prod.snd x.2) _]⟩) fun x y h => ?_)
      ((ThetaMatrixArithmetic.covering_and_torsion_bounds (Option ι)).2 N n0)
    have := congrFun (congrArg Subtype.val h)
    exact Subtype.ext (Prod.ext (this none) (funext fun i => this (some i)))
  · induction x using sj with | _ x => ?_
    have le := h1.1 _ _ (fun a => t j * doubleThetaTranslate E θ N a (reduceIntVector N x) (((j : ℝ) / 2 ^ n) • w)) _ 0
      (le_zero_of_root_unity_multiples (y := t j • valClosure E θ N (((j : ℝ) / 2 ^ n) • w)) (sj fun a => by
        obtain ⟨z, c, hOneLeZ2, e⟩ := exists_root_unity_theta_rep T n0 (x + a)
        refine ⟨ThetaMatrixArithmetic.hIdem4 (logDeriv2 E (survives N a) (survives N x) / 2) * z, 2 * (N * N), c, by positivity, by
          rw [mul_pow, ThetaMatrixArithmetic.D.expTwoPiI_pairing_pow_eq_one E n0 n0, ← mul_assoc, pow_mul, hOneLeZ2, one_pow, one_mul], ?_⟩
        rw [shiftedTheta_cast T n0, shift_shift, ← scaledChar_add, Pi.smul_apply, e, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
        ring))
    obtain ⟨z, hz⟩ := Function.ne_iff.1 T.ne
    obtain ⟨a, ha⟩ := lo (((j : ℝ) / 2 ^ n) • w) z
    have ne : (fun a => t j * doubleThetaTranslate E θ N a (reduceIntVector N x) (((j : ℝ) / 2 ^ n) • w)) ≠ 0 := fun h => by
      rw [← hNormEq27 x, (mul_eq_zero.1 (congrFun h _)).resolve_left (t0 j), norm_zero, mul_zero] at ha
      exact hz (norm_le_zero_iff.1 ha)
    have s := (h1.2.1 _ _ (A j).1).1 _ (t0 j)
    exact ⟨le.1 (ht j), ne, (le.2 s.1 ne).2.trans (by rw [s.2, Nat.cast_zero, add_zero]; exact (A j).2)⟩
  · obtain ⟨u, b, H⟩ := G σ hσ N n0
    obtain ⟨U, hU⟩ := exists_linear_equiv_mod_two_mul_sq T n0 H
    let φ := ((LinearEquiv.refl _ (ZMod (2 * N ^ 2))).skewProd U
      (LinearMap.toSpanSingleton _ _ (reduceIntVector N (N' • N' • b)))).restrictScalars ℤ
    have hφ : ∀ (j : ℤ) x, φ (j, reduceIntVector N x) = ((j : ZMod _), reduceIntVector N ((j * N') • N' • b + u *ᵥ x)) := fun j x => by
      simp only [φ, LinearEquiv.restrictScalars_apply, LinearEquiv.skewProd_apply, LinearEquiv.refl_apply, hU,
        LinearMap.toSpanSingleton_apply, Int.cast_smul_eq_zsmul, map_add, mul_smul, natCast_zsmul, map_zsmul, add_comm]
    refine ⟨φ, ?_, U.toEquiv, Equiv.prodCongrRight fun j => U.toEquiv.trans (Equiv.addRight
      (((j : ℤ) : ZMod (2 * N ^ 2)) • reduceIntVector N (N' • N' • b))), fun ⟨j, x⟩ => ⟨rfl, ?_⟩⟩
    · rintro _ ⟨⟨i, z⟩, rfl⟩
      refine ⟨(i, i • b + u *ᵥ z), ?_⟩
      rw [hψ, hψ, hφ, mulVec_smul, mulVec_smul, smul_add, smul_add]
      congr 3
      ext l
      simp [hN]
      ring
    · induction x using sj with | _ x => ?_
      obtain ⟨s, hs⟩ := galois_shiftedTheta_transport T n0 H (j * N') x
      rw [show (((j * N' : ℤ) : ℝ) / N) = j / 2 ^ n by
        rw [hN]; push_cast; exact mul_div_mul_right _ _ (by positivity)] at hs
      refine ⟨σ (t j) * s / t j, sj fun a => ?_⟩
      change _ = _ * (t j * doubleThetaTranslate E θ N (U _) (φ (j, reduceIntVector N x)).2 (((j : ℝ) / 2 ^ n) • w))
      rw [map_mul, hs, hU, hφ, ← mul_assoc, ← mul_assoc, div_mul_cancel₀ _ (t0 j)]
  · induction x using sj with | _ x => ?_
    obtain ⟨-, a2, a3⟩ := ThetaMatrixArithmetic.translation_rules_hold ι E J
    have hNormTPos := norm_pos_iff.2 (t0 j₀)
    have := p1 ι E J _ (Real.exp η * ((∑ i, ‖ξ i‖) * ⨆ a, ‖t j₀ * doubleThetaTranslate E θ N a (reduceIntVector N x) (((j₀ : ℝ) / 2 ^ n) • w)‖))
      ((j₀ - j) / 2 ^ n) 0 w R (a3 _ (fun i => ξ i * t j₀) (fun i => doubleThetaTranslate E θ N (a i) (reduceIntVector N x)) fun i => a2 _ _ (a2 _ _ T.holomorphic))
      (fun z => ?_) ((eq_or_ne w 0).elim (by rintro rfl; simp [normSq2, logDeriv2]) fun h => (T.right_base_of_compatible_forms.pos w h).le) hw
      (fun i hi => ?_) _ ((hMemIccIff _).1 j₀.2)
    · simp only [zero_add, mul_assoc] at this
      exact this.trans_eq (by rw [sub_eq_add_neg, Real.exp_add]; ring)
    · rw [Finset.sum_mul, Finset.mul_sum]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
      rw [mul_assoc, norm_mul, mul_left_comm, norm_mul, doubleThetaTranslate, twistedTranslate, twistedTranslate, norm_mul, norm_mul, norm_expTwoPiI2, norm_expTwoPiI2, one_mul, one_mul]
      obtain ⟨c, hc⟩ := lo (((j₀ : ℝ) / 2 ^ n) • w) (z + _ + _)
      refine mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left hc hNormTPos.le).trans ?_) (norm_nonneg _)
      rw [mul_left_comm, ← hNormEq27 x, ← norm_mul]
      exact mul_le_mul_of_nonneg_left (Finite.le_ciSup (fun a => ‖t j₀ * doubleThetaTranslate E θ N a (reduceIntVector N x) _‖) _) (Real.exp_pos _).le
    · have e : ((j₀ : ℝ) - j) / 2 ^ n + i = (j₀ - j + 2 ^ n * i : ℤ) / 2 ^ n := by
        push_cast
        field_simp
      rw [e] at hi ⊢
      have := h (⟨_, (hMemIccIff _).2 hi⟩, reduceIntVector N x) ⟨(i, 0), by clear * - hψ; simp [hψ]⟩
      simp only [mul_left_comm (ξ _), ← Finset.mul_sum] at this
      simp only [zero_add, mul_assoc, mul_left_comm (ξ _), ← Finset.mul_sum]
      exact mul_eq_zero_of_right _ ((mul_eq_zero.1 this).resolve_left (t0 _))
  · classical
    refine ⟨Finset.univ.filter fun b => 2 ^ n ∣ (b.1 : ℤ) ∧ b.2 = 0, (Finset.card_le_card_of_injOn
      (t := Finset.Icc (-R : ℤ) R) (fun b => (b.1 : ℤ) / 2 ^ n) ?_ ?_).trans (by simp; omega), ?_⟩
    · rintro ⟨⟨_, h⟩, _⟩ hb
      obtain ⟨⟨i, rfl⟩, -⟩ := (Finset.mem_filter.1 hb).2
      have := (hMemIccIff _).1 h
      rw [Int.cast_mul, Int.cast_pow, Int.cast_two, mul_div_cancel_left₀ _ (by positivity)] at this
      simpa [← abs_le] using (show |i| ≤ R by exact_mod_cast this)
    · intro b hb c hc e
      have hb := (Finset.mem_filter.1 hb).2
      have hc := (Finset.mem_filter.1 hc).2
      exact Prod.ext (Subtype.ext ((Int.ediv_left_inj hb.1 hc.1).1 e)) (hb.2.trans hc.2.symm)
    · rintro ⟨j, x⟩ ⟨⟨i, z⟩, e⟩
      rw [hψ, Prod.mk.injEq, ZMod.intCast_eq_intCast_iff_dvd_sub] at e
      obtain ⟨e, rfl⟩ := e
      obtain ⟨c, hc⟩ := (ThetaMatrixArithmetic.ComponentCoverFromAction ThetaMatrixArithmetic.translation_rules_hold ι E J θ T).2.1 (AddSubgroup.zmultiples (N' • z))
        (((j : ℝ) / 2 ^ n) • w) _ (AddSubgroup.mem_zmultiples _)
      refine ⟨(j, 0), Finset.mem_filter.2 ⟨Finset.mem_univ _, (dvd_sub_left (dvd_mul_right _ i)).1
        (Dvd.dvd.trans ⟨2 * N' * N, by rw [hN]; push_cast; ring⟩ e), rfl⟩,
        ThetaMatrixArithmetic.hIdem4 (logDeriv2 E (augmentedCoords (N' • z)) (((j : ℝ) / 2 ^ n) • w) / 2) * c, fun l => ?_⟩
      rw [← map_zero (reduceIntVector N), ← smul_zero (A := ι → ℤ) N]
      simp only [shiftedTheta_cast T n0, f1, f2]
      rw [shift_apply2 (augmentedCoords _), shift_apply2 (augmentedCoords 0), show augmentedCoords (0 : ι → ℤ) = 0 from funext fun _ => Int.cast_zero, hc,
        show ∀ p, logDeriv2 E 0 p = 0 from fun _ => zero_dotProduct _, zero_div, expTwoPiI_zero, add_zero]
      · ring
      · rintro _ ⟨m, rfl⟩
        refine ⟨y l ⬝ᵥ E *ᵥ (m • z), ?_⟩
        simp only [logDeriv2, survives, augmentedCoords, dotProduct, mulVec, map_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
        simp only [nsmul_eq_mul]
        push_cast
        exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by field_simp
  · have d1 : (1 : ℝ) ≤ Module.finrank ℚ k := by exact_mod_cast Module.finrank_pos
    have hLogNonneg : 0 ≤ Real.log (R + 1) := Real.log_nonneg (by simp)
    have l1 : Real.log (2 * (2 * R + 1 : ℕ) + 1) ≤ 2 + Real.log (R + 1) := by
      rw [Real.log_le_iff_le_exp (by positivity), Real.exp_add, Real.exp_log (by positivity)]
      push_cast
      nlinarith [Real.quadratic_le_exp_of_nonneg zero_le_two, Nat.cast_nonneg (α := ℝ) R]
    rw [Real.log_exp]
    push_cast at num l1 ⊢
    have v0 : (0 : ℝ) ≤ 2 ^ Fintype.card (Option ι) * Module.finrank ℚ k := by positivity
    nlinarith [mul_le_mul_of_nonneg_left l1 v0, mul_nonneg v0 hLogNonneg, mul_nonneg v0 (sub_nonneg.2 weight),
      mul_nonneg (sub_nonneg.2 d1) (add_nonneg (zero_le_one.trans weight) hLogNonneg)]
end MixedShimura2.MixedArithmeticBounds
end
section
namespace MixedShimura2.MixedArithmeticBounds
open Matrix
open ThetaMatrixArithmetic (logDeriv2 normSq2 ArithmeticCompatibleForms Std queryKey IntLatticeEnd Small2)
theorem bounded_lie_generators_exist : PenalizedGeneratorBounds := by
  intro ι _ _ R₀ hB₀ β
  have hDimBound8 : Module.finrank ℚ (Matrix ι ι ℚ) ≤ GrowthBounds.E 1 R₀ := (GrowthBounds.le_E_succ_of_Le (k := 0) hB₀ (by repeat' first | (apply GrowthBounds.Le.parameterCoord; with_reducible assumption) | (apply GrowthBounds.Le.of_le_E_mono; with_reducible assumption; decide) | (apply GrowthBounds.Le.of_nat2; decide) | (with_reducible first | apply GrowthBounds.Le.add | apply GrowthBounds.Le.mul | apply GrowthBounds.Le.pow | apply GrowthBounds.Le.factorial3 | apply GrowthBounds.Le.card_fin2 | apply GrowthBounds.Le.card_sum2 | apply GrowthBounds.Le.card_prod2 | apply GrowthBounds.Le.card_option2 | apply GrowthBounds.Le.card_subtype2 | apply GrowthBounds.Le.card_fun3 | apply GrowthBounds.Le.survives)))
  have hDimLe12 : Module.finrank ℚ (Matrix (ι × Fin 2) (ι × Fin 2) ℚ) + 1 ≤ GrowthBounds.E 1 R₀ := (GrowthBounds.le_E_succ_of_Le (k := 0) hB₀ (by repeat' first | (apply GrowthBounds.Le.parameterCoord; with_reducible assumption) | (apply GrowthBounds.Le.of_le_E_mono; with_reducible assumption; decide) | (apply GrowthBounds.Le.of_nat2; decide) | (with_reducible first | apply GrowthBounds.Le.add | apply GrowthBounds.Le.mul | apply GrowthBounds.Le.pow | apply GrowthBounds.Le.factorial3 | apply GrowthBounds.Le.card_fin2 | apply GrowthBounds.Le.card_sum2 | apply GrowthBounds.Le.card_prod2 | apply GrowthBounds.Le.card_option2 | apply GrowthBounds.Le.card_subtype2 | apply GrowthBounds.Le.card_fun3 | apply GrowthBounds.Le.survives)))
  have hCardLe61 : Fintype.card (ι × Fin 2) ≤ GrowthBounds.E 1 R₀ := (GrowthBounds.le_E_succ_of_Le (k := 0) hB₀ (by repeat' first | (apply GrowthBounds.Le.parameterCoord; with_reducible assumption) | (apply GrowthBounds.Le.of_le_E_mono; with_reducible assumption; decide) | (apply GrowthBounds.Le.of_nat2; decide) | (with_reducible first | apply GrowthBounds.Le.add | apply GrowthBounds.Le.mul | apply GrowthBounds.Le.pow | apply GrowthBounds.Le.factorial3 | apply GrowthBounds.Le.card_fin2 | apply GrowthBounds.Le.card_sum2 | apply GrowthBounds.Le.card_prod2 | apply GrowthBounds.Le.card_option2 | apply GrowthBounds.Le.card_subtype2 | apply GrowthBounds.Le.card_fun3 | apply GrowthBounds.Le.survives)))
  set n := Fintype.card ι with hn
  set m := Module.finrank ℚ (Matrix (ι × Fin 2) (ι × Fin 2) ℚ) + 1 with hm
  set K := Fintype.card (ι × Fin 2) with hK
  refine ⟨Module.finrank ℚ (Matrix ι ι ℚ) * m, 3 * (K.factorial * (1 + m * (n * n + 1)) ^ K) + K, (GrowthBounds.le_E_succ_of_Le (k := 1) hB₀ (by repeat' first | (apply GrowthBounds.Le.parameterCoord; with_reducible assumption) | (apply GrowthBounds.Le.of_le_E_mono; with_reducible assumption; decide) | (apply GrowthBounds.Le.of_nat2; decide) | (with_reducible first | apply GrowthBounds.Le.add | apply GrowthBounds.Le.mul | apply GrowthBounds.Le.pow | apply GrowthBounds.Le.factorial3 | apply GrowthBounds.Le.card_fin2 | apply GrowthBounds.Le.card_sum2 | apply GrowthBounds.Le.card_prod2 | apply GrowthBounds.Le.card_option2 | apply GrowthBounds.Le.card_subtype2 | apply GrowthBounds.Le.card_fun3 | apply GrowthBounds.Le.survives))),
    (GrowthBounds.le_E_succ_of_Le (k := 1) hB₀ (by repeat' first | (apply GrowthBounds.Le.parameterCoord; with_reducible assumption) | (apply GrowthBounds.Le.of_le_E_mono; with_reducible assumption; decide) | (apply GrowthBounds.Le.of_nat2; decide) | (with_reducible first | apply GrowthBounds.Le.add | apply GrowthBounds.Le.mul | apply GrowthBounds.Le.pow | apply GrowthBounds.Le.factorial3 | apply GrowthBounds.Le.card_fin2 | apply GrowthBounds.Le.card_sum2 | apply GrowthBounds.Le.card_prod2 | apply GrowthBounds.Le.card_option2 | apply GrowthBounds.Le.card_subtype2 | apply GrowthBounds.Le.card_fun3 | apply GrowthBounds.Le.survives))), fun E J X P S hX hs => ?_⟩
  clear β hDimBound8 hDimLe12 hCardLe61 hB₀
  obtain ⟨f, h1, h2⟩ := exists_finrank_spanning_family {x | x ∈ IntLatticeEnd J ∧ ∃ z : Matrix ι ι ℤ, x = queryKey z ∧ ∀ i j, (|z i j| : ℝ) ≤ X}
    ⟨show queryKey 0 ∈ IntLatticeEnd J from mem_commutant_iff_real.2 (by simp), 0, rfl, by simpa using fun _ _ => hX⟩
  choose h3 φ h4 h5 using h1
  obtain rfl : f = fun i => queryKey (φ i) := funext h4
  let t := fun i => antiDiagBlock (φ i) (E * (φ i)ᵀ * E)
  have hF : (0 : ℤ) ≤ ⌊X⌋ := Int.floor_nonneg.2 hX
  have h6 : ∀ i p q, |t i p q| ≤ (n * n + 1) * ⌊X⌋ := fun i ⟨a, p⟩ ⟨b, q⟩ => by
    have h7 : ∀ a b, |φ i a b| ≤ ⌊X⌋ := fun a b => Int.le_floor.2 (by exact_mod_cast h5 i a b)
    have hTwoLeCube : ∀ (A B : Matrix ι ι ℤ) (x y : ℤ), (∀ a b, |A a b| ≤ x) → (∀ a b, |B a b| ≤ y) → ∀ a b,
        |(A * B) a b| ≤ n * (x * y) := fun A B x y hA hB a b => by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_card_nsmul _ _ (x * y) fun c _ => ?_).trans_eq (by simp [hn]))
      rw [abs_mul]
      exact mul_le_mul (hA _ _) (hB _ _) (abs_nonneg _) ((abs_nonneg _).trans (hA a c))
    have hIntBound3 := hTwoLeCube _ _ _ _ (hTwoLeCube _ (φ i)ᵀ _ _ S.2 fun a b => h7 b a) S.2 a b
    have hFloorNonneg : (0 : ℤ) ≤ n * n * ⌊X⌋ := by positivity
    fin_cases p <;> fin_cases q
    · exact abs_zero.trans_le (by positivity)
    · exact (h7 a b).trans (by linarith)
    · exact hIntBound3.trans (by linarith)
    · exact abs_zero.trans_le (by positivity)
  have h7 : ∀ i (e : Fin m), _ := fun i e => cayley_transform_properties (t := ((e : ℕ) + 1 : ℤ) • t i) (rowSchedule_compat P)
    (by rw [transpose_smul, smul_mul_assoc, mul_smul_comm, ← smul_neg, (antiDiag_lie_and_commutes P S (h3 i)).1])
    (mem_commutant_iff_real.2 (by rw [map_zsmul, smul_mul_assoc, mul_smul_comm, mem_commutant_iff_real.1 (antiDiag_lie_and_commutes P S (h3 i)).2]))
  have hTwoLeCube : ∀ i (e : Fin m), _ := fun i e => cayley_entry_bound (t := ((e : ℕ) + 1 : ℤ) • t i) (Y := 1 + m * ((n * n + 1) * ⌊X⌋))
    (le_add_of_nonneg_right (by positivity)) fun p q => by
      rw [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
      refine (abs_sub _ _).trans (add_le_add (by rw [Matrix.one_apply]; split_ifs <;> simp) ?_)
      rw [abs_mul]
      exact mul_le_mul (by have := e.2; rw [abs_of_nonneg (by positivity)]; omega) (h6 i p q) (abs_nonneg _) (by positivity)
  have hIntBound3 : ∀ z : ℤ, |z| ≤ 3 * (K.factorial * (1 + m * ((n * n + 1) * ⌊X⌋)) ^ K) →
      |(z : ℝ)| ≤ (X + 2) ^ (3 * (K.factorial * (1 + m * (n * n + 1)) ^ K) + K) := fun z hz => by
    have hz : |(z : ℝ)| ≤ 3 * (K.factorial * (1 + m * ((n * n + 1) * ⌊X⌋)) ^ K) := by exact_mod_cast hz
    have a1 : (1 + m * ((n * n + 1) * ⌊X⌋) : ℝ) ≤ (1 + m * (n * n + 1)) * (X + 2) := by
      have : (m * (n * n + 1) : ℝ) * ⌊X⌋ ≤ m * (n * n + 1) * (X + 2) :=
        mul_le_mul_of_nonneg_left ((Int.floor_le X).trans (by linarith)) (by positivity)
      linarith
    have a2 : ∀ a : ℕ, (a : ℝ) ≤ (X + 2) ^ a := fun a =>
      le_trans (by exact_mod_cast Nat.lt_two_pow_self.le) (pow_le_pow_left₀ zero_le_two (by linarith) a)
    have a3 : (0 : ℝ) ≤ ⌊X⌋ := by exact_mod_cast hF
    rw [pow_add]
    refine hz.trans (le_trans ?_ (mul_le_mul_of_nonneg_right (a2 _) (by positivity)))
    push_cast
    rw [mul_assoc, mul_assoc, ← mul_pow]
    gcongr
  refine ⟨fun l => (1 + ((l.modNat : ℕ) + 1 : ℤ) • t l.divNat) * (1 - ((l.modNat : ℕ) + 1 : ℤ) • t l.divNat).adjugate,
    fun l => (1 - ((l.modNat : ℕ) + 1 : ℤ) • t l.divNat).det.natAbs, fun l => ⟨⟨Int.natAbs_pos.2 (h7 _ _).1,
      by rw [Int.natCast_natAbs, sq_abs]; exact (h7 _ _).2.1, (h7 _ _).2.2⟩,
      by rw [Nat.cast_natAbs, Int.cast_abs]; exact hIntBound3 _ (hTwoLeCube _ _).2.1,
      mem_commutant_iff_real.2 ((quadrantBlock_left_mul J _ 0 1).symm.trans ((congrArg (quadrantBlock · 0 1) (mem_commutant_iff_real.1 (h7 _ _).2.2)).trans (quadrantBlock_right_mul J _ 0 1))),
      fun p q => hIntBound3 _ ((hTwoLeCube _ _).2.2 p q)⟩, hs.trans (h2.trans (Submodule.span_le.2 ?_))⟩
  rintro _ ⟨i, rfl⟩
  let z : Matrix (ι × Fin 2) (ι × Fin 2) ℤ →+* Matrix (ι × Fin 2) (ι × Fin 2) ℚ := (Int.castRingHom ℚ).mapMatrix
  have hd : ∀ e : Fin m, (((1 - ((e : ℕ) + 1 : ℤ) • t i).det : ℤ) : ℚ) ≠ 0 := fun e => Int.cast_ne_zero.2 (h7 i e).1
  obtain ⟨c, hc⟩ := mem_span_of_eigen_relations (z (t i))
    (fun e : Fin m => (((1 - ((e : ℕ) + 1 : ℤ) • t i).det : ℤ) : ℚ)⁻¹ • z (1 - ((e : ℕ) + 1 : ℤ) • t i).adjugate)
    (fun e => (((e : ℕ) + 1 : ℤ) : ℚ)⁻¹) (fun e e' h => Fin.ext (by simpa using h)) (fun e => by positivity) fun e => by
      have := congrArg z (mul_adjugate (1 - ((e : ℕ) + 1 : ℤ) • t i))
      rw [map_mul, map_sub, map_zsmul, map_zsmul, map_one] at this
      exact cayley_inverse_identity _ _ _ _ (by positivity) (hd e) this
  have : queryKey (φ i) = ∑ e : Fin m, (c e * (((1 - ((e : ℕ) + 1 : ℤ) • t i).det : ℤ) : ℚ)⁻¹ / 2) •
      queryKey (upperRightBlock ((1 + ((e : ℕ) + 1 : ℤ) • t i) * (1 - ((e : ℕ) + 1 : ℤ) • t i).adjugate)) := by
    ext a b
    refine (congrFun₂ hc (a, 0) (b, 1)).trans ?_
    rw [Matrix.sum_apply, Matrix.sum_apply]
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [(hTwoLeCube i e).1]
    simp only [z, queryKey, upperRightBlock, Matrix.smul_apply, Matrix.sub_apply, Matrix.map_apply, of_apply, RingHom.mapMatrix_apply, smul_eq_mul, eq_intCast,
      Matrix.one_apply_ne (show ((a, 0) : ι × Fin 2) ≠ (b, 1) by simp)]
    push_cast
    ring
  show queryKey (φ i) ∈ _
  rw [this]
  exact Submodule.sum_mem _ fun e _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨finProdFinEquiv (i, e), by
    have := finProdFinEquiv.symm_apply_apply (i, e)
    simp only [show (finProdFinEquiv (i, e)).divNat = i from congrArg Prod.fst this,
      show (finProdFinEquiv (i, e)).modNat = e from congrArg Prod.snd this]⟩)
end MixedShimura2.MixedArithmeticBounds
end
section
namespace MixedShimura2.MixedArithmeticBounds
open Matrix Complex NumberField MixedShimura2.Special2
open ThetaMatrixArithmetic (logDeriv2 normSq2 augmentedCoords survives twistedTranslate thetaChar reduce2)
theorem explicit_bound_of_paired_row_product (f1 : ThetaMatrixArithmetic.pairedRowProduct) : ThetaFieldDegreeBound := by
  intro ι _ _ R₀ hB₀ β
  refine ⟨3 * (Fintype.card ι * Fintype.card ι + Fintype.card ι + 1), (GrowthBounds.le_E_succ_of_Le (k := 0) hB₀ (by repeat' first | (apply GrowthBounds.Le.parameterCoord; with_reducible assumption) | (apply GrowthBounds.Le.of_le_E_mono; with_reducible assumption; decide) | (apply GrowthBounds.Le.of_nat2; decide) | (with_reducible first | apply GrowthBounds.Le.add | apply GrowthBounds.Le.mul | apply GrowthBounds.Le.pow | apply GrowthBounds.Le.factorial3 | apply GrowthBounds.Le.card_fin2 | apply GrowthBounds.Le.card_sum2 | apply GrowthBounds.Le.card_prod2 | apply GrowthBounds.Le.card_option2 | apply GrowthBounds.Le.card_subtype2 | apply GrowthBounds.Le.card_fun3 | apply GrowthBounds.Le.survives))), fun E J θ k _ w N T h hσ => ?_⟩
  clear β hB₀
  classical
  haveI : NeZero (2 * N ^ 2) := ⟨by positivity⟩
  let G : (ι → ℤ) → (ι → ℤ) → ℂ := fun y b => ThetaMatrixArithmetic.hIdem4 (logDeriv2 E (survives N y) (survives N b) / 2) * twistedTranslate E (survives N (b + y)) θ w
  let F : (ι → ι → ZMod (2 * N ^ 2)) × (ι → ZMod (2 * N ^ 2)) → (ι → Fin N) → ℂ := fun p a =>
    G ((of fun i j => ((p.1 i j).cast : ℤ)) *ᵥ fun i => ((a i : ℕ) : ℤ)) fun i => (p.2 i).cast
  obtain ⟨k', h1, h2, h3, h4⟩ := f1 k _ (fun p : (ι → Fin N) × (ι → Fin N) => valClosure E θ N w p.1 / valClosure E θ N w p.2)
    (insert 0 (Finset.univ.image fun p q => F p q.1 / F p q.2)) fun σ hk => by
      obtain ⟨u, b, H, -⟩ := hσ σ hk
      obtain ⟨s, hs⟩ := H N
      rw [Int.cast_natCast, div_self (Nat.cast_ne_zero.2 h.ne'), one_smul, one_smul] at hs
      have e : ∀ a, σ (valClosure E θ N w a) = s / ThetaMatrixArithmetic.hIdem4 (logDeriv2 E (augmentedCoords b) w / 2) * F (fun i j => u i j, reduce2 N (N • b)) a := fun a => by
        have e1 := congrFun (shift_shift (E := E) (survives N (N • b)) (survives N (u *ᵥ fun i => ((a i : ℕ) : ℤ))) θ) w
        have r1 : reduce2 N (u *ᵥ fun i => ((a i : ℕ) : ℤ)) =
            reduce2 N ((of fun i j => ((u i j : ZMod (2 * N ^ 2)).cast : ℤ)) *ᵥ fun i => ((a i : ℕ) : ℤ)) := funext fun i => by
          simp only [reduce2, mulVec, dotProduct, Int.cast_sum, Int.cast_mul, of_apply, ZMod.intCast_zmod_cast]
        have r2 : reduce2 N (N • b) = reduce2 N fun i => (reduce2 N (N • b) i).cast := funext fun i => (ZMod.intCast_zmod_cast _).symm
        rw [← scaledChar_add, expPhase_congr_mod h r1 r2, shift_congr_mod T h (a := N • b + u *ᵥ fun i => ((a i : ℕ) : ℤ)) (a' := (fun i => (reduce2 N (N • b) i).cast) +
          (of fun i j => ((u i j : ZMod (2 * N ^ 2)).cast : ℤ)) *ᵥ fun i => ((a i : ℕ) : ℤ)) (funext fun i =>
            (Int.cast_add _ _).trans ((congrArg₂ (· + ·) (congrFun r2 i) (congrFun r1 i)).trans (Int.cast_add _ _).symm)),
          scaledChar_smul_self h] at e1
        rw [valClosure, hs, div_mul_eq_mul_div, mul_div_assoc]
        exact congrArg _ (eq_div_of_mul_eq (expTwoPiI_ne_zero _) ((mul_comm _ _).trans e1))
      simp only [map_div₀, e]
      by_cases h0 : s / ThetaMatrixArithmetic.hIdem4 (logDeriv2 E (augmentedCoords b) w / 2) = 0
      · exact Finset.mem_insert.2 (.inl (funext fun q => by simp [h0]))
      · exact Finset.mem_insert_of_mem (Finset.mem_image.2 ⟨_, Finset.mem_univ _, funext fun q => (mul_div_mul_left _ _ h0).symm⟩)
  refine ⟨k', h1, h2, h3.trans (Nat.mul_le_mul_left _ ((Finset.card_insert_le _ _).trans
    ((Nat.succ_le_succ Finset.card_image_le).trans ?_))), fun i j => h4 (i, j)⟩
  simp only [Finset.card_univ, Fintype.card_prod, Fintype.card_fun, ZMod.card, ← pow_mul, ← pow_add]
  rw [pow_mul, pow_succ ((N + 2) ^ 3)]
  have h5 : 2 * N ^ 2 ≤ (N + 2) ^ 3 := by nlinarith [Nat.zero_le (N ^ 3)]
  have h6 := Nat.pow_le_pow_left h5 (Fintype.card ι * Fintype.card ι + Fintype.card ι)
  have h7 : 0 < ((N + 2) ^ 3) ^ (Fintype.card ι * Fintype.card ι + Fintype.card ι) := by positivity
  have hTwoLeCube : 2 ≤ (N + 2) ^ 3 := by nlinarith [Nat.zero_le (N ^ 3), Nat.zero_le (N ^ 2)]
  exact (Nat.add_le_add h6 h7).trans ((mul_two _).ge.trans (Nat.mul_le_mul_left _ hTwoLeCube))
end MixedShimura2.MixedArithmeticBounds
end
section
namespace MixedShimura2.MixedArithmeticBounds
open Matrix Complex NumberField MixedShimura2.Special2
open ThetaMatrixArithmetic (logDeriv2 normSq2 augmentedCoords survives twistedTranslate thetaChar ArithmeticCompatibleForms Std riemannQuarticRelation cellsFromWires IsRat queryKey realMatrix IntLatticeEnd Small2 reduce2)
theorem assemble_theta_field_bounds (h0 : GlobalSections2) (h1 : HeightAxioms) (n1 : ThetaHeightQuadraticStatement) (neg_one_zpow_mul_self3 : ApproximateQuadraticFormPrinciple) (nz : ThetaNonvanishing4) (hRelStep2 : hProductNonneg2) (complement_mul_add : ThetaLinearRelationStatement) (theta_structure_properties : ThetaStructureProperties) : ThetaTranslationBoundStatement := by
  intro ι _ _ M r hrM M0 R₀ hB₀ β β' hBetaRel
  obtain ⟨c₁, hDimBound8, n1⟩ := n1 ι M hrM M0 R₀ hB₀ β β'
  obtain ⟨A, hDimLe12, hA⟩ : ∃ A : ℕ, A ≤ GrowthBounds.E 1 R₀ ∧ c₁ ≤ A := ⟨_, le_rfl, hDimBound8⟩
  obtain ⟨c₂, hCardLe61, complement_mul_add⟩ := complement_mul_add ι R₀ hB₀ β
  obtain ⟨c₃, hc3Le, rel⟩ := SeminormKernelLattice.seminorm_kernel_small_generators r R₀ hB₀ hBetaRel
  obtain ⟨η, hη⟩ : ∃ η : ℕ → ℕ, η = fun x => 1 + 2 * (A * (x + 1)) + x := ⟨_, rfl⟩
  obtain ⟨R, hR⟩ : ∃ R : ℕ → ℕ, R = fun x => (c₂ * x * (η x + 4) + 2) ^ 2 := ⟨_, rfl⟩
  obtain ⟨N', hN⟩ : ∃ N' : ℕ → ℕ, N' = fun x => M * (2 * (4 * R x + 3)) := ⟨_, rfl⟩
  obtain ⟨Q, hQ⟩ : ∃ Q : ℕ → ℕ, Q = fun x => (60 * R x * (Fintype.card ι ^ 3 * x) + 1) * N' x := ⟨_, rfl⟩
  obtain ⟨Y, hY⟩ : ∃ Y : ℕ → ℕ, Y = fun x => R x * N' x * Q x ^ Fintype.card ι + η x := ⟨_, rfl⟩
  obtain ⟨c, hcLe, hc⟩ := HasBoundedComplexity.real_ceiling_bound (k := 1) hB₀ (f := fun x => (Y x + 1) ^ c₃ + Y x) (by subst hY hQ hN hR hη; beta_reduce; repeat' first | (with_reducible first | exact MixedShimura2.HasBoundedComplexity.id2 | apply MixedShimura2.HasBoundedComplexity.const | apply MixedShimura2.HasBoundedComplexity.add | apply MixedShimura2.HasBoundedComplexity.mul | apply MixedShimura2.HasBoundedComplexity.pow) | (apply GrowthBounds.Le.parameterCoord; with_reducible assumption) | (apply GrowthBounds.Le.of_le_E_mono; with_reducible assumption; decide) | (apply GrowthBounds.Le.of_nat2; decide) | (with_reducible first | apply GrowthBounds.Le.add | apply GrowthBounds.Le.mul | apply GrowthBounds.Le.pow | apply GrowthBounds.Le.factorial3 | apply GrowthBounds.Le.card_fin2 | apply GrowthBounds.Le.card_sum2 | apply GrowthBounds.Le.card_prod2 | apply GrowthBounds.Le.card_option2 | apply GrowthBounds.Le.card_subtype2 | apply GrowthBounds.Le.card_fun3 | apply GrowthBounds.Le.survives))
  refine ⟨c, hcLe, fun E J θ g k _ X v T hTSpec hGlConj hE dX hBound hCoeffEst hX hv lo G => IsTranslationBound.mono ?_ (hc X ((Nat.cast_nonneg _).trans dX))⟩
  clear β β' hBetaRel hDimBound8 hDimLe12 hCardLe61 hc3Le hcLe hB₀
  have hLeCeil := Nat.le_ceil X
  replace hη := congrFun hη ⌈X⌉₊
  replace hR := congrFun hR ⌈X⌉₊
  replace hN := congrFun hN ⌈X⌉₊
  replace hQ := congrFun hQ ⌈X⌉₊
  replace hY := congrFun hY ⌈X⌉₊
  beta_reduce at *
  clear hc
  generalize η ⌈X⌉₊ = η at *
  generalize R ⌈X⌉₊ = R at *
  generalize N' ⌈X⌉₊ = N' at *
  generalize Q ⌈X⌉₊ = Q at *
  generalize Y ⌈X⌉₊ = Y at *
  generalize ⌈X⌉₊ = x at *
  have hRPos : 0 < R := hR ▸ by positivity
  have hPos13 : 0 < N' := hN ▸ by positivity
  have hQPos : 0 < Q := hQ ▸ by positivity
  have p0 : ∀ {P}, HasBoundedAnnihilatingPolynomial (valClosure E θ M P) → 0 ≤ projectiveHeight (valClosure E θ M P) := fun ⟨t, h⟩ =>
    ((h0.1 _ _).1 t h).2.trans_eq ((h0.1 _ _).1 t h).1.symm
  obtain ⟨𝒜, a1, a2, a3⟩ := n1 E J θ g T hTSpec hGlConj hCoeffEst
  have hC : c₁ * (projectiveHeight (valClosure E θ M 0) + 1) ≤ A * (x + 1) :=
    mul_le_mul hA (by linarith) (by linarith [p0 hCoeffEst]) (Nat.cast_nonneg _)
  have C0 : (0 : ℝ) ≤ A * (x + 1) := by positivity
  have x0 : (0 : ℝ) ≤ x := Nat.cast_nonneg _
  replace hη : (η : ℝ) = 1 + 2 * (A * (x + 1)) + x := by exact_mod_cast hη
  obtain ⟨B, hyPolar, hB⟩ := neg_one_zpow_mul_self3 𝒜 (fun P => projectiveHeight (valClosure E θ M P)) _ (fun P => p0 ((a1 _).1 P.2)) fun P P' =>
    ((a3 _ P.2).2 _ P'.2).trans hC
  have hBZero : ∀ (l : ι → ℤ) y, B ⟨augmentedCoords l, a2 l⟩ y = 0 := fun l y => by
    suffices B ⟨augmentedCoords l, a2 l⟩ ⟨augmentedCoords l, a2 l⟩ = 0 by simpa [this] using hCauchy3 hyPolar (fun x => (hB x).1) ⟨augmentedCoords l, a2 l⟩ y
    refine ((hB _).1.eq_or_lt.resolve_right fun h => ?_).symm
    obtain ⟨t, ht⟩ := exists_nat_gt (η / B ⟨augmentedCoords l, a2 l⟩ ⟨augmentedCoords l, a2 l⟩)
    have e : (⟨augmentedCoords (t • l), a2 _⟩ : 𝒜) = t • ⟨augmentedCoords l, a2 l⟩ := Subtype.ext (funext fun i => by simp [augmentedCoords])
    have b1 := (abs_le.1 (hB ⟨augmentedCoords (t • l), a2 _⟩).2).2
    have b2 := ((h1.1 _ _ (valClosure E θ M (augmentedCoords (t • l))) _ 0 (le_zero_of_root_unity_multiples fun a => by
      obtain ⟨z, c, hOneLeZ2, e⟩ := exists_root_unity_theta_rep T M0 (M • t • l + fun i => ((a i : ℕ) : ℤ))
      refine ⟨ThetaMatrixArithmetic.hIdem4 (logDeriv2 E (survives M fun i => (a i : ℕ)) (survives 1 (t • l)) / 2) * z, 2 * (M * 1), c, by positivity, by
        rw [mul_pow, ThetaMatrixArithmetic.D.expTwoPiI_pairing_pow_eq_one E M0 one_pos, mul_one, hOneLeZ2, one_mul], ?_⟩
      rw [mul_assoc, ← e 0, scaledChar_add, scaledChar_smul_self M0, survives_one2]
      simp [valClosure, twistedTranslate, logDeriv2, expTwoPiI_zero])).2 hCoeffEst (ne_zero_and_algebraic_multiple ((a1 _).1 (a2 _))).1).2
    rw [div_lt_iff₀ h] at ht
    nth_rw 1 2 [e] at b1
    simp only [map_nsmul, LinearMap.smul_apply, nsmul_eq_mul, Nat.cast_zero, add_zero] at b1 b2
    nlinarith [mul_le_mul_of_nonneg_right (show (t : ℝ) ≤ t * t by exact_mod_cast Nat.le_mul_self t) h.le]
  obtain ⟨φ, hφ⟩ : ∃ φ : (Fin r → ℤ) →ₗ[ℤ] 𝒜, ∀ n, (φ n : ι → ℝ) = v *ᵥ augmentedCoords n :=
    ⟨Fintype.linearCombination ℤ fun j => ⟨vᵀ j, (a1 _).2 (hv j).1⟩, fun n => funext fun i => by
      simp [Fintype.linearCombination_apply, mulVec, dotProduct, augmentedCoords, mul_comm]⟩
  have tor : ∀ n (e : ℕ) a, 0 < e → e • (v *ᵥ augmentedCoords n) = augmentedCoords a → √(B (φ n) (φ n)) = 0 := fun n e a e0 h => by
    have := hBZero a (φ n)
    rw [show (⟨augmentedCoords a, a2 a⟩ : 𝒜) = e • φ n from Subtype.ext (h.symm.trans (by rw [← hφ]; rfl)), map_nsmul, LinearMap.smul_apply,
      smul_eq_zero] at this
    rw [this.resolve_left e0.ne', Real.sqrt_zero]
  have hSmallApprox : ∀ n, √(B (φ n) (φ n)) * Y < 1 → ∃ (e : ℕ) (a : ι → ℤ), 0 < e ∧ e ≤ Y ∧ e • (v *ᵥ augmentedCoords n) = augmentedCoords a := by
    intro n hn
    obtain ⟨q, l, q0, hqLe, hq⟩ := simultaneous_integer_approximation (v *ᵥ augmentedCoords n) hQPos
    refine ⟨q, -l, q0, hqLe.trans (hY ▸ (Nat.le_mul_of_pos_left _ (by positivity)).trans (Nat.le_add_right _ _)), ?_⟩
    obtain ⟨c1, c2, hWExists⟩ := theta_structure_properties ι E J θ T
    obtain ⟨W, hW⟩ := hWExists ((N' : ℝ) • ((q : ℝ) • v *ᵥ augmentedCoords n + augmentedCoords l))
    by_contra ne
    obtain ⟨y, hy⟩ := c2 (nz ι E J θ g T hTSpec) W (4 * R + 3) hW.1.1 (by
      rintro rfl
      refine ne ?_
      rw [← Nat.cast_smul_eq_nsmul ℝ, eq_neg_of_add_eq_zero_left ((smul_eq_zero.1 hW.1.2.2).resolve_left (by positivity))]
      exact funext fun i => (Int.cast_neg _).symm)
    have hApplied := complement_mul_add E J θ k η N' R ((N' : ℝ) • ((q : ℝ) • v *ᵥ augmentedCoords n + augmentedCoords l)) (fun i => M • y i) T hPos13 (by linarith) ?_
      (fun σ hσ N hPos13 => ?_) (fun N hPos13 hTranslate t ht => ?_) (fun P z => ?_) ?_
    · obtain ⟨ξ, hXiMem11, h⟩ := hRelStep2 ι E J _ _ (nsmulAddMonoidHom N').range N' _ W hPos13 (fun a => ⟨a, rfl⟩)
        (fun i => (ThetaMatrixArithmetic.translation_rules_hold ι E J).2.1 _ _ T.holomorphic) hW fun m => (hApplied m).imp fun ξ h => ⟨h.1, by
          rintro j hj _ ⟨a, rfl⟩
          exact h.2 j (hj.trans (le_mul_of_one_le_left (by positivity) (by exact_mod_cast hRPos))) a⟩
      exact hXiMem11 (hy ξ (by simpa only [hN, survives_mul_nsmul M0] using h))
    · have b := quadratic_form_le_card_cube hE (fun i j => (hBound i j).trans hLeCeil) (b := 1 / (60 * R * (Fintype.card ι ^ 3 * x) + 1))
        (w := (N' : ℝ) • ((q : ℝ) • v *ᵥ augmentedCoords n + augmentedCoords l)) fun i => by
          rw [Pi.smul_apply, smul_eq_mul, abs_mul, Nat.abs_cast, le_div_iff₀ (by positivity)]
          refine le_of_eq_of_le ?_ (hq i)
          rw [hQ]
          push_cast
          ring
      refine (mul_le_mul_of_nonneg_left b (by positivity)).trans ?_
      rw [← mul_assoc, div_pow, one_pow, mul_one_div, div_le_one (by positivity)]
      nlinarith [show (0 : ℝ) ≤ 60 * R * (Fintype.card ι ^ 3 * x) by positivity]
    · obtain ⟨u, c, h⟩ := G σ hσ N hPos13 n
      refine ⟨u, (q : ℤ) • c + (u *ᵥ l - l), ?_⟩
      simpa [show augmentedCoords (0 : ι → ℤ) = 0 from funext fun _ => Int.cast_zero, -nsmul_eq_mul, -zsmul_eq_mul, -smul_add] using
        c1 N σ u _ _ hPos13 (c1 N σ u _ c hPos13 h q l) N' 0
    · have e : (t : ℝ) • (N' : ℝ) • ((q : ℝ) • v *ᵥ augmentedCoords n + augmentedCoords l) = (t • N' • (q • φ n + ⟨augmentedCoords l, a2 l⟩) : 𝒜) := by
        simp [← hφ, Rat.cast_smul_eq_qsmul, Nat.cast_smul_eq_nsmul, -nsmul_eq_mul]
      rw [e]
      refine ((a3 _ (Subtype.prop _)).1 N hPos13 ((hN ▸ dvd_mul_right _ _).trans hTranslate)).imp_right fun h => h.trans ?_
      have b1 := (abs_le.1 (hB (t • N' • (q • φ n + ⟨augmentedCoords l, a2 l⟩))).2).1
      generalize projectiveHeight (valClosure E θ M (Subtype.val _)) = z at b1 ⊢
      simp only [map_smul, map_nsmul, map_add, LinearMap.smul_apply, LinearMap.add_apply, hBZero, hyPolar _ ⟨augmentedCoords l, _⟩,
        nsmul_eq_mul, Rat.smul_def, add_zero, mul_zero] at b1
      have b2 : |(t : ℝ)| * N' * q ≤ Y := by
        exact_mod_cast (show |t| * N' * q ≤ R * N' * (Q ^ Fintype.card ι : ℕ) by gcongr).trans (by exact_mod_cast hY ▸ Nat.le_add_right _ _)
      have hNormLe36 := pow_le_one₀ (n := 2) (by positivity) ((mul_le_mul_of_nonneg_left b2 (Real.sqrt_nonneg _)).trans hn.le)
      rw [mul_pow, mul_pow, mul_pow, sq_abs, Real.sq_sqrt (hB _).1] at hNormLe36
      nlinarith
    · obtain ⟨a, ha⟩ := lo P z
      refine ⟨(2 * (4 * R + 3)) • fun i => ((a i : ℕ) : ℤ), ha.trans ?_⟩
      rw [hN, mul_comm M, survives_mul_nsmul (by positivity)]
      exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 (by linarith)) (norm_nonneg _)
    · have := log_term_lt_quadratic_bound (a := c₂ * x) (η := η)
      rw [← hR, Nat.cast_mul] at this
      refine lt_of_le_of_lt ?_ this
      have := Real.log_nonneg (show (1 : ℝ) ≤ R + 1 by simp)
      gcongr
      exact_mod_cast dX.trans hLeCeil
  clear n1 complement_mul_add a3 hR hN hQ lo G p0 hBZero
  have hEtaLeY : (η : ℝ) ≤ Y := by exact_mod_cast hY ▸ Nat.le_add_left _ _
  rintro n ⟨e, a, e0, he⟩
  refine (rel (fun n => √(B (φ n) (φ n))) Y (by linarith) (fun a b => ?_) (fun t a => ?_) (fun j => ?_)
    (fun n h => (hSmallApprox n h).elim fun e ⟨a, h⟩ => tor n e a h.1 h.2.2) n (tor n e a e0 he)).imp fun q h =>
      ⟨h.1, Submodule.span_mono (fun b hb => ?_) h.2⟩
  · rw [Real.sqrt_le_left (by positivity), add_sq, Real.sq_sqrt (hB _).1, Real.sq_sqrt (hB _).1, mul_assoc,
      ← Real.sqrt_mul (hB _).1]
    simp only [map_add, LinearMap.add_apply, hyPolar (φ b) (φ a)]
    linarith [Real.le_sqrt_of_sq_le (hCauchy3 hyPolar (fun x => (hB x).1) (φ a) (φ b))]
  · simp only [map_zsmul, LinearMap.smul_apply]
    rw [zsmul_eq_mul, zsmul_eq_mul, ← mul_assoc, Real.sqrt_mul (mul_self_nonneg _), Real.sqrt_mul_self_eq_abs]
  · have b1 := (abs_le.1 (hB (φ (Pi.single j 1))).2).2
    rw [hφ, show v *ᵥ augmentedCoords (Pi.single j 1) = vᵀ j from funext fun i => by
      simp [mulVec, dotProduct, augmentedCoords, Pi.single_apply]] at b1
    rw [Real.sqrt_le_left (by positivity)]
    nlinarith [(hv j).2]
  · obtain ⟨e, a, e0, h⟩ := hSmallApprox b (by rw [hb.1, zero_mul]; exact one_pos)
    exact ⟨fun j => (hb.2 j).trans (by push_cast; linarith), e, a, e0,
      by exact_mod_cast h.1.trans (Nat.le_add_left _ _), h.2⟩
end MixedShimura2.MixedArithmeticBounds
end
