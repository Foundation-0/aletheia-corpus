/- Reading edition
Shows how augmented integer coordinates interact with the symplectic form J, expresses
theta values at augmented points through exponential factors, and transports these values
under a Galois automorphism with lifts.
-/

import P.MixedShimura.F.FrameEstimatesAndTorsionCompatibility

set_option autoImplicit false
noncomputable section
namespace MixedShimura2.MixedArithmeticBounds
open Matrix Complex NumberField Siegel2 Siegel2.ThetaAndLieBounds
open MixedShimura2.Special2 (projectiveHeight HasBoundedAnnihilatingPolynomial coordinateRatio valClosure ThetaLineGaloisCompatibility)
open ThetaMatrixArithmetic (logDeriv2 augmentedCoords survives twistedTranslate)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}

theorem lowerTail_eq_shift (τ : CoordinateFamily g) (x y : SymplecticIndex g → ℝ) : lowerTail τ x y = twistedTranslate (-J (Fin g) ℤ) x (ThetaAndLieBounds.realOrder τ) y := by
  rw [lowerTail, twistedTranslate, add_comm, logDeriv2, show (-J (Fin g) ℤ).map (Int.cast : ℤ → ℝ) = GaloisActionOnDomainPoints.realSquareMatrix (-J (Fin g) ℤ) from rfl, map_neg, GaloisActionOnDomainPoints.realCast_J,
    neg_mulVec, dotProduct_neg, ThetaMatrixArithmetic.hIdem4, ex, ofReal_div, ofReal_neg, ofReal_ofNat]
  rfl

theorem genericFiber_eq_valClosure (M : ℕ) (τ : CoordinateFamily g) (y : SymplecticIndex g → ℝ) : eval2 M τ y = valClosure (-J (Fin g) ℤ) (ThetaAndLieBounds.realOrder τ) M y := funext fun c => by
  rw [eval2, lowerTail_eq_shift, valClosure]
  congr 1

abbrev augment {R : Type} (x : SymplecticIndex g → R) (b n : Fin r → R) : SymplecticIndex (g + r) → R := Sum.elim x (Sum.elim b n) ∘ (e3 g r).symm

theorem augment_symplectic_pairing (x x' : SymplecticIndex g → ℤ) (b n b' n' : Fin r → ℤ) :
    augment x b n ⬝ᵥ J _ ℤ *ᵥ augment x' b' n' = x ⬝ᵥ J _ ℤ *ᵥ x' - b ⬝ᵥ n' + n ⬝ᵥ b' := by
  have : ∀ G (x y : SymplecticIndex G → ℤ), x ⬝ᵥ J _ ℤ *ᵥ y = ∑ i, x (.inr i) * y (.inl i) - ∑ i, x (.inl i) * y (.inr i) := fun G x y => by
    simp [J, dotProduct, mulVec, one_apply, sub_eq_neg_add]
  rw [this, this]
  simp [e3, dotProduct, Fin.sum_univ_add]
  ring

theorem theta_augmented_shift_formula (b1 : hBOne) (N : ℕ) (n : Fin r → ℤ) (T : CoordinateFamily (g + r)) (hT : T ∈ siegelBlockMatrices g r) (j : ℤ) (x : SymplecticIndex g → ℤ)
    (b : Fin r → ℤ) : (rankStructure T fun i => ((augment x b (j • -n) i : ℤ) : ℚ) / N) =
      twistedTranslate (-J (Fin g) ℤ) (survives N x) (ThetaAndLieBounds.realOrder (tau2 T)) (((j : ℝ) / N) • lowerUnit T *ᵥ augmentedCoords n) * (ex ((fun l => (j * n l / N : ℂ)) ⬝ᵥ
        hSignSq T *ᵥ (fun l => (j * n l / N : ℂ)) / 2) * ex (1 / (2 * N ^ 2 : ℕ)) ^ (j * n ⬝ᵥ b)) := by
  convert ((b1 g r).1 T hT).1 (fun i => x i / N) (fun i => b i / N) (fun l => j * n l / N) using 2
  · refine funext ((e3 g r).surjective.forall.2 ?_)
    rintro (i | i | i) <;> simp [neg_div]
  · rw [lowerTail_eq_shift, ← mulVec_smul]
    congr 2 <;> ext i <;> simp [survives, augmentedCoords]
    ring
  · rw [← ex_int_div, ← GaloisActionOnDomainPoints.ex_add, dotProduct_add, add_div]
    congr 2
    · simp
    simp only [dotProduct, Finset.mul_sum, Finset.sum_div, Int.cast_sum]
    exact Finset.sum_congr rfl fun _ _ => by push_cast; ring

theorem mulVec_augment_preserves_last {U : MatrixFamily (g + r) ℤ} (row : ∀ j, U (.inr (Fin.natAdd g j)) = Pi.single (.inr (Fin.natAdd g j)) 1) (x b n) :
    ∃ x' b', U *ᵥ augment x b n = augment x' b' n :=
  ⟨fun i => (U *ᵥ augment x b n) (e3 g r (.inl i)), fun i => (U *ᵥ augment x b n) (e3 g r (.inr (.inl i))),
    funext ((e3 g r).surjective.forall.2 (by
      rintro (i | i | i)
      · simp
      · simp
      · exact (congrArg (· ⬝ᵥ _) (row i)).trans ((single_dotProduct _ _ _).trans (by simp [e3]))))⟩

theorem topLeft_mulVec_eq_augment (U : MatrixFamily (g + r) ℤ) (a i) : (castBlock U *ᵥ a) i = (U *ᵥ augment a 0 0) (e3 g r (.inl i)) := by
  rcases i with i | i <;> simp [castBlock, e3, mulVec, dotProduct, Fin.sum_univ_add]

theorem augment_smul_add (j : ℤ) (n : Fin r → ℤ) (x x' : SymplecticIndex g → ℤ) (b b') :
    augment (j • x' + x) (b + j • b') (j • -n) = augment x b 0 + j • augment x' b' (-n) :=
  funext ((e3 g r).surjective.forall.2 (by rintro (i | i | i) <;> simp [add_comm]))

theorem galois_transport_shifted_theta (b1 : hBOne) {σ} {T T' : CoordinateFamily (g + r)} {u} (mk : GaloisThetaTransport2 σ T T' u) {N : ℕ} (hPos13 : 0 < N) (n : Fin r → ℤ) :
    ∃ c, ∀ j : ℤ, ∃ s, ∀ a, σ (twistedTranslate (-J (Fin g) ℤ) (survives N a) (ThetaAndLieBounds.realOrder (tau2 T)) (((j : ℝ) / N) • lowerUnit T *ᵥ augmentedCoords n)) =
      s * twistedTranslate (-J (Fin g) ℤ) (survives N (castBlock (u (2 * N ^ 2)) *ᵥ a)) (ThetaAndLieBounds.realOrder (tau2 T')) (((j : ℝ) / N) • (lowerUnit T' *ᵥ augmentedCoords n + augmentedCoords c)) := by
  obtain ⟨κ, -, h⟩ := mk.val
  replace h := h N _ (by positivity) dvd_rfl
  obtain ⟨k, -, hk⟩ := mk.mul (2 * N ^ 2) (by positivity)
  obtain ⟨m, hm⟩ := ThetaMatrixArithmetic.matrix_congr_iff_exists_smul.1 hk
  have row := mk.row (2 * N ^ 2)
  have src := mk.src
  have tgt := mk.tgt
  generalize u (2 * N ^ 2) = U at h hm hk row ⊢
  have e0 := mulVec_augment_preserves_last row
  clear mk hk row
  obtain ⟨c, s, hc⟩ := e0 0 0 (-n)
  have hBound := theta_augmented_shift_formula (g := g) b1 N n
  refine ⟨c, fun j => ⟨?s, fun a => ?_⟩⟩
  swap
  obtain ⟨x, b, ha⟩ := e0 a 0 0
  obtain rfl : castBlock U *ᵥ a = x := funext fun i => (topLeft_mulVec_eq_augment U a i).trans (by simp [ha])
  have o := augment_symplectic_pairing (castBlock U *ᵥ a) c b 0 s (-n)
  rw [← ha, ← hc, ← vecMul_transpose, ← dotProduct_mulVec, mulVec_mulVec, mulVec_mulVec, hm, add_mulVec, smul_mulVec,
    smul_mulVec, dotProduct_add, dotProduct_smul, dotProduct_smul, augment_symplectic_pairing] at o
  simp only [mulVec_zero, dotProduct_zero, zero_dotProduct, sub_zero, add_zero, smul_zero, zero_add, dotProduct_neg,
    smul_eq_mul] at o
  have l := augment_smul_add (g := g) j n
  have := h (augment (j • 0 + a) (0 + j • 0) (j • -n))
  have z := isPrimitiveRoot_ex_inv (n := 2 * N ^ 2) (by positivity)
  have e := congrFun (shift_shift (E := -J (Fin g) ℤ) (survives N (j • c)) (survives N (castBlock U *ᵥ a)) (ThetaAndLieBounds.realOrder (tau2 T')))
    (((j : ℝ) / N) • lowerUnit T' *ᵥ augmentedCoords n)
  rw [twistedTranslate, ← scaledChar_add, ThetaAndLieBounds.pairing_ex_pow, Pi.smul_apply, smul_eq_mul, show castBlock U *ᵥ a ⬝ᵥ (-J (Fin g) ℤ) *ᵥ j • c = j * n ⬝ᵥ b +
    (2 * N ^ 2 : ℕ) * -(j * augment a 0 0 ⬝ᵥ m *ᵥ augment 0 0 (-n)) by
      rw [neg_mulVec, mulVec_smul, dotProduct_neg, dotProduct_smul, dotProduct_comm n, smul_eq_mul]
      linear_combination j * o, zpow_add₀ (GaloisActionOnDomainPoints.ex_ne_zero _), _root_.zpow_mul _ (_ : ℕ), zpow_natCast, z.pow_eq_one,
    _root_.one_zpow, mul_one] at e
  rw [hBound T src, l, mulVec_add, mulVec_smul, ha, hc, ← l, hBound T' tgt, smul_zero, zero_add, map_mul,
    ← eq_div_iff ((map_ne_zero σ).2 (mul_ne_zero (GaloisActionOnDomainPoints.ex_ne_zero _) (zpow_ne_zero _ (GaloisActionOnDomainPoints.ex_ne_zero _)))), dotProduct_add n b,
    mul_add, zpow_add₀ (GaloisActionOnDomainPoints.ex_ne_zero _), mul_left_comm (ex _), ← mul_assoc (twistedTranslate _ _ _ _), mul_comm (twistedTranslate _ _ _ _), ← e,
    mul_right_comm, ← mul_assoc, ← div_mul_eq_mul_div] at this
  rw [this, smul_add, show ((j : ℝ) / N) • augmentedCoords c = survives N (j • c) from funext fun i => by simp [survives, augmentedCoords]; ring]

open IntermediateField in
theorem exists_field_with_root_of_unity (k : Special2.ComplexSubfield) [FiniteDimensional ℚ k] {n : ℕ} (h : 0 < n) : ∃ k' : Special2.ComplexSubfield, FiniteDimensional ℚ k' ∧ k ≤ k' ∧
    ex (1 / n) ∈ k' ∧ Module.finrank ℚ k' ≤ n * Module.finrank ℚ k := by
  have z := isPrimitiveRoot_ex_inv h
  have hIntegral : IsIntegral ℚ _ := (z.isIntegral h).tower_top
  have := adjoin.finiteDimensional hIntegral
  refine ⟨ℚ⟮ex (1 / n)⟯ ⊔ k, inferInstance, le_sup_right, le_sup_left (b := k) (mem_adjoin_simple_self _ _),
    (finrank_sup_le _ _).trans (Nat.mul_le_mul_right _ ?_)⟩
  rw [adjoin.finrank hIntegral, ← Polynomial.cyclotomic_eq_minpoly_rat z h, Polynomial.natDegree_cyclotomic]
  exact Nat.totient_le _

theorem quadratic_extension_from_ext : QuadraticExtensionFromExt := by
  intro ⟨f, _, _, hF, _, b, hB⟩ g
  have d := frame_distance_estimate f
  obtain ⟨M₀, p, h⟩ := frobeniusData_and2 (f.hSetup g 1 one_pos) (hMulLog f.hSetup f.hLevel9 f.hRealize f.hL2 d g)
  refine ⟨M₀, p, fun M hM hM2 => ?_⟩
  obtain ⟨⟨-, 𝒯, B⟩, g2⟩ := h (M ^ 2) (by positivity) (hM2.pow two_ne_zero)
  obtain ⟨⟨hT2, -⟩, g1⟩ := h M hM hM2
  obtain ⟨C, zilber_pink_of_orthogonal_to_both⟩ := T.zilber_pink_of_orthogonal_to_both f.hL2 d (ThetaMatrixArithmetic.paired_row_product_of_base_input ThetaMatrixArithmetic.exists_galois_enclosure_with_lifts) g _ _ 𝒯 B (by positivity)
  refine ⟨8 * (M ^ 2) ^ 2 * C, fun τ k hk => ?_⟩
  have := hk.2.1
  obtain ⟨k₀, _, le, hz, d0⟩ := exists_field_with_root_of_unity k (n := 8 * (M ^ 2) ^ 2) (by positivity)
  obtain ⟨k₁, h1, d1⟩ := zilber_pink_of_orthogonal_to_both τ k₀ {τ} inferInstance (by exact_mod_cast hz) fun σ hσ => by
    obtain ⟨u, mk, -⟩ := g1 τ k σ hk fun a ha => hσ a (le ha)
    exact ⟨τ, u, 1, mk, Finset.mem_singleton.2 (((f.hL2 g).1 _ _).trans ((congrArg (rationalSymplecticAction · τ) ThetaMatrixArithmetic.intMatrixToRat_one).trans
      ((f.hL2 g).2.2.1 τ).1))⟩
  have := h1.2.1
  refine ⟨k ⊔ k₁, inferInstance, le_sup_left, (IntermediateField.finrank_sup_le _ _).trans ((Nat.mul_le_mul_left _
    (d1.trans (Nat.mul_le_mul_right _ d0))).trans_eq (by simp; ring)), fun r v k' le hLe σ hσ N hPos13 n => ?_⟩
  obtain ⟨u₀, mk₀, u1⟩ := g2 τ k₁ σ h1 fun a ha => hσ a (le (le_sup_right (a := k) ha))
  obtain ⟨m1, e1, e2, -⟩ := (hF.2.2.1 g r).2.1 τ hk.1 v 0 isSymm_zero
  obtain ⟨T', u, mk, e3, hTSpec, -⟩ := hB.1 g r σ _ τ u₀ m1 (e1.symm ▸ mk₀) 1 one_pos
  have H := fun N hPos13 n => galois_transport_shifted_theta b.2.1 mk (N := N) hPos13 n
  simp only [e1, e2, e3, hTSpec] at H
  obtain ⟨hBSpec, hBAux, -⟩ := b.1 g M hM (Dvd.dvd.trans ⟨2, rfl⟩ hT2) τ hk.1
  have : ∀ j, ∃ l : SymplecticIndex g → ℤ, (lowerUnit T')ᵀ j = vᵀ j + augmentedCoords l := fun j => by
    obtain ⟨c, h⟩ := H M hM (Pi.single j 1)
    obtain ⟨s, h⟩ := h M
    have e : ∀ v : MixedShimura2.IsPowerProductForm g r ℝ, v *ᵥ augmentedCoords (Pi.single j 1) = vᵀ j := fun v => funext fun i => by
      simp [mulVec, dotProduct, augmentedCoords, Pi.single_apply]
    rw [e, e, Int.cast_natCast, div_self (by positivity), one_smul, one_smul] at h
    replace h : ∀ a, σ (eval2 M τ (vᵀ j) a) = s * eval2 M τ ((lowerUnit T')ᵀ j + augmentedCoords c) a := fun a => by
      obtain ⟨m, hm⟩ := ThetaMatrixArithmetic.matrix_congr_iff_exists_smul.1 u1
      rw [genericFiber_eq_valClosure, genericFiber_eq_valClosure, valClosure, valClosure, h, shift_congr_mod ((d g).2 τ hk.1).1 hM]
      ext i
      rw [hm, add_mulVec, smul_mulVec, one_mulVec, ThetaMatrixArithmetic.reduce2, ThetaMatrixArithmetic.reduce2, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        Int.cast_add, Int.cast_mul, Int.cast_natCast (2 * M ^ 2), ZMod.natCast_self, zero_mul, add_zero]
    obtain ⟨a, n0⟩ := Function.ne_iff.1 (hBSpec (vᵀ j))
    have n1 := (map_ne_zero σ).2 n0
    obtain ⟨l, hl⟩ := hBAux ((lowerUnit T')ᵀ j + augmentedCoords c) (vᵀ j) ⟨s * eval2 M τ (vᵀ j) a / σ (eval2 M τ (vᵀ j) a),
      div_ne_zero (mul_ne_zero (left_ne_zero_of_mul (h a ▸ n1)) n0) n1, funext fun i => by
        have := hσ _ (hLe j i a)
        rw [← genericFiber_eq_valClosure, map_div₀, h i, div_eq_div_iff n1 n0] at this
        rw [Pi.smul_apply, smul_eq_mul]
        field_simp
        linear_combination -this⟩
    exact ⟨-(c + M • l), funext fun i => by rw [hl]; simp [augmentedCoords]⟩
  choose l hl using this
  obtain ⟨c, h⟩ := H N hPos13 n
  refine ⟨_, (of l)ᵀ *ᵥ n + c, ?_, fun a b => by
    simpa only [MixedShimura2.hIdem4, ThetaMatrixArithmetic.hIdem4, ofReal_div, ofReal_ofNat] using (hComp10 f.lift_spec4 f.hScaleBound20 d g σ τ u₀ N mk₀ hPos13).1.2 a b⟩
  convert h using 7
  ext i
  simp [mulVec, dotProduct, augmentedCoords, show ∀ j, lowerUnit T' i j = v i j + l j i from fun j => congrFun (hl j) i, add_mul,
    Finset.sum_add_distrib, add_assoc]

end MixedShimura2.MixedArithmeticBounds
