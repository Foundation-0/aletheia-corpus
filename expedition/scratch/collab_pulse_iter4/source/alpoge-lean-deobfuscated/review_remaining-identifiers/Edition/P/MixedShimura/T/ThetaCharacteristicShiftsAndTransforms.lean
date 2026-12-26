/- Reading edition
Develops the standard symplectic form on integer and real vectors, and proves how theta
functions with characteristics change under integer shifts, level scaling, and symplectic
transformation laws.
-/

import P.MixedShimura.M.MixedThetaLiftInvarianceAndCoordinates

set_option autoImplicit false

noncomputable section
namespace MixedShimura2.B
open Matrix Complex Siegel2

variable {g r M : ℕ}

def intVecToReal {κ : Type} (l : κ → ℤ) : κ → ℝ := fun i => (l i : ℝ)
def logDeriv2 (x y : SymplecticIndex g → ℝ) : ℝ := x ⬝ᵥ J (Fin g) ℝ *ᵥ y
def symplecticPairing (x y : SymplecticIndex g → ℤ) : ℤ := x ⬝ᵥ J (Fin g) ℤ *ᵥ y
def leftRightDotProduct (l : SymplecticIndex g → ℤ) : ℤ := (l ∘ .inl) ⬝ᵥ (l ∘ .inr)
def finiteIndex (c : LayeredIndex g M) : SymplecticIndex g → ℤ := fun i => (c i : ℕ)
def pairSupportIndicator (o : UpperIndex r) : Fin r → ℤ := fun j => o.elim 0 fun p => if j = p.1.1 ∨ j = p.1.2 then 1 else 0

theorem castQ_pairVector_eq_castZ (o : UpperIndex r) : ratVecToReal (pairIndicator o) = intVecToReal (pairSupportIndicator o) := by
  funext j
  rcases o with _ | p
  · simp [ratVecToReal, pairIndicator, intVecToReal, pairSupportIndicator]
  · simp only [ratVecToReal, pairIndicator, intVecToReal, pairSupportIndicator, Option.elim]; split_ifs <;> simp

theorem intCast_mulVec5 {κ ι : Type} [Fintype κ] (A : Matrix ι κ ℤ) (v : κ → ℤ) :
    intVecToReal (A *ᵥ v) = realMatrix (A.map Int.cast) *ᵥ intVecToReal v := by
  ext i; simp [mulVec, dotProduct, intVecToReal, realMatrix]

theorem intCast_add {κ : Type} (a b : κ → ℤ) : intVecToReal (a + b) = intVecToReal a + intVecToReal b := funext fun i => by simp [intVecToReal]
theorem intCast_zsmul2 {κ : Type} (k : ℤ) (a : κ → ℤ) : intVecToReal (k • a) = (k : ℝ) • intVecToReal a := funext fun i => by simp [intVecToReal]

theorem sympForm_intCast (a b : SymplecticIndex g → ℤ) : logDeriv2 (intVecToReal a) (intVecToReal b) = symplecticPairing a b := by
  simp [logDeriv2, symplecticPairing, J, fromBlocks_mulVec, dotProduct, Fintype.sum_sum_type, neg_mulVec, intVecToReal]

theorem sympForm_add_left (x y z : SymplecticIndex g → ℝ) : logDeriv2 (x + y) z = logDeriv2 x z + logDeriv2 y z := add_dotProduct _ _ _
theorem sympForm_add_right (x y z : SymplecticIndex g → ℝ) : logDeriv2 x (y + z) = logDeriv2 x y + logDeriv2 x z := by rw [logDeriv2, mulVec_add, dotProduct_add]; rfl
theorem sympForm_smul_left (t : ℝ) (x y : SymplecticIndex g → ℝ) : logDeriv2 (t • x) y = t * logDeriv2 x y := smul_dotProduct _ _ _
theorem sympForm_smul_right (t : ℝ) (x y : SymplecticIndex g → ℝ) : logDeriv2 x (t • y) = t * logDeriv2 x y := by rw [logDeriv2, mulVec_smul, dotProduct_smul]; rfl
theorem sympForm_antisymm (x y : SymplecticIndex g → ℝ) : logDeriv2 x y = -logDeriv2 y x := symplectic_dot_antisymm x y

theorem sympForm_symplectic_invariant (γ : SubFamily g) (x y : SymplecticIndex g → ℝ) : logDeriv2 (toR (intToRat γ.1) *ᵥ x) (toR (intToRat γ.1) *ᵥ y) = logDeriv2 x y := by
  have h := congrArg (Int.castRingHom ℝ).mapMatrix (SymplecticGroup.mem_iff'.1 γ.2)
  have e1 : (Int.castRingHom ℝ).mapMatrix (J (Fin g) ℤ) = J (Fin g) ℝ := GaloisActionOnDomainPoints.realCast_J
  have e2 : toR (intToRat γ.1) = (Int.castRingHom ℝ).mapMatrix γ.1 := by ext i j; simp [toR, intToRat]
  rw [map_mul, map_mul, e1, show (Int.castRingHom ℝ).mapMatrix γ.1ᵀ = ((Int.castRingHom ℝ).mapMatrix γ.1)ᵀ from rfl,
    ← e2] at h
  rw [logDeriv2, logDeriv2, ← vecMul_transpose, ← dotProduct_mulVec, mulVec_mulVec, mulVec_mulVec, h]

theorem theta_add_integer_shift (τ : CoordinateFamily g) (y : SymplecticIndex g → ℝ) (l : SymplecticIndex g → ℤ) :
    realOrder τ (y + intVecToReal l) = ex ((leftRightDotProduct l + (logDeriv2 (intVecToReal l) y : ℂ)) / 2) * realOrder τ y := by
  have e : (fun i => (((y + intVecToReal l) i : ℝ) : ℂ)) = (fun i => (y i : ℂ)) + GaloisActionOnDomainPoints.matrixCentralizer l := by
    funext i; simp [intVecToReal, GaloisActionOnDomainPoints.matrixCentralizer]
  have e1 : pre_finiteness_statement_holds (intVecToReal l) = GaloisActionOnDomainPoints.matrixCentralizer l ∘ .inl := by funext i; simp [pre_finiteness_statement_holds, intVecToReal, GaloisActionOnDomainPoints.matrixCentralizer]
  have e2 : finiteness_statement_holds (intVecToReal l) = GaloisActionOnDomainPoints.matrixCentralizer l ∘ .inr := by funext i; simp [finiteness_statement_holds, intVecToReal, GaloisActionOnDomainPoints.matrixCentralizer]
  rw [theta_eq_classicalTheta, theta_eq_classicalTheta, e, GaloisActionOnDomainPoints.theta_add_lattice_shift2, GaloisActionOnDomainPoints.ratIndicator, GaloisActionOnDomainPoints.intCast_dotProduct, GaloisActionOnDomainPoints.pairing_J_eq, ← ex_add, logDeriv2, symplectic_pairing_cast_eq, e1, e2, ← add_div]
  rfl

theorem twistedTheta_eq (τ : CoordinateFamily g) (x y : SymplecticIndex g → ℝ) : lowerTail τ x y = ex (-(logDeriv2 x y : ℂ) / 2) * realOrder τ (x + y) := rfl

theorem twistedTheta_shift_left (τ : CoordinateFamily g) (x y : SymplecticIndex g → ℝ) (l : SymplecticIndex g → ℤ) :
    lowerTail τ (x + intVecToReal l) y = ex ((leftRightDotProduct l + (logDeriv2 (intVecToReal l) x : ℂ)) / 2) * lowerTail τ x y := by
  rw [twistedTheta_eq, twistedTheta_eq, add_right_comm, theta_add_integer_shift, ← mul_assoc, ← mul_assoc, ← ex_add, ← ex_add, sympForm_add_left, sympForm_add_right]
  congr 2; push_cast; ring

theorem twistedTheta_shift_right (τ : CoordinateFamily g) (x y : SymplecticIndex g → ℝ) (l : SymplecticIndex g → ℤ) :
    lowerTail τ x (y + intVecToReal l) = ex ((leftRightDotProduct l + (logDeriv2 (intVecToReal l) y : ℂ)) / 2 + logDeriv2 (intVecToReal l) x) * lowerTail τ x y := by
  rw [twistedTheta_eq, twistedTheta_eq, ← add_assoc, theta_add_integer_shift, ← mul_assoc, ← mul_assoc, ← ex_add, ← ex_add, sympForm_add_right, sympForm_add_right,
    sympForm_antisymm x (intVecToReal l)]
  congr 2; push_cast; ring

theorem levelTheta_eq_twistedTheta (τ : CoordinateFamily g) (y : SymplecticIndex g → ℝ) (c : LayeredIndex g M) : eval2 M τ y c = lowerTail τ ((M : ℝ)⁻¹ • intVecToReal (finiteIndex c)) y := by
  rw [eval2]; congr 1; funext i; simp [intVecToReal, finiteIndex, div_eq_inv_mul]

theorem levelTheta_add_integer_shift (τ : CoordinateFamily g) (y : SymplecticIndex g → ℝ) (l : SymplecticIndex g → ℤ) (c : LayeredIndex g M) : eval2 M τ (y + intVecToReal l) c =
    ex ((leftRightDotProduct l + (logDeriv2 (intVecToReal l) y : ℂ)) / 2 + (symplecticPairing l (finiteIndex c) : ℂ) / M) * eval2 M τ y c := by
  rw [levelTheta_eq_twistedTheta, levelTheta_eq_twistedTheta, twistedTheta_shift_right, sympForm_smul_right, sympForm_intCast]
  congr 2; push_cast; ring

theorem twistedTheta_transform_of_theta_transform {γ : SubFamily g} {τ τ' : CoordinateFamily g} {s : ℂ} {h : SymplecticIndex g → ℝ}
    (H : ∀ y, realOrder τ' (toR (intToRat γ.1) *ᵥ y) = s * lowerTail τ h y) (x y : SymplecticIndex g → ℝ) :
    lowerTail τ' (toR (intToRat γ.1) *ᵥ x) (toR (intToRat γ.1) *ᵥ y) = s * ex (-(logDeriv2 h x : ℂ) / 2) * lowerTail τ (h + x) y := by
  rw [twistedTheta_eq, sympForm_symplectic_invariant, ← mulVec_add, H, twistedTheta_eq, twistedTheta_eq, add_assoc, sympForm_add_right, sympForm_add_left, mul_left_comm, mul_assoc s,
    ← mul_assoc (ex _), ← mul_assoc (ex _), ← ex_add, ← ex_add]
  congr 3; push_cast; ring

theorem exists_residue_add_smul (hM : 0 < M) (a : SymplecticIndex g → ℤ) : ∃ (c : LayeredIndex g M) (l : SymplecticIndex g → ℤ), a = finiteIndex c + (M : ℤ) • l := by
  have hz : (0 : ℤ) < M := by exact_mod_cast hM
  refine ⟨fun i => ⟨(a i % M).toNat, by
    have := Int.emod_lt_of_pos (a i) hz
    have := Int.emod_nonneg (a i) hz.ne'
    omega⟩, fun i => a i / M, funext fun i => ?_⟩
  show a i = ((a i % M).toNat : ℤ) + M * (a i / M)
  rw [Int.toNat_of_nonneg (Int.emod_nonneg _ hz.ne'), Int.emod_add_mul_ediv]

theorem inv_smul_cast_decompose (hM : 0 < M) (a l : SymplecticIndex g → ℤ) : (M : ℝ)⁻¹ • intVecToReal (a + (M : ℤ) • l) = (M : ℝ)⁻¹ • intVecToReal a + intVecToReal l := by
  rw [intCast_add, intCast_zsmul2, smul_add, smul_smul, Int.cast_natCast, inv_mul_cancel₀ (Nat.cast_ne_zero.2 hM.ne'), one_smul]

theorem exists_theta_transformation_permutation (hL : ThetaTransformationLaw) (hM : 0 < M) (h2 : 2 ∣ M) (γ : SubFamily g) : ∃ (π : LayeredIndex g M ≃ LayeredIndex g M) (n : LayeredIndex g M → ℤ),
    ∀ τ ∈ siegelProof g, ∃ s : ℂ, s ≠ 0 ∧ ∀ y c,
      eval2 M (act2 γ.1 τ) (toR (intToRat γ.1) *ᵥ y) (π c) = s * ex (n c / (4 * M)) * eval2 M τ y c := by
  obtain ⟨e, -, he⟩ := hL g γ
  obtain ⟨k, hk⟩ := h2
  have hM' : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hM.ne'
  have hMNeZero : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hM.ne'
  choose π l hπ using fun c : LayeredIndex g M => exists_residue_add_smul hM (γ.1 *ᵥ (finiteIndex c + (-k : ℤ) • e))
  have hinj : Function.Injective π := fun c c' h => by
    have e1 : γ.1 *ᵥ (finiteIndex c - finiteIndex c') = (M : ℤ) • (l c - l c') := by
      rw [show finiteIndex c - finiteIndex c' = finiteIndex c + (-k : ℤ) • e - (finiteIndex c' + (-k : ℤ) • e) by abel, mulVec_sub, hπ, hπ, h, smul_sub]; abel
    have e2 := congrArg (γ⁻¹.1 *ᵥ ·) e1
    simp only [mulVec_mulVec, mulVec_smul] at e2
    rw [show γ⁻¹.1 * γ.1 = 1 from congrArg Subtype.val (inv_mul_cancel γ), one_mulVec] at e2
    funext i
    have h1 := (c i).2
    have h2 := (c' i).2
    have h3 : ((c i : ℕ) : ℤ) - (c' i : ℕ) = 0 := Int.eq_zero_of_abs_lt_dvd ⟨_, congrFun e2 i⟩ (abs_lt.2 ⟨by omega, by omega⟩)
    exact Fin.ext (by omega)
  refine ⟨Equiv.ofBijective π (Finite.injective_iff_bijective.1 hinj), fun c =>
    -symplecticPairing e (finiteIndex c + (-k : ℤ) • e) - 2 * M * leftRightDotProduct (l c) - 2 * symplecticPairing (l c) (finiteIndex (π c)), fun τ hτ => ?_⟩
  obtain ⟨s, hs, H⟩ := he τ hτ
  refine ⟨s, hs, fun y c => ?_⟩
  have hHalfEq : (fun i => (e i : ℝ) / 2) = (2 : ℝ)⁻¹ • intVecToReal e := funext fun i => by simp [intVecToReal, div_eq_inv_mul]
  have h1 := twistedTheta_transform_of_theta_transform H ((M : ℝ)⁻¹ • intVecToReal (finiteIndex c + (-k : ℤ) • e)) y
  have hSmulAdd : (2 : ℝ)⁻¹ • intVecToReal e + (M : ℝ)⁻¹ • intVecToReal (finiteIndex c + (-k : ℤ) • e) = (M : ℝ)⁻¹ • intVecToReal (finiteIndex c) := by
    have : (M : ℝ) = 2 * k := by exact_mod_cast hk
    funext i
    simp only [intVecToReal, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    push_cast; field_simp; linear_combination (e i : ℝ) * this
  rw [mulVec_smul, show toR (intToRat γ.1) *ᵥ intVecToReal _ = _ from (intCast_mulVec5 γ.1 _).symm, hHalfEq, hSmulAdd, sympForm_smul_left, sympForm_smul_right, sympForm_intCast, hπ,
    inv_smul_cast_decompose hM, twistedTheta_shift_left, sympForm_smul_right, sympForm_intCast, ← levelTheta_eq_twistedTheta, ← levelTheta_eq_twistedTheta] at h1
  have hExpShift : ∀ a b c f : ℂ, a + b = c → s * ex c * f = ex a * (s * ex b * f) := fun a b c f e => by
    rw [← e, ex_add]; ring
  refine mul_left_cancel₀ (ex_ne_zero _) (h1.trans (hExpShift _ _ _ _ ?_))
  push_cast; field_simp; ring

theorem levelTheta_transform_of_proportional (hL : ThetaTransformationLaw) (hF : RelativeScaledBasisBound) (hM : 0 < M) (h4 : 4 ∣ M) {γ : SubFamily g} (hc : CongruentMod (2 * M) γ.1 1) {τ : CoordinateFamily g}
    (hτ : τ ∈ siegelProof g) {κ : ℂ} (hκ : thetaConstantAtLevel M (act2 γ.1 τ) = κ • thetaConstantAtLevel M τ) (y : SymplecticIndex g → ℝ) :
    eval2 M (act2 γ.1 τ) (toR (intToRat γ.1) *ᵥ y) = κ • eval2 M τ y := by
  obtain ⟨e, he0, he⟩ := hL g γ
  obtain ⟨s, hs, H⟩ := he τ hτ
  obtain rfl : e = 0 := he0 fun i j => (dvd_mul_right 2 (M : ℤ)).trans (by exact_mod_cast hc i j)
  obtain ⟨k, hk⟩ := h4
  have hM' : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hM.ne'
  have hz : (M : ℤ) = 4 * k := by exact_mod_cast hk
  choose A hA using hc
  have hγ : ∀ a, γ.1 *ᵥ a = a + (M : ℤ) • (2 : ℤ) • Matrix.of A *ᵥ a := fun a => by
    have : γ.1 = 1 + (M : ℤ) • (2 : ℤ) • Matrix.of A := by
      ext i j
      have := hA i j
      simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul] at this ⊢
      push_cast at this; linarith
    rw [this, add_mulVec, one_mulVec, smul_mulVec, smul_mulVec]
  generalize Matrix.of A = B at hγ
  have key : ∀ a w, ex ((symplecticPairing (B *ᵥ a) a : ℂ) / M) * lowerTail (act2 γ.1 τ) ((M : ℝ)⁻¹ • intVecToReal a) (toR (intToRat γ.1) *ᵥ w) =
      s * lowerTail τ ((M : ℝ)⁻¹ • intVecToReal a) w := fun a w => by
    have h1 := twistedTheta_transform_of_theta_transform H ((M : ℝ)⁻¹ • intVecToReal a) w
    have e0 : (fun i => (((0 : SymplecticIndex g → ℤ) i : ℤ) : ℝ) / 2) = 0 := funext fun i => by simp
    have e1 : leftRightDotProduct ((2 : ℤ) • B *ᵥ a) = 4 * leftRightDotProduct (B *ᵥ a) := by
      simp only [leftRightDotProduct, dotProduct, Finset.mul_sum, Function.comp, Pi.smul_apply, smul_eq_mul]
      exact Finset.sum_congr rfl fun _ _ => by ring
    rw [mulVec_smul, show toR (intToRat γ.1) *ᵥ intVecToReal _ = _ from (intCast_mulVec5 γ.1 _).symm, hγ, inv_smul_cast_decompose hM, twistedTheta_shift_left, e0,
      zero_add, show logDeriv2 0 ((M : ℝ)⁻¹ • intVecToReal a) = 0 from zero_dotProduct _, ofReal_zero, neg_zero, zero_div, ex_zero,
      mul_one, e1, intCast_zsmul2, sympForm_smul_left, sympForm_smul_right, sympForm_intCast] at h1
    rw [← h1, ← one_mul (ex (_ / (M : ℂ))), ← ex_intCast (2 * leftRightDotProduct (B *ᵥ a)), ← ex_add]
    congr 2
    push_cast; field_simp; ring
  have hTailTransform : ∀ a, lowerTail (act2 γ.1 τ) ((M : ℝ)⁻¹ • intVecToReal a) 0 = κ * lowerTail τ ((M : ℝ)⁻¹ • intVecToReal a) 0 := fun a => by
    obtain ⟨c, l, rfl⟩ := exists_residue_add_smul hM a
    rw [inv_smul_cast_decompose hM, twistedTheta_shift_left, twistedTheta_shift_left, ← levelTheta_eq_twistedTheta, ← levelTheta_eq_twistedTheta, theta_at_zero_eq_theta_constants, theta_at_zero_eq_theta_constants, hκ, mul_left_comm]; rfl
  have hq : ∀ a, ex ((symplecticPairing (B *ᵥ a) a : ℂ) / M) * κ = s := fun a => by
    obtain ⟨c, hc⟩ := Function.ne_iff.1 ((hF g 2 two_pos dvd_rfl τ hτ).1 ((M : ℝ)⁻¹ • intVecToReal a))
    have hTailNeZero : lowerTail τ ((M : ℝ)⁻¹ • intVecToReal (a + (2 * k : ℤ) • finiteIndex c)) 0 ≠ 0 := by
      have e2 : (M : ℝ)⁻¹ • intVecToReal (a + (2 * k : ℤ) • finiteIndex c) + 0 = ((2 : ℕ) : ℝ)⁻¹ • intVecToReal (finiteIndex c) + (M : ℝ)⁻¹ • intVecToReal a := by
        have h0 : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hM.ne'
        have : (M : ℝ) = 4 * k := by exact_mod_cast hk
        funext i
        simp only [intVecToReal, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
        push_cast; field_simp; linear_combination -(finiteIndex c i : ℝ) * this
      rw [levelTheta_eq_twistedTheta, twistedTheta_eq] at hc
      rw [twistedTheta_eq, e2]
      exact mul_ne_zero (ex_ne_zero _) (right_ne_zero_of_mul hc)
    have h1 := key (a + (2 * k : ℤ) • finiteIndex c) 0
    rw [mulVec_zero, hTailTransform, ← mul_assoc] at h1
    rw [← mul_right_cancel₀ hTailNeZero h1]
    have h2 := sympForm_symplectic_invariant γ (intVecToReal a) (intVecToReal (finiteIndex c))
    rw [show toR (intToRat γ.1) *ᵥ intVecToReal a = _ from (intCast_mulVec5 γ.1 _).symm,
      show toR (intToRat γ.1) *ᵥ intVecToReal (finiteIndex c) = _ from (intCast_mulVec5 γ.1 _).symm, hγ, hγ] at h2
    have h3 := (sympForm_intCast (B *ᵥ (a + (2 * k : ℤ) • finiteIndex c)) (a + (2 * k : ℤ) • finiteIndex c)).symm
    rw [mulVec_add B, mulVec_smul B] at h3
    simp only [intCast_add, intCast_zsmul2, sympForm_add_left, sympForm_add_right, sympForm_smul_left, sympForm_smul_right, sympForm_antisymm (intVecToReal a) (intVecToReal (B *ᵥ finiteIndex c))] at h2 h3
    simp only [sympForm_intCast] at h2 h3
    have h4 := congrArg ofReal h2
    have h5 := congrArg ofReal h3
    have hMEqFourK : (M : ℂ) = 4 * k := by exact_mod_cast hk
    push_cast at h4 h5
    rw [mulVec_add B, mulVec_smul B, h5, ← mul_one (ex (_ / (M : ℂ))),
      ← ex_intCast (symplecticPairing (B *ᵥ finiteIndex c) a - M * symplecticPairing (B *ᵥ a) (B *ᵥ finiteIndex c) + k * symplecticPairing (B *ᵥ finiteIndex c) (finiteIndex c)), ← ex_add]
    congr 2
    push_cast; field_simp
    rw [hMEqFourK] at h4 ⊢
    linear_combination (-1 / 4 : ℂ) * h4
  funext c
  have h1 := key (finiteIndex c) y
  rw [← hq (finiteIndex c), mul_assoc, ← levelTheta_eq_twistedTheta, ← levelTheta_eq_twistedTheta] at h1
  exact mul_left_cancel₀ (ex_ne_zero _) h1

end MixedShimura2.B
