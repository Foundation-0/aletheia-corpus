/- Reading edition
Defines theta functions with characteristics and mixed theta functions of size g+r,
proving series formulas, parity, integer shift laws, nonvanishing half shifts and a
quartic Riemann theta relation.
-/

import P.Siegel.T.ThetaQuarticAdditionFormula
set_option autoImplicit false

noncomputable section
namespace MixedShimura2.IsKeyConsistent
open Matrix Complex Filter Topology Siegel2 Siegel2.GaloisActionOnDomainPoints Siegel2.uniformHeightOrSubspace Siegel2.IsKeyConsistent
variable {g r : ℕ}

def intMatrixCastLinearMap (g : ℕ) : (Fin g → ℂ) →ₗ[ℂ] (SymplecticIndex g → ℂ) where
  toFun z := Sum.elim z 0
  map_add' a b := by ext (i | i) <;> simp
  map_smul' a b := by ext (i | i) <;> simp
theorem embedFirst_comp_inl (z : Fin g → ℂ) : intMatrixCastLinearMap g z ∘ .inl = z := rfl
theorem embedFirst_comp_inr (z : Fin g → ℂ) : intMatrixCastLinearMap g z ∘ .inr = 0 := rfl
def thetaChar (τ : CoordinateFamily g) (x : SymplecticIndex g → ℂ) (z : Fin g → ℂ) : ℂ := complexEquality τ (x + intMatrixCastLinearMap g z) * ex (-(x ∘ .inr ⬝ᵥ z) / 2)

theorem thetaChar_eq_tsum2 (τ : CoordinateFamily g) (x : SymplecticIndex g → ℂ) (z : Fin g → ℂ) : thetaChar τ x z = ∑' n, ex ((matrixCentralizer n - x ∘ .inr) ⬝ᵥ τ *ᵥ (matrixCentralizer n - x ∘ .inr) / 2 +
    (matrixCentralizer n - x ∘ .inr) ⬝ᵥ (x ∘ .inl + z) + x ∘ .inr ⬝ᵥ x ∘ .inl / 2) := by
  rw [thetaChar, complexEquality, ← tsum_mul_right]
  congr 1; ext n
  have e1 : (x + intMatrixCastLinearMap g z) ∘ .inl = x ∘ .inl + z := rfl
  have e2 : (x + intMatrixCastLinearMap g z) ∘ .inr = x ∘ .inr := funext fun i => add_zero _
  rw [term, e1, e2, ← ex_add, dotProduct_add (x ∘ .inr)]
  congr 1; ring
theorem thetaChar_zero (τ : CoordinateFamily g) (x : SymplecticIndex g → ℂ) : thetaChar τ x 0 = complexEquality τ x := by simp [thetaChar, ex_zero]
theorem theta_neg_neg (τ : CoordinateFamily g) (x : SymplecticIndex g → ℂ) (z : Fin g → ℂ) : thetaChar τ (-x) (-z) = thetaChar τ x z := by
  rw [thetaChar, thetaChar, map_neg, ← neg_add, theta_neg, show (-x) ∘ Sum.inr = -(x ∘ .inr) from rfl, neg_dotProduct_neg]
theorem thetaChar_add_integer (τ : CoordinateFamily g) (x : SymplecticIndex g → ℂ) (z : Fin g → ℂ) (n : AuxVar2 g) :
    thetaChar τ (x + matrixCentralizer n) z = ex (signMatrix n / 2 + logDeriv2 (J (Fin g) ℤ) (matrixCentralizer n) x / 2) * thetaChar τ x z := by
  rw [thetaChar, thetaChar, add_right_comm, theta_add_lattice_shift2, show GaloisActionOnDomainPoints.ratIndicator n = ex (signMatrix n / 2) by rw [GaloisActionOnDomainPoints.ratIndicator, intCast_dotProduct]; rfl, mul_right_comm,
    mul_comm (complexEquality _ _), ← mul_assoc, form_add_right, pairing_J_eq _ (intMatrixCastLinearMap g z), embedFirst_comp_inl, embedFirst_comp_inr, show (x + matrixCentralizer n) ∘ Sum.inr = x ∘ .inr + matrixCentralizer n ∘ .inr from rfl]
  simp only [← ex_add, add_dotProduct, dotProduct_zero]
  congr 2; ring
theorem thetaChar_riemann_quartic {τ : CoordinateFamily g} (h : τ ∈ siegelProof g) {a b c d y : SymplecticIndex g → ℂ} {p q s t w : Fin g → ℂ} (e : a + b + c + d + y + y = 0)
    (e' : p + q + s + t + w + w = 0) : 2 ^ g * (thetaChar τ a p * thetaChar τ b q * thetaChar τ c s * thetaChar τ d t) =
      ∑ m : SymplecticIndex g → Fin 2, ex (logDeriv2 (J (Fin g) ℤ) y (matrixCentralizer (basisThreePointLimit m)) / 2) *
        (thetaChar τ (a + y + (2 : ℂ)⁻¹ • matrixCentralizer (basisThreePointLimit m)) (p + w) * thetaChar τ (b + y + (2 : ℂ)⁻¹ • matrixCentralizer (basisThreePointLimit m)) (q + w) *
          thetaChar τ (c + y + (2 : ℂ)⁻¹ • matrixCentralizer (basisThreePointLimit m)) (s + w) * thetaChar τ (d + y + (2 : ℂ)⁻¹ • matrixCentralizer (basisThreePointLimit m)) (t + w)) := by
  have R := exists_complex_compatible_form h (a := a + intMatrixCastLinearMap g p) (b := b + intMatrixCastLinearMap g q) (c := c + intMatrixCastLinearMap g s) (d := d + intMatrixCastLinearMap g t) (y := y + intMatrixCastLinearMap g w) (by
    have := congrArg (intMatrixCastLinearMap g) e'
    simp only [map_add, map_zero] at this
    linear_combination e + this)
  have e2 : a ∘ .inr + b ∘ .inr + c ∘ .inr + d ∘ .inr + y ∘ .inr + y ∘ .inr = 0 := congrArg (· ∘ Sum.inr) e
  simp only [thetaChar]
  refine Eq.trans (by ring) ((congrArg (· * (ex (-(a ∘ .inr ⬝ᵥ p) / 2) * ex (-(b ∘ .inr ⬝ᵥ q) / 2) * ex (-(c ∘ .inr ⬝ᵥ s) / 2) *
    ex (-(d ∘ .inr ⬝ᵥ t) / 2))) R).trans ((Finset.sum_mul _ _ _).trans (Finset.sum_congr rfl fun m _ => ?_)))
  generalize matrixCentralizer (basisThreePointLimit m) = μ
  have u : ∀ x z, x + y + (2 : ℂ)⁻¹ • μ + intMatrixCastLinearMap g (z + w) = x + intMatrixCastLinearMap g z + (y + intMatrixCastLinearMap g w) + (2 : ℂ)⁻¹ • μ := fun x z => by
    rw [map_add]; abel
  have scaled_C_zero_add_beta_le_C_zero_aux : ∀ x : SymplecticIndex g → ℂ, (x + y + (2 : ℂ)⁻¹ • μ) ∘ .inr = x ∘ .inr + y ∘ .inr + (2 : ℂ)⁻¹ • μ ∘ .inr := fun _ => rfl
  have r1 := shifted_dot_sum_eq e2 e'
  have hDotProductEq := congrArg (μ ∘ .inr ⬝ᵥ ·) e'
  rw [u, u, u, u, mul_mul_mul_comm (complexEquality _ _), mul_mul_mul_comm (_ * complexEquality _ _), mul_mul_mul_comm (_ * complexEquality _ _), mul_right_comm,
    ← mul_assoc (ex (logDeriv2 _ y _ / 2)), mul_right_comm (ex (logDeriv2 _ y _ / 2))]
  simp only [← ex_add, scaled_C_zero_add_beta_le_C_zero_aux, form_add_left, pairing_J_eq (intMatrixCastLinearMap g w), add_dotProduct _ (_ • _), smul_dotProduct, dotProduct_add (μ ∘ .inr), embedFirst_comp_inl, embedFirst_comp_inr,
    zero_dotProduct, dotProduct_zero, dotProduct_comm w, smul_eq_mul] at hDotProductEq ⊢
  congr 2
  linear_combination r1 / 2 + hDotProductEq / 4
theorem exists_halfShift_thetaChar_ne_zero {τ : CoordinateFamily g} (hτ : τ ∈ siegelProof g) (x : SymplecticIndex g → ℂ) (z : Fin g → ℂ) : ∃ m, thetaChar τ (x + (2 : ℂ)⁻¹ • matrixCentralizer m) z ≠ 0 := by
  by_contra! z0
  replace z0 : ∀ m, complexEquality τ (x + intMatrixCastLinearMap g z + (2 : ℂ)⁻¹ • matrixCentralizer m) = 0 := fun m =>
    add_right_comm x _ _ ▸ (mul_eq_zero.1 (z0 m)).resolve_right (ex_ne_zero _)
  generalize x + intMatrixCastLinearMap g z = x at z0
  obtain ⟨p, hp⟩ := Function.ne_iff.1 (theta_ne_zero2 hτ)
  replace hp : complexEquality τ p ≠ 0 := hp
  have hAnalyticOnNhd := fun p => ((lineHolomorphic_theta hτ).2 p (-(x + x))).differentiableOn.analyticOnNhd isOpen_univ
  rcases (hAnalyticOnNhd (x + x + p)).eq_zero_or_eq_zero_of_mul_eq_zero (hAnalyticOnNhd p) (fun t _ => by
    have := exists_complex_compatible_form hτ (a := x + x + p + t • -(x + x)) (b := p + t • -(x + x)) (c := p) (d := -p)
      (y := -(x + (p + t • -(x + x)))) (by abel)
    rw [show x + x + p + t • -(x + x) + -(x + (p + t • -(x + x))) = x by abel] at this
    simpa only [z0, theta_neg, zero_mul, mul_zero, Finset.sum_const_zero, mul_eq_zero, hp, or_false,
      pow_ne_zero g (two_ne_zero' ℂ), false_or] using this) isPreconnected_univ with w | w
  · exact hp (by simpa only [one_smul, add_neg_cancel_comm] using w 1 trivial)
  · exact hp (by simpa using w 0 trivial)
theorem differentiable_thetaChar_line {τ : CoordinateFamily g} (h : τ ∈ siegelProof g) (x : SymplecticIndex g → ℂ) (z v : Fin g → ℂ) :
    Differentiable ℂ fun s : ℂ => thetaChar τ x (z + s • v) := by
  simp only [thetaChar, map_add, map_smul, ← add_assoc, dotProduct_add, dotProduct_smul, smul_eq_mul]
  exact ((lineHolomorphic_theta h).2 _ _).mul (by fun_prop)

theorem ex_pow (a : ℂ) (n : ℕ) : ex a ^ n = ex (n * a) := by rw [← zpow_natCast, ← ex_int_mul2, Int.cast_natCast]
theorem exists_root_of_pow_eq {M : ℕ} (h : 0 < M) (k : ℤ) : ∃ n : ℕ, ex (1 / (8 * M ^ 2)) ^ n = ex (k / (2 * M)) := by
  obtain ⟨n, s, e⟩ : ∃ (n : ℕ) (s : ℤ), n = k + 2 * M * s := ⟨(k % (2 * M)).toNat, -(k / (2 * M)), by
    rw [Int.toNat_of_nonneg (Int.emod_nonneg _ (by omega)), Int.emod_def]; ring⟩
  have : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.2 h.ne'
  refine ⟨4 * M * n, (ex_pow _ _).trans (ex_add_int2 s ?_)⟩
  have e := congrArg (Int.cast : ℤ → ℂ) e
  push_cast at e ⊢
  rw [e]; field_simp; ring
def liftToIntegerVector {M : ℕ} (c : LayeredIndex g M) : AuxVar2 g := fun i => ((c i : ℕ) : ℤ)
def thetaWithCharacteristic2 (M : ℕ) (τ : CoordinateFamily g) (a : AuxVar2 g) : (Fin g → ℂ) → ℂ := thetaChar τ ((M : ℂ)⁻¹ • matrixCentralizer a)
theorem levelTheta_neg (M : ℕ) (τ : CoordinateFamily g) (a : AuxVar2 g) (z : Fin g → ℂ) : thetaWithCharacteristic2 M τ (-a) (-z) = thetaWithCharacteristic2 M τ a z := by
  rw [thetaWithCharacteristic2, thetaWithCharacteristic2, map_neg, smul_neg, theta_neg_neg]
theorem levelTheta_zero_eq_nullValue {M : ℕ} (τ : CoordinateFamily g) (c : LayeredIndex g M) : thetaWithCharacteristic2 M τ (liftToIntegerVector c) 0 = thetaConstantAtLevel M τ c :=
  (thetaChar_zero _ _).trans ((theta_rational_eq τ (liftToIntegerVector c) M).symm.trans (by simp [thetaConstantAtLevel, liftToIntegerVector]))
theorem reduce2 {M : ℕ} (h : 0 < M) (a : AuxVar2 g) : ∃ (c : LayeredIndex g M) (k : ℤ), (∀ i, (M : ℤ) ∣ a i - liftToIntegerVector c i) ∧
    ∀ τ z, thetaWithCharacteristic2 M τ a z = ex (k / (2 * M)) * thetaWithCharacteristic2 M τ (liftToIntegerVector c) z := by
  have m0 : (0 : ℤ) < M := Int.natCast_pos.2 h
  have : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.2 h.ne'
  obtain ⟨c, n, rfl⟩ : ∃ (c : LayeredIndex g M) (n : AuxVar2 g), a = liftToIntegerVector c + (M : ℤ) • n :=
    ⟨fun i => ⟨(a i % M).toNat, (Int.toNat_lt (Int.emod_nonneg _ m0.ne')).2 (Int.emod_lt_of_pos _ m0)⟩, fun i => a i / M,
      funext fun i => (Int.emod_add_mul_ediv _ _).symm.trans
        (congrArg (· + _) (Int.toNat_of_nonneg (Int.emod_nonneg _ m0.ne')).symm)⟩
  refine ⟨c, M * signMatrix n + toFamily2 n (liftToIntegerVector c), fun i => ⟨n i, add_sub_cancel_left _ _⟩, fun τ z => ?_⟩
  rw [thetaWithCharacteristic2, thetaWithCharacteristic2, map_add, intVecToComplex_zsmul, smul_add, Int.cast_natCast, inv_smul_smul₀ this, thetaChar_add_integer, form_smul_right, form_intCast_eq]
  congr 2; push_cast; field_simp
theorem cellsFromWires {h : ℕ} (h0 : 0 < h) {κ : Type} (a m : κ → ℤ) :
    (((2 * h : ℕ) : ℂ))⁻¹ • matrixCentralizer (a + (h : ℤ) • m) = (((2 * h : ℕ) : ℂ))⁻¹ • matrixCentralizer a + (2 : ℂ)⁻¹ • matrixCentralizer m := by
  have : (h : ℂ) ≠ 0 := Nat.cast_ne_zero.2 h0.ne'
  rw [map_add, intVecToComplex_zsmul, smul_add, smul_smul]; congr 2; push_cast; field_simp
theorem weightLevelSet {M : ℕ} (h4 : 4 ∣ M) (h : 0 < M) {τ : CoordinateFamily g} (hτ : τ ∈ siegelProof g) (a : AuxVar2 g) :
    ∃ p : LayeredIndex g M, thetaConstantAtLevel M τ p ≠ 0 ∧ ∀ i, 2 ∣ a i + liftToIntegerVector p i := by
  obtain ⟨q, rfl⟩ : ∃ q, M = 2 * (2 * q) := h4.imp fun _ e => by omega
  obtain ⟨m, hm⟩ := exists_halfShift_thetaChar_ne_zero hτ ((((2 * (2 * q) : ℕ) : ℂ))⁻¹ • matrixCentralizer a) 0
  rw [← cellsFromWires (by omega)] at hm
  obtain ⟨p, k, d, e⟩ := reduce2 h (a + ((2 * q : ℕ) : ℤ) • m)
  refine ⟨p, levelTheta_zero_eq_nullValue τ p ▸ right_ne_zero_of_mul ((e τ 0).symm.trans_ne hm), fun i => ?_⟩
  obtain ⟨t, ht⟩ := d i
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at ht
  push_cast at ht
  exact ⟨2 * q * t - q * m i + liftToIntegerVector p i, by linear_combination ht⟩
theorem theta_addition_formula2 {M : ℕ} (h2 : 2 ∣ M) (h : 0 < M) {a b c d s : AuxVar2 g} (e : a + b + c + d = s + s) :
    ∃ (n : (SymplecticIndex g → Fin 2) → ℕ) (p : (SymplecticIndex g → Fin 2) → Fin 4 → LayeredIndex g M), ∀ τ ∈ siegelProof g, ∀ x y z u w, x + y + z + u + w + w = 0 →
      2 ^ g * (thetaWithCharacteristic2 M τ a x * thetaWithCharacteristic2 M τ b y * thetaWithCharacteristic2 M τ c z * thetaWithCharacteristic2 M τ d u) = ∑ η, ex (1 / (8 * M ^ 2)) ^ n η *
        (thetaWithCharacteristic2 M τ (liftToIntegerVector (p η 0)) (-(z + w)) * thetaWithCharacteristic2 M τ (liftToIntegerVector (p η 1)) (-(u + w)) * thetaWithCharacteristic2 M τ (liftToIntegerVector (p η 2)) (x + w) *
          thetaWithCharacteristic2 M τ (liftToIntegerVector (p η 3)) (-(y + w))) := by
  obtain ⟨q, rfl⟩ := h2
  choose C k _ H using reduce2 (g := g) h
  choose N hN using exists_root_of_pow_eq h
  let f : AuxVar2 g → (SymplecticIndex g → Fin 2) → AuxVar2 g := fun a η => a + -s + (q : ℤ) • basisThreePointLimit η
  refine ⟨fun η => N (toFamily2 (-s) (basisThreePointLimit η) + k (f a η) + k (-f b η) + k (-f c η) + k (-f d η)),
    fun η => ![C (-f c η), C (-f d η), C (f a η), C (-f b η)], fun τ hτ x y z u w e' => ?_⟩
  refine (thetaChar_riemann_quartic hτ (y := (((2 * q : ℕ) : ℂ))⁻¹ • matrixCentralizer (-s)) (by
    simp only [← smul_add, ← map_add]; rw [e]; simp) e').trans (Finset.sum_congr rfl fun η _ => ?_)
  simp only [← smul_add, ← map_add, ← cellsFromWires (show 0 < q by omega)]
  change _ * (thetaWithCharacteristic2 _ τ (f a η) _ * thetaWithCharacteristic2 _ τ (f b η) _ * thetaWithCharacteristic2 _ τ (f c η) _ * thetaWithCharacteristic2 _ τ (f d η) _) = _ * (thetaWithCharacteristic2 _ τ (liftToIntegerVector (C (-f c η))) _ *
    thetaWithCharacteristic2 _ τ (liftToIntegerVector (C (-f d η))) _ * thetaWithCharacteristic2 _ τ (liftToIntegerVector (C (f a η))) _ * thetaWithCharacteristic2 _ τ (liftToIntegerVector (C (-f b η))) _)
  rw [← levelTheta_neg _ _ (f b η), ← levelTheta_neg _ _ (f c η), ← levelTheta_neg _ _ (f d η), H (f a η), H (-f b η), H (-f c η), H (-f d η), hN,
    form_smul_left, form_intCast_eq]
  simp only [Int.cast_add, add_div, ex_add]
  rw [inv_mul_eq_div, div_div, mul_comm _ (2 : ℂ)]
  ring

abbrev restrictToFirst {R : Type} (Y : SymplecticIndex (g + r) → R) : SymplecticIndex g → R := Y ∘ Sum.map (Fin.castAdd r) (Fin.castAdd r)
abbrev lowerTailCoords {R : Type} (Y : SymplecticIndex (g + r) → R) : Fin r → R := (Y ∘ .inl) ∘ Fin.natAdd g
abbrev segmentProfile {R : Type} (Y : SymplecticIndex (g + r) → R) : Fin r → R := (Y ∘ .inr) ∘ Fin.natAdd g
theorem dotProduct_split (u v : Fin (g + r) → ℂ) :
    u ⬝ᵥ v = u ∘ Fin.castAdd r ⬝ᵥ v ∘ Fin.castAdd r + u ∘ Fin.natAdd g ⬝ᵥ v ∘ Fin.natAdd g := Fin.sum_univ_add _
theorem symplecticForm_split (X Y : SymplecticIndex (g + r) → ℂ) :
    logDeriv2 (J _ ℤ) X Y = logDeriv2 (J _ ℤ) (restrictToFirst X) (restrictToFirst Y) + (segmentProfile X ⬝ᵥ lowerTailCoords Y - lowerTailCoords X ⬝ᵥ segmentProfile Y) := by
  rw [pairing_J_eq, pairing_J_eq, dotProduct_split, dotProduct_split]
  change -(restrictToFirst X ∘ .inl ⬝ᵥ restrictToFirst Y ∘ .inr + _) + (restrictToFirst X ∘ .inr ⬝ᵥ restrictToFirst Y ∘ .inl + _) = _
  ring
def hScaleBound11 (T : CoordinateFamily (g + r)) (Y : SymplecticIndex (g + r) → ℂ) : ℂ :=
  thetaChar (T.submatrix (Fin.castAdd r) (Fin.castAdd r)) (restrictToFirst Y) (-(T.submatrix (Fin.castAdd r) (Fin.natAdd g) *ᵥ segmentProfile Y)) *
    ex (segmentProfile Y ⬝ᵥ (T.submatrix (Fin.natAdd g) (Fin.natAdd g) *ᵥ segmentProfile Y - lowerTailCoords Y) / 2)
theorem mixedTheta_eq_tsum2 {T : CoordinateFamily (g + r)} (h : T.IsSymm) (Y : SymplecticIndex (g + r) → ℂ) (U : (Fin g → ℤ) → Fin (g + r) → ℂ)
    (h1 : ∀ n, U n ∘ Fin.castAdd r = matrixCentralizer n - restrictToFirst Y ∘ .inr) (h2 : ∀ n, U n ∘ Fin.natAdd g = -segmentProfile Y) :
    hScaleBound11 T Y = ∑' n, ex (U n ⬝ᵥ T *ᵥ U n / 2 + U n ⬝ᵥ Y ∘ .inl + Y ∘ .inr ⬝ᵥ Y ∘ .inl / 2) := by
  rw [hScaleBound11, thetaChar_eq_tsum2, ← tsum_mul_right]
  congr 1; ext n
  have a : ∀ {k : ℕ} (f : Fin k → _), (T *ᵥ U n) ∘ f = T.submatrix f (Fin.castAdd r) *ᵥ U n ∘ Fin.castAdd r +
      T.submatrix f (Fin.natAdd g) *ᵥ U n ∘ Fin.natAdd g := fun f => funext fun i => dotProduct_split _ _
  have b : T.submatrix (Fin.natAdd g) (Fin.castAdd r) = (T.submatrix (Fin.castAdd r) (Fin.natAdd g))ᵀ := by
    rw [transpose_submatrix, h.eq]
  rw [← ex_add, dotProduct_split (U n), dotProduct_split (U n), dotProduct_split (Y ∘ .inr), a, a, b, h1, h2, mulVec_transpose]
  change ex _ = ex (_ + (_ ⬝ᵥ restrictToFirst Y ∘ .inl + _) + (restrictToFirst Y ∘ .inr ⬝ᵥ restrictToFirst Y ∘ .inl + _) / 2)
  generalize matrixCentralizer n - restrictToFirst Y ∘ .inr = u
  simp only [dotProduct_add, dotProduct_sub, mulVec_neg, dotProduct_neg, neg_dotProduct, dotProduct_comm _ (u ᵥ* _),
    ← dotProduct_mulVec]
  congr 1; ring
theorem mixedTheta_neg (T : CoordinateFamily (g + r)) (Y : SymplecticIndex (g + r) → ℂ) : hScaleBound11 T (-Y) = hScaleBound11 T Y := by
  rw [hScaleBound11, hScaleBound11, show restrictToFirst (-Y) = -restrictToFirst Y from rfl, show segmentProfile (-Y) = -segmentProfile Y from rfl, show lowerTailCoords (-Y) = -lowerTailCoords Y from rfl, mulVec_neg,
    mulVec_neg, theta_neg_neg, ← neg_sub', neg_dotProduct_neg]
theorem mixedTheta_of_tail_zero (T : CoordinateFamily (g + r)) {Y : SymplecticIndex (g + r) → ℂ} (h : segmentProfile Y = 0) :
    hScaleBound11 T Y = complexEquality (T.submatrix (Fin.castAdd r) (Fin.castAdd r)) (restrictToFirst Y) := by
  simp [hScaleBound11, h, thetaChar_zero, ex_zero]
theorem mixedTheta_add_integer (T : CoordinateFamily (g + r)) (Y : SymplecticIndex (g + r) → ℂ) {D : SymplecticIndex (g + r) → ℂ} {n : AuxVar2 g} (h1 : restrictToFirst D = matrixCentralizer n) (h2 : segmentProfile D = 0) :
    hScaleBound11 T (Y + D) = ex (signMatrix n / 2 + logDeriv2 (J _ ℤ) D Y / 2) * hScaleBound11 T Y := by
  rw [hScaleBound11, hScaleBound11, show restrictToFirst (Y + D) = restrictToFirst Y + restrictToFirst D from rfl, show segmentProfile (Y + D) = segmentProfile Y + segmentProfile D from rfl,
    show lowerTailCoords (Y + D) = lowerTailCoords Y + lowerTailCoords D from rfl, symplecticForm_split, h1, h2, add_zero, thetaChar_add_integer, mul_right_comm, mul_comm (thetaChar _ _ _), ← mul_assoc]
  simp only [← ex_add, dotProduct_add, dotProduct_sub, zero_dotProduct, dotProduct_comm (lowerTailCoords D)]
  congr 2; ring
section
variable {T : CoordinateFamily (g + r)} (h : T.submatrix (Fin.castAdd r) (Fin.castAdd r) ∈ siegelProof g) {H : AuxVar2 g → SymplecticIndex (g + r) → ℂ}
  (h1 : ∀ m, restrictToFirst (H m) = matrixCentralizer m) (h2 : ∀ m, segmentProfile (H m) = 0) (h3 : ∀ m, lowerTailCoords (H m) = 0)
include h1 h2 h3
theorem mixedTheta_halfShift (Y : SymplecticIndex (g + r) → ℂ) (m : AuxVar2 g) : hScaleBound11 T (Y + (2 : ℂ)⁻¹ • H m) =
    thetaChar (T.submatrix (Fin.castAdd r) (Fin.castAdd r)) (restrictToFirst Y + (2 : ℂ)⁻¹ • matrixCentralizer m)
      (-(T.submatrix (Fin.castAdd r) (Fin.natAdd g) *ᵥ segmentProfile Y)) *
    ex (segmentProfile Y ⬝ᵥ (T.submatrix (Fin.natAdd g) (Fin.natAdd g) *ᵥ segmentProfile Y - lowerTailCoords Y) / 2) := by
  rw [hScaleBound11, show restrictToFirst (Y + (2 : ℂ)⁻¹ • H m) = restrictToFirst Y + (2 : ℂ)⁻¹ • restrictToFirst (H m) from rfl,
    show segmentProfile (Y + (2 : ℂ)⁻¹ • H m) = segmentProfile Y + (2 : ℂ)⁻¹ • segmentProfile (H m) from rfl,
    show lowerTailCoords (Y + (2 : ℂ)⁻¹ • H m) = lowerTailCoords Y + (2 : ℂ)⁻¹ • lowerTailCoords (H m) from rfl, h1, h2, h3, smul_zero, add_zero, add_zero]
include h
theorem exists_halfShift_mixedTheta_ne_zero (Y : SymplecticIndex (g + r) → ℂ) : ∃ m, hScaleBound11 T (Y + (2 : ℂ)⁻¹ • H m) ≠ 0 :=
  (exists_halfShift_thetaChar_ne_zero h _ _).imp fun m a => (mixedTheta_halfShift h1 h2 h3 Y m).trans_ne (mul_ne_zero a (ex_ne_zero _))
theorem mixedTheta_riemann_relation {a b c d y : SymplecticIndex (g + r) → ℂ} (e : a + b + c + d + y + y = 0) :
    2 ^ g * (hScaleBound11 T a * hScaleBound11 T b * hScaleBound11 T c * hScaleBound11 T d) = ∑ m : SymplecticIndex g → Fin 2, ex (logDeriv2 (J _ ℤ) y (H (basisThreePointLimit m)) / 2) *
      (hScaleBound11 T (a + y + (2 : ℂ)⁻¹ • H (basisThreePointLimit m)) * hScaleBound11 T (b + y + (2 : ℂ)⁻¹ • H (basisThreePointLimit m)) * hScaleBound11 T (c + y + (2 : ℂ)⁻¹ • H (basisThreePointLimit m)) *
        hScaleBound11 T (d + y + (2 : ℂ)⁻¹ • H (basisThreePointLimit m))) := by
  have e1 : restrictToFirst a + restrictToFirst b + restrictToFirst c + restrictToFirst d + restrictToFirst y + restrictToFirst y = 0 := congrArg restrictToFirst e
  have e2 : segmentProfile a + segmentProfile b + segmentProfile c + segmentProfile d + segmentProfile y + segmentProfile y = 0 := congrArg segmentProfile e
  have hUnitBSumZero : lowerTailCoords a + lowerTailCoords b + lowerTailCoords c + lowerTailCoords d + lowerTailCoords y + lowerTailCoords y = 0 := congrArg lowerTailCoords e
  have x1 : ∀ x, restrictToFirst (x + y) = restrictToFirst x + restrictToFirst y := fun _ => rfl
  have scaled_C_zero_add_beta_le_C_zero_aux : ∀ x, segmentProfile (x + y) = segmentProfile x + segmentProfile y := fun _ => rfl
  have hUnitBAddY : ∀ x, lowerTailCoords (x + y) = lowerTailCoords x + lowerTailCoords y := fun _ => rfl
  simp only [mixedTheta_halfShift h1 h2 h3, symplecticForm_split, h1, h2, h3, dotProduct_zero, sub_zero, add_zero, x1, scaled_C_zero_add_beta_le_C_zero_aux, hUnitBAddY, mulVec_add, neg_add,
    add_sub_add_comm]
  simp only [hScaleBound11]
  generalize T.submatrix (Fin.castAdd r) (Fin.natAdd g) = Z, T.submatrix (Fin.natAdd g) (Fin.natAdd g) = W
  have z := congrArg (Z *ᵥ ·) e2
  have w := congrArg (W *ᵥ ·) e2
  simp only [mulVec_add, mulVec_zero] at z w
  have R := thetaChar_riemann_quartic h e1 (p := -(Z *ᵥ segmentProfile a)) (q := -(Z *ᵥ segmentProfile b)) (s := -(Z *ᵥ segmentProfile c)) (t := -(Z *ᵥ segmentProfile d)) (w := -(Z *ᵥ segmentProfile y))
    (by linear_combination -z)
  have q := congrArg (fun t => ex (t / 2)) (shifted_dot_sum_eq e2 (a' := W *ᵥ segmentProfile a - lowerTailCoords a) (b' := W *ᵥ segmentProfile b - lowerTailCoords b) (c' := W *ᵥ segmentProfile c - lowerTailCoords c)
    (d' := W *ᵥ segmentProfile d - lowerTailCoords d) (p' := W *ᵥ segmentProfile y - lowerTailCoords y) (by linear_combination w - hUnitBSumZero))
  simp only [add_div, ex_add] at q
  refine Eq.trans (by ring) ((congrArg₂ (· * ·) R q.symm).trans ((Finset.sum_mul _ _ _).trans
    (Finset.sum_congr rfl fun m _ => by ring)))
end

end MixedShimura2.IsKeyConsistent
