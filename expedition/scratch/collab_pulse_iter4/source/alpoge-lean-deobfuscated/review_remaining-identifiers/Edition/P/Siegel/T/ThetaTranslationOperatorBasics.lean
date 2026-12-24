/- Reading edition
Develops the exponential character, integer lattices of complex vectors, the integral
alternating form, entire-type functions, and the theta translation operators with their
composition and invariance laws.
-/

import P.Siegel.S.SiegelThetaAndLieDomainFoundations
set_option autoImplicit false

noncomputable section
namespace Siegel2.GaloisActionOnDomainPoints
open Matrix Complex Filter Topology

theorem ex_add (a b : ℂ) : ex (a + b) = ex a * ex b := by simp [ex, mul_add, exp_add]
theorem ex_zero : ex 0 = 1 := by simp [ex]
theorem ex_ne_zero (a : ℂ) : ex a ≠ 0 := exp_ne_zero _
theorem ex_intCast (n : ℤ) : ex n = 1 := by
  unfold ex; rw [mul_comm]; exact exp_int_mul_two_pi_mul_I n
theorem exists_int_of_ex_eq_one {a : ℂ} (h : ex a = 1) : ∃ n : ℤ, a = n := by
  obtain ⟨n, hn⟩ := exp_eq_one_iff.1 h
  exact ⟨n, mul_left_cancel₀ two_pi_I_ne_zero (by rw [hn]; ring)⟩
theorem ex_add_int2 {a b : ℂ} (n : ℤ) (h : a = b + n) : ex a = ex b := by rw [h, ex_add, ex_intCast, mul_one]
theorem ex_eq_exp_value {a b : ℂ} (h : ex a = ex b) : ∃ n : ℤ, a = b + n := by
  obtain ⟨n, hn⟩ := exists_int_of_ex_eq_one (a := a - b) (mul_right_cancel₀ (ex_ne_zero b) (by rw [← ex_add, one_mul, sub_add_cancel, h]))
  exact ⟨n, by rw [← hn]; ring⟩
theorem norm_ex2 (a : ℂ) : ‖ex a‖ = Real.exp (-(2 * Real.pi * a.im)) := by
  unfold ex; rw [norm_exp]; congr 1; simp
theorem ex_int_mul2 (a : ℂ) (n : ℤ) : ex (n * a) = ex a ^ n := by
  unfold ex; rw [← exp_int_mul]; congr 1; ring
@[fun_prop] theorem ex_differentiable : Differentiable ℂ ex := by unfold ex; fun_prop
@[fun_prop] theorem ex_continuous : Continuous ex := ex_differentiable.continuous

variable {ι : Type} [Fintype ι] [DecidableEq ι]

def hMem8 : Matrix ι ι ℤ →+* Matrix ι ι ℂ := (Int.castRingHom ℂ).mapMatrix
def local_rules : Matrix ι ι ℝ →+* Matrix ι ι ℂ := ofRealHom.mapMatrix
def realSquareMatrix : Matrix ι ι ℤ →+* Matrix ι ι ℝ := (Int.castRingHom ℝ).mapMatrix
theorem intToComplex_apply (X : Matrix ι ι ℤ) (i j : ι) : hMem8 X i j = X i j := rfl
theorem realToComplex_apply (X : Matrix ι ι ℝ) (i j : ι) : local_rules X i j = X i j := rfl
theorem intToReal_apply (X : Matrix ι ι ℤ) (i j : ι) : realSquareMatrix X i j = X i j := rfl
theorem intToComplex_transpose (X : Matrix ι ι ℤ) : hMem8 Xᵀ = (hMem8 X)ᵀ := rfl
theorem realToComplex_transpose (X : Matrix ι ι ℝ) : local_rules Xᵀ = (local_rules X)ᵀ := rfl
theorem intToReal_transpose (X : Matrix ι ι ℤ) : realSquareMatrix Xᵀ = (realSquareMatrix X)ᵀ := rfl
theorem ofReal_realMatrix (X : Matrix ι ι ℤ) : local_rules (realSquareMatrix X) = hMem8 X := by ext i j; simp [realToComplex_apply, intToReal_apply, intToComplex_apply]
theorem complexMatrix_smul (n : ℤ) (X : Matrix ι ι ℤ) : hMem8 (n • X) = (n : ℂ) • hMem8 X := by
  ext i j; rw [intToComplex_apply, Matrix.smul_apply, Matrix.smul_apply, intToComplex_apply]; simp

def matrixCentralizer {ι : Type} : (ι → ℤ) →+ (ι → ℂ) where
  toFun m i := m i
  map_zero' := by ext; simp
  map_add' _ _ := by ext; simp
def realPeriodCoords {ι : Type} (r : ι → ℝ) : ι → ℂ := fun i => r i
theorem intVecToComplex_apply {ι : Type} (m : ι → ℤ) (i : ι) : matrixCentralizer m i = m i := rfl
theorem intVecToComplex_zsmul {ι : Type} (n : ℤ) (m : ι → ℤ) : matrixCentralizer (n • m) = (n : ℂ) • matrixCentralizer m := by ext; simp [intVecToComplex_apply]
theorem intToComplex_mulVec_cast (X : Matrix ι ι ℤ) (m : ι → ℤ) : hMem8 X *ᵥ matrixCentralizer m = matrixCentralizer (X *ᵥ m) := by
  ext i; simp [mulVec, dotProduct, intToComplex_apply, intVecToComplex_apply]
theorem realToComplex_mulVec_cast (X : Matrix ι ι ℝ) (m : ι → ℝ) : local_rules X *ᵥ realPeriodCoords m = realPeriodCoords (X *ᵥ m) := by
  ext i; simp [mulVec, dotProduct, realToComplex_apply, realPeriodCoords]
def integerLattice4 (ι : Type) : AddSubgroup (ι → ℂ) := matrixCentralizer.range
def IsTorsionPoint {ι : Type} (y : ι → ℂ) : Prop := ∃ N : ℕ, 0 < N ∧ (N : ℂ) • y ∈ integerLattice4 ι
def IsRealValued {ι : Type} (y : ι → ℂ) : Prop := ∀ i, (y i).im = 0
theorem cast_mem_lattice {ι : Type} (m : ι → ℤ) : matrixCentralizer m ∈ integerLattice4 ι := ⟨m, rfl⟩
theorem mulVec_mem_lattice (X : Matrix ι ι ℤ) {v : ι → ℂ} (h : v ∈ integerLattice4 ι) : hMem8 X *ᵥ v ∈ integerLattice4 ι := by
  obtain ⟨m, rfl⟩ := h; rw [intToComplex_mulVec_cast]; exact cast_mem_lattice _
theorem zsmul_mem_lattice {ι : Type} (n : ℤ) {v : ι → ℂ} (h : v ∈ integerLattice4 ι) : (n : ℂ) • v ∈ integerLattice4 ι := by
  obtain ⟨m, rfl⟩ := h; rw [← intVecToComplex_zsmul]; exact cast_mem_lattice _
theorem nsmul_mem_lattice {ι : Type} (n : ℕ) {v : ι → ℂ} (h : v ∈ integerLattice4 ι) : (n : ℂ) • v ∈ integerLattice4 ι := by
  simpa using zsmul_mem_lattice (n : ℤ) h
theorem smul_mem_lattice_of_dvd2 {ι : Type} {N N' : ℕ} (hd : N ∣ N') {v : ι → ℂ} (h : (N : ℂ) • v ∈ integerLattice4 ι) : (N' : ℂ) • v ∈ integerLattice4 ι := by
  obtain ⟨e, rfl⟩ := hd
  have := nsmul_mem_lattice e h
  rwa [smul_smul, mul_comm, ← Nat.cast_mul] at this
theorem smul_mulVec_mem_lattice (X : Matrix ι ι ℤ) {c : ℂ} {v : ι → ℂ} (h : c • v ∈ integerLattice4 ι) : c • hMem8 X *ᵥ v ∈ integerLattice4 ι := by
  rw [← mulVec_smul]; exact mulVec_mem_lattice X h
theorem IsTorsionPoint.taggedConsistencyRows {ι : Type} {y : ι → ℂ} (h : IsTorsionPoint y) : IsRealValued y := by
  obtain ⟨N, hN, m, hm⟩ := h
  intro i
  have := congrArg im (congrFun hm i)
  simp [intVecToComplex_apply] at this
  rcases this with h | h
  · omega
  · exact h
theorem IsTorsionPoint.add {ι : Type} {x y : ι → ℂ} (hx : IsTorsionPoint x) (hy : IsTorsionPoint y) : IsTorsionPoint (x + y) := by
  obtain ⟨N, hN, h⟩ := hx
  obtain ⟨N', hN', h'⟩ := hy
  exact ⟨N * N', by positivity, by
    rw [smul_add]; exact add_mem (smul_mem_lattice_of_dvd2 (Dvd.intro _ rfl) h) (smul_mem_lattice_of_dvd2 (Dvd.intro_left _ rfl) h')⟩
theorem isRational_of_mem_lattice {ι : Type} {y : ι → ℂ} (h : y ∈ integerLattice4 ι) : IsTorsionPoint y := ⟨1, one_pos, by simpa using h⟩
theorem IsTorsionPoint.isBetweenAt_of_affine {ι : Type} {y : ι → ℂ} (h : IsTorsionPoint y) {D : ℕ} (hD : 0 < D) : IsTorsionPoint ((D : ℂ)⁻¹ • y) := by
  obtain ⟨N, hN, h⟩ := h
  refine ⟨N * D, by positivity, ?_⟩
  have : (D : ℂ) ≠ 0 := by exact_mod_cast hD.ne'
  rw [smul_smul]; convert h using 2; push_cast; field_simp
theorem IsTorsionPoint.mul {y : ι → ℂ} (h : IsTorsionPoint y) (X : Matrix ι ι ℤ) : IsTorsionPoint (hMem8 X *ᵥ y) := by
  obtain ⟨N, hN, h⟩ := h; exact ⟨N, hN, smul_mulVec_mem_lattice X h⟩
theorem isReal_realCoords {ι : Type} (r : ι → ℝ) : IsRealValued (realPeriodCoords r) := fun i => by simp [realPeriodCoords]
theorem IsRealValued.eq {ι : Type} {y : ι → ℂ} (h : IsRealValued y) : y = realPeriodCoords fun i => (y i).re := by
  ext i; apply Complex.ext <;> simp [realPeriodCoords, h i]
omit [DecidableEq ι] in
theorem isRational_ratCast (q : ι → ℚ) : IsTorsionPoint (fun i => (q i : ℂ)) := by
  refine ⟨∏ i, (q i).den, Finset.prod_pos fun i _ => (q i).den_pos, ?_⟩
  have : ∀ i, ∃ n : ℤ, (n : ℂ) = ((∏ i, (q i).den : ℕ) : ℂ) * q i := fun i => by
    obtain ⟨e, he⟩ := Finset.dvd_prod_of_mem (fun i => (q i).den) (Finset.mem_univ i)
    refine ⟨e * (q i).num, ?_⟩
    have h : ((q i).den : ℂ) * q i = (q i).num := by exact_mod_cast Rat.den_mul_eq_num (q i)
    rw [he]; push_cast; rw [← h]; ring
  choose n hn using this
  exact ⟨n, by ext i; simpa [intVecToComplex_apply] using hn i⟩
omit [DecidableEq ι] in
theorem closed_property_of_rational {P : (ι → ℂ) → Prop} (hP : IsClosed {y | P y}) (h : ∀ y, IsTorsionPoint y → P y) {y : ι → ℂ} (hy : IsRealValued y) :
    P y := by
  rw [hy.eq]
  have hd : DenseRange (Pi.map fun _ : ι => (Rat.cast : ℚ → ℝ)) := DenseRange.piMap fun _ => Rat.denseRange_cast
  refine hd.induction_on (p := fun r => P (realPeriodCoords r)) _ (hP.preimage (f := realPeriodCoords) (by unfold realPeriodCoords; fun_prop)) fun q => ?_
  convert h _ (isRational_ratCast q) using 1
  ext i; simp [realPeriodCoords]

def logDeriv2 (Ω : Matrix ι ι ℤ) (x y : ι → ℂ) : ℂ := x ⬝ᵥ hMem8 Ω *ᵥ y
section
variable (Ω : Matrix ι ι ℤ) (x y z : ι → ℂ) (c : ℂ)
theorem form_add_left : logDeriv2 Ω (x + y) z = logDeriv2 Ω x z + logDeriv2 Ω y z := by simp [logDeriv2]
theorem form_add_right : logDeriv2 Ω x (y + z) = logDeriv2 Ω x y + logDeriv2 Ω x z := by simp [logDeriv2, mulVec_add]
theorem form_smul_left : logDeriv2 Ω (c • x) y = c * logDeriv2 Ω x y := by simp [logDeriv2]
theorem form_smul_right : logDeriv2 Ω x (c • y) = c * logDeriv2 Ω x y := by simp [logDeriv2, mulVec_smul]
theorem form_zero_left : logDeriv2 Ω 0 y = 0 := by simp [logDeriv2]
theorem sympForm_intCast : logDeriv2 Ω x 0 = 0 := by simp [logDeriv2]
theorem form_mulVec_mulVec (a : Matrix ι ι ℂ) : logDeriv2 Ω (a *ᵥ x) (a *ᵥ y) = x ⬝ᵥ (aᵀ * hMem8 Ω * a) *ᵥ y := by
  unfold logDeriv2; rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec x, vecMul_transpose]
end
theorem form_lattice_eq_int (Ω : Matrix ι ι ℤ) {x y : ι → ℂ} (hx : x ∈ integerLattice4 ι) (hy : y ∈ integerLattice4 ι) : ∃ n : ℤ, logDeriv2 Ω x y = n := by
  obtain ⟨m, rfl⟩ := hx
  obtain ⟨m', h⟩ := mulVec_mem_lattice Ω hy
  exact ⟨m ⬝ᵥ m', by unfold logDeriv2; rw [← h]; simp [dotProduct, intVecToComplex_apply]⟩
theorem form_real_im_eq_zero (Ω : Matrix ι ι ℤ) {x y : ι → ℂ} (hx : IsRealValued x) (hy : IsRealValued y) : (logDeriv2 Ω x y).im = 0 := by
  rw [hx.eq, hy.eq, logDeriv2, ← ofReal_realMatrix, realToComplex_mulVec_cast]; simp [dotProduct, realPeriodCoords]
structure CoordDual (Ω : Matrix ι ι ℤ) : Prop where
  fiberPerm : Ωᵀ = -Ω
  sq : Ω * Ω = -1
theorem CoordDual.mul_eq_smul_one_of_reverse {Ω : Matrix ι ι ℤ} (h : CoordDual Ω) (x y : ι → ℂ) : logDeriv2 Ω x y + logDeriv2 Ω y x = 0 := by
  unfold logDeriv2
  rw [dotProduct_mulVec y, ← mulVec_transpose, ← intToComplex_transpose, h.fiberPerm, map_neg, neg_mulVec, dotProduct_comm]; simp
theorem CoordDual.dualValuation {Ω : Matrix ι ι ℤ} (h : CoordDual Ω) (x y : ι → ℂ) : logDeriv2 Ω x (hMem8 (-Ω) *ᵥ y) = x ⬝ᵥ y := by
  unfold logDeriv2; rw [mulVec_mulVec, ← map_mul, mul_neg, h.sq]; simp

def IsSeparatelyHolomorphic {ι : Type} (f : (ι → ℂ) → ℂ) : Prop :=
  Continuous f ∧ ∀ p q : ι → ℂ, Differentiable ℂ fun ζ : ℂ => f (p + ζ • q)
theorem IsSeparatelyHolomorphic.add {ι : Type} {f f' : (ι → ℂ) → ℂ} (h : IsSeparatelyHolomorphic f) (h' : IsSeparatelyHolomorphic f') : IsSeparatelyHolomorphic (fun y => f y + f' y) :=
  ⟨h.1.add h'.1, fun p q => (h.2 p q).add (h'.2 p q)⟩
theorem IsSeparatelyHolomorphic.mul {ι : Type} {f f' : (ι → ℂ) → ℂ} (h : IsSeparatelyHolomorphic f) (h' : IsSeparatelyHolomorphic f') : IsSeparatelyHolomorphic (fun y => f y * f' y) :=
  ⟨h.1.mul h'.1, fun p q => (h.2 p q).mul (h'.2 p q)⟩
theorem isEntire_const {ι : Type} (c : ℂ) : IsSeparatelyHolomorphic (fun _ : ι → ℂ => c) := ⟨continuous_const, fun _ _ => differentiable_const _⟩
theorem IsSeparatelyHolomorphic.comp {ι κ : Type} [Fintype κ] {f : (ι → ℂ) → ℂ} (h : IsSeparatelyHolomorphic f) (T : (κ → ℂ) →ₗ[ℂ] (ι → ℂ)) (c : ι → ℂ) :
    IsSeparatelyHolomorphic fun y => f (T y + c) := by
  refine ⟨h.1.comp (T.continuous_of_finiteDimensional.add continuous_const), fun p q => ?_⟩
  convert h.2 (T p + c) (T q) using 3
  simp only [map_add, map_smul]; abel
theorem isEntire_ex_dot {κ : Type} [Fintype κ] (x : κ → ℂ) (c : ℂ) : IsSeparatelyHolomorphic fun y => ex (c * (x ⬝ᵥ y)) := by
  refine ⟨by unfold dotProduct; fun_prop, fun p q => ?_⟩
  simp only [dotProduct_add, dotProduct_smul, smul_eq_mul]; fun_prop
theorem isEntire_ex_form (Ω : Matrix ι ι ℤ) (x : ι → ℂ) : IsSeparatelyHolomorphic fun y => ex (-logDeriv2 Ω x y / 2) := by
  convert isEntire_ex_dot (x ᵥ* hMem8 Ω) (-1 / 2) using 3
  rw [logDeriv2, dotProduct_mulVec]; ring
theorem eq_zero_of_real_zero {h : ℂ → ℂ} (hd : Differentiable ℂ h) (h0 : ∀ x : ℝ, h x = 0) (z : ℂ) : h z = 0 := by
  have : h = fun _ => 0 := by
    refine AnalyticOnNhd.eq_of_frequently_eq (z₀ := 0) (fun x _ => hd.analyticAt x) analyticOnNhd_const ?_
    have ht : Tendsto (fun x : ℝ => (x : ℂ)) (𝓝[≠] 0) (𝓝[≠] 0) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        ((continuous_ofReal.tendsto' 0 0 rfl).mono_left nhdsWithin_le_nhds)
        (eventually_nhdsWithin_of_forall fun x hx => by simpa using hx)
    exact ht.frequently (Frequently.of_forall h0)
  rw [this]
theorem IsSeparatelyHolomorphic.eq_zero_of_real_vanishing {ι : Type} {f : (ι → ℂ) → ℂ} (h : IsSeparatelyHolomorphic f) (h0 : ∀ y, IsRealValued y → f y = 0) (y : ι → ℂ) : f y = 0 := by
  have := eq_zero_of_real_zero (h.2 (realPeriodCoords fun i => (y i).re) (realPeriodCoords fun i => (y i).im)) (fun x => h0 _ fun i => by simp [realPeriodCoords]) I
  convert this using 2
  ext i; apply Complex.ext <;> simp [realPeriodCoords]
omit [DecidableEq ι] in
theorem IsSeparatelyHolomorphic.eq_of_eq_on_torsion {f f' : (ι → ℂ) → ℂ} (h : IsSeparatelyHolomorphic f) (h' : IsSeparatelyHolomorphic f') (h0 : ∀ y, IsTorsionPoint y → f y = f' y) (y : ι → ℂ) :
    f y = f' y := by
  have := (h.add ((isEntire_const (-1)).mul h')).eq_zero_of_real_vanishing (fun y hy => by
    have : f y = f' y := closed_property_of_rational (isClosed_eq h.1 h'.1) h0 hy
    rw [this]; ring) y
  linear_combination this

def L (Ω : Matrix ι ι ℤ) (x : ι → ℂ) : ((ι → ℂ) → ℂ) →ₗ[ℂ] ((ι → ℂ) → ℂ) where
  toFun f y := ex (-logDeriv2 Ω x y / 2) * f (y + x)
  map_add' f f' := by ext y; simp [mul_add]
  map_smul' c f := by ext y; simp [mul_left_comm]
theorem translate_apply (Ω : Matrix ι ι ℤ) (x : ι → ℂ) (f : (ι → ℂ) → ℂ) (y : ι → ℂ) :
    L Ω x f y = ex (-logDeriv2 Ω x y / 2) * f (y + x) := rfl
theorem translate_zero4 (Ω : Matrix ι ι ℤ) (f : (ι → ℂ) → ℂ) : L Ω 0 f = f := by ext y; simp [translate_apply, form_zero_left, ex_zero]
theorem translate_comp {Ω : Matrix ι ι ℤ} (h : CoordDual Ω) (x x' : ι → ℂ) (f : (ι → ℂ) → ℂ) :
    L Ω x (L Ω x' f) = ex (logDeriv2 Ω x x' / 2) • L Ω (x + x') f := by
  ext y
  simp only [translate_apply, Pi.smul_apply, smul_eq_mul, ← mul_assoc, ← ex_add, add_assoc, form_add_left, form_add_right]
  congr 2; linear_combination (-1 / 2) * h.mul_eq_smul_one_of_reverse x x'
theorem translate_ne_zero {Ω : Matrix ι ι ℤ} (x : ι → ℂ) {f : (ι → ℂ) → ℂ} (hf : f ≠ 0) : L Ω x f ≠ 0 := by
  intro h; apply hf; ext y
  have := congrFun h (y - x)
  simpa [translate_apply, ex_ne_zero] using this
def Invariant2 (Ω : Matrix ι ι ℤ) (f : (ι → ℂ) → ℂ) (v : ι → ℂ) : Prop := ∀ y, f (y + v) = ex (-logDeriv2 Ω v y / 2) * f y
def polarizedHolomorphicSubmodule (Ω : Matrix ι ι ℤ) (J : Matrix ι ι ℝ) : Submodule ℂ ((ι → ℂ) → ℂ) where
  carrier := {f | IsSeparatelyHolomorphic f ∧ ∀ v, local_rules J *ᵥ v = I • v → Invariant2 Ω f v}
  zero_mem' := ⟨isEntire_const 0, fun _ _ _ => by simp⟩
  add_mem' h h' := ⟨h.1.add h'.1, fun v hWitness y => by simp [h.2 v hWitness y, h'.2 v hWitness y, mul_add]⟩
  smul_mem' c f h := ⟨(isEntire_const c).mul h.1, fun v hWitness y => by simp [h.2 v hWitness y, mul_left_comm]⟩
theorem translate_mem_thetaSpace {Ω : Matrix ι ι ℤ} (h : CoordDual Ω) {J : Matrix ι ι ℝ} {f : (ι → ℂ) → ℂ} (hf : f ∈ polarizedHolomorphicSubmodule Ω J) (x : ι → ℂ) :
    L Ω x f ∈ polarizedHolomorphicSubmodule Ω J := by
  refine ⟨(isEntire_ex_form Ω x).mul (hf.1.comp LinearMap.id x), fun v hWitness y => ?_⟩
  rw [translate_apply, translate_apply, add_right_comm, hf.2 v hWitness]
  simp only [← mul_assoc, ← ex_add, form_add_right]
  congr 2; linear_combination (-1 / 2) * h.mul_eq_smul_one_of_reverse x v
theorem comp_mem_thetaSpace {Ω : Matrix ι ι ℤ} {J J' : Matrix ι ι ℝ} {a : Matrix ι ι ℂ} (ha : aᵀ * hMem8 Ω * a = hMem8 Ω)
    (hIndexJ : a * local_rules J = local_rules J' * a) {f : (ι → ℂ) → ℂ} (hf : f ∈ polarizedHolomorphicSubmodule Ω J') : (fun y => f (a *ᵥ y)) ∈ polarizedHolomorphicSubmodule Ω J := by
  refine ⟨by simpa using hf.1.comp a.mulVecLin 0, fun v hWitness y => ?_⟩
  have := hf.2 (a *ᵥ v) (by rw [mulVec_mulVec, ← hIndexJ, ← mulVec_mulVec, hWitness, mulVec_smul]) (a *ᵥ y)
  rw [form_mulVec_mulVec, ha] at this
  simpa [mulVec_add, logDeriv2] using this
theorem translate_comp_linear {Ω : Matrix ι ι ℤ} {a : Matrix ι ι ℂ} (ha : aᵀ * hMem8 Ω * a = hMem8 Ω) (f : (ι → ℂ) → ℂ) (x y : ι → ℂ) :
    L Ω x (fun y => f (a *ᵥ y)) y = L Ω (a *ᵥ x) f (a *ᵥ y) := by
  rw [translate_apply, translate_apply, form_mulVec_mulVec, ha, mulVec_add]; rfl
theorem eq_zero_of_zsmul_eq_zero {Ω : Matrix ι ι ℤ} (h : CoordDual Ω) {f : (ι → ℂ) → ℂ} (hf : f ≠ 0) {v w : ι → ℂ}
    (hWitness : ∀ c : ℂ, Invariant2 Ω f (c • v)) (hw : Invariant2 Ω f w) : logDeriv2 Ω v w = 0 := by
  by_contra h0
  obtain ⟨y, hy⟩ := Function.ne_iff.1 hf
  set c := (2 * logDeriv2 Ω v w)⁻¹ with hc
  have h1 := hw (y + c • v)
  rw [add_right_comm, hWitness c, hWitness c, hw, ← mul_assoc, ← mul_assoc, ← ex_add, ← ex_add] at h1
  obtain ⟨n, hn⟩ := ex_eq_exp_value (mul_right_cancel₀ hy h1)
  simp only [form_add_right, form_smul_left, form_smul_right] at hn
  have h2 : c * logDeriv2 Ω v w = 1 / 2 := by rw [hc]; field_simp
  have h3 : ((2 * n : ℤ) : ℂ) = ((-1 : ℤ) : ℂ) := by
    push_cast; linear_combination -2 * hn - 2 * h2 + c * h.mul_eq_smul_one_of_reverse v w
  have := Int.cast_injective h3
  omega

end Siegel2.GaloisActionOnDomainPoints
