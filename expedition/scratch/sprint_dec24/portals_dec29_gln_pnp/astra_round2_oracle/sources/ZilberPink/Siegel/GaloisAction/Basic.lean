import ZilberPink.Siegel.Defs
set_option autoImplicit false

noncomputable section
namespace SiegelZilberPink.ThetaGaloisAction
open Matrix Complex Filter Topology

theorem ex_add (a b : ℂ) : ex (a + b) = ex a * ex b := by simp [ex, mul_add, exp_add]
theorem ex_zero : ex 0 = 1 := by simp [ex]
theorem ex_ne (a : ℂ) : ex a ≠ 0 := exp_ne_zero _
theorem ex_int (n : ℤ) : ex n = 1 := by
  unfold ex; rw [mul_comm]; exact exp_int_mul_two_pi_mul_I n
theorem ex_eq_one {a : ℂ} (h : ex a = 1) : ∃ n : ℤ, a = n := by
  obtain ⟨n, hn⟩ := exp_eq_one_iff.1 h
  exact ⟨n, mul_left_cancel₀ two_pi_I_ne_zero (by rw [hn]; ring)⟩
theorem ex_congr {a b : ℂ} (n : ℤ) (h : a = b + n) : ex a = ex b := by rw [h, ex_add, ex_int, mul_one]
theorem ex_eq {a b : ℂ} (h : ex a = ex b) : ∃ n : ℤ, a = b + n := by
  obtain ⟨n, hn⟩ := ex_eq_one (a := a - b) (mul_right_cancel₀ (ex_ne b) (by rw [← ex_add, one_mul, sub_add_cancel, h]))
  exact ⟨n, by rw [← hn]; ring⟩
theorem norm_ex (a : ℂ) : ‖ex a‖ = Real.exp (-(2 * Real.pi * a.im)) := by
  unfold ex; rw [norm_exp]; congr 1; simp
theorem ex_zpow (a : ℂ) (n : ℤ) : ex (n * a) = ex a ^ n := by
  unfold ex; rw [← exp_int_mul]; congr 1; ring
@[fun_prop] theorem diff_ex : Differentiable ℂ ex := by unfold ex; fun_prop
@[fun_prop] theorem cont_ex : Continuous ex := diff_ex.continuous

variable {ι : Type} [Fintype ι] [DecidableEq ι]

def mc : Matrix ι ι ℤ →+* Matrix ι ι ℂ := (Int.castRingHom ℂ).mapMatrix
def rc : Matrix ι ι ℝ →+* Matrix ι ι ℂ := ofRealHom.mapMatrix
def mr : Matrix ι ι ℤ →+* Matrix ι ι ℝ := (Int.castRingHom ℝ).mapMatrix
theorem mc_apply (X : Matrix ι ι ℤ) (i j : ι) : mc X i j = X i j := rfl
theorem rc_apply (X : Matrix ι ι ℝ) (i j : ι) : rc X i j = X i j := rfl
theorem realMatrixOfInt_apply (X : Matrix ι ι ℤ) (i j : ι) : mr X i j = X i j := rfl
theorem mc_T (X : Matrix ι ι ℤ) : mc Xᵀ = (mc X)ᵀ := rfl
theorem rc_T (X : Matrix ι ι ℝ) : rc Xᵀ = (rc X)ᵀ := rfl
theorem mr_transpose (X : Matrix ι ι ℤ) : mr Xᵀ = (mr X)ᵀ := rfl
theorem complexify_realMatrixOfInt (X : Matrix ι ι ℤ) : rc (mr X) = mc X := by ext i j; simp [rc_apply, realMatrixOfInt_apply, mc_apply]
theorem mc_smul (n : ℤ) (X : Matrix ι ι ℤ) : mc (n • X) = (n : ℂ) • mc X := by
  ext i j; rw [mc_apply, Matrix.smul_apply, Matrix.smul_apply, mc_apply]; simp

def cz {ι : Type} : (ι → ℤ) →+ (ι → ℂ) where
  toFun m i := m i
  map_zero' := by ext; simp
  map_add' _ _ := by ext; simp
def cr {ι : Type} (r : ι → ℝ) : ι → ℂ := fun i => r i
theorem cz_apply_eq_intCast {ι : Type} (m : ι → ℤ) (i : ι) : cz m i = m i := rfl
theorem cz_zsmul {ι : Type} (n : ℤ) (m : ι → ℤ) : cz (n • m) = (n : ℂ) • cz m := by ext; simp [cz_apply_eq_intCast]
theorem mc_mulVec_cz (X : Matrix ι ι ℤ) (m : ι → ℤ) : mc X *ᵥ cz m = cz (X *ᵥ m) := by
  ext i; simp [mulVec, dotProduct, mc_apply, cz_apply_eq_intCast]
theorem rc_mulVec_cr (X : Matrix ι ι ℝ) (m : ι → ℝ) : rc X *ᵥ cr m = cr (X *ᵥ m) := by
  ext i; simp [mulVec, dotProduct, rc_apply, cr]
def IntegralVectors (ι : Type) : AddSubgroup (ι → ℂ) := cz.range
def IsRationalVector₂ {ι : Type} (y : ι → ℂ) : Prop := ∃ N : ℕ, 0 < N ∧ (N : ℂ) • y ∈ IntegralVectors ι
def IsRealVector₂ {ι : Type} (y : ι → ℂ) : Prop := ∀ i, (y i).im = 0
theorem cz_mem_integralVectors {ι : Type} (m : ι → ℤ) : cz m ∈ IntegralVectors ι := ⟨m, rfl⟩
theorem mc_mulVec_mem_integralVectors (X : Matrix ι ι ℤ) {v : ι → ℂ} (h : v ∈ IntegralVectors ι) : mc X *ᵥ v ∈ IntegralVectors ι := by
  obtain ⟨m, rfl⟩ := h; rw [mc_mulVec_cz]; exact cz_mem_integralVectors _
theorem intCast_smul_mem_integralVectors {ι : Type} (n : ℤ) {v : ι → ℂ} (h : v ∈ IntegralVectors ι) : (n : ℂ) • v ∈ IntegralVectors ι := by
  obtain ⟨m, rfl⟩ := h; rw [← cz_zsmul]; exact cz_mem_integralVectors _
theorem natCast_smul_mem_integralVectors {ι : Type} (n : ℕ) {v : ι → ℂ} (h : v ∈ IntegralVectors ι) : (n : ℂ) • v ∈ IntegralVectors ι := by
  simpa using intCast_smul_mem_integralVectors (n : ℤ) h
theorem smul_mem_integralVectors_of_dvd {ι : Type} {N N' : ℕ} (hd : N ∣ N') {v : ι → ℂ} (h : (N : ℂ) • v ∈ IntegralVectors ι) : (N' : ℂ) • v ∈ IntegralVectors ι := by
  obtain ⟨e, rfl⟩ := hd
  have := natCast_smul_mem_integralVectors e h
  rwa [smul_smul, mul_comm, ← Nat.cast_mul] at this
theorem smul_intMatrix_mulVec_mem_integralVectors (X : Matrix ι ι ℤ) {c : ℂ} {v : ι → ℂ} (h : c • v ∈ IntegralVectors ι) : c • mc X *ᵥ v ∈ IntegralVectors ι := by
  rw [← mulVec_smul]; exact mc_mulVec_mem_integralVectors X h
theorem IsRationalVector₂.rr {ι : Type} {y : ι → ℂ} (h : IsRationalVector₂ y) : IsRealVector₂ y := by
  obtain ⟨N, hN, m, hm⟩ := h
  intro i
  have := congrArg im (congrFun hm i)
  simp [cz_apply_eq_intCast] at this
  rcases this with h | h
  · omega
  · exact h
theorem IsRationalVector₂.add {ι : Type} {x y : ι → ℂ} (hx : IsRationalVector₂ x) (hy : IsRationalVector₂ y) : IsRationalVector₂ (x + y) := by
  obtain ⟨N, hN, h⟩ := hx
  obtain ⟨N', hN', h'⟩ := hy
  exact ⟨N * N', by positivity, by
    rw [smul_add]; exact add_mem (smul_mem_integralVectors_of_dvd (Dvd.intro _ rfl) h) (smul_mem_integralVectors_of_dvd (Dvd.intro_left _ rfl) h')⟩
theorem QQ_of_mem_ZZ {ι : Type} {y : ι → ℂ} (h : y ∈ IntegralVectors ι) : IsRationalVector₂ y := ⟨1, one_pos, by simpa using h⟩
theorem IsRationalVector₂.div {ι : Type} {y : ι → ℂ} (h : IsRationalVector₂ y) {D : ℕ} (hD : 0 < D) : IsRationalVector₂ ((D : ℂ)⁻¹ • y) := by
  obtain ⟨N, hN, h⟩ := h
  refine ⟨N * D, by positivity, ?_⟩
  have : (D : ℂ) ≠ 0 := by exact_mod_cast hD.ne'
  rw [smul_smul]; convert h using 2; push_cast; field_simp
theorem IsRationalVector₂.mul {y : ι → ℂ} (h : IsRationalVector₂ y) (X : Matrix ι ι ℤ) : IsRationalVector₂ (mc X *ᵥ y) := by
  obtain ⟨N, hN, h⟩ := h; exact ⟨N, hN, smul_intMatrix_mulVec_mem_integralVectors X h⟩
theorem RR_cr {ι : Type} (r : ι → ℝ) : IsRealVector₂ (cr r) := fun i => by simp [cr]
theorem IsRealVector₂.eq {ι : Type} {y : ι → ℂ} (h : IsRealVector₂ y) : y = cr fun i => (y i).re := by
  ext i; apply Complex.ext <;> simp [cr, h i]
omit [DecidableEq ι] in
theorem isRationalVector_ratCast (q : ι → ℚ) : IsRationalVector₂ (fun i => (q i : ℂ)) := by
  refine ⟨∏ i, (q i).den, Finset.prod_pos fun i _ => (q i).den_pos, ?_⟩
  have : ∀ i, ∃ n : ℤ, (n : ℂ) = ((∏ i, (q i).den : ℕ) : ℂ) * q i := fun i => by
    obtain ⟨e, he⟩ := Finset.dvd_prod_of_mem (fun i => (q i).den) (Finset.mem_univ i)
    refine ⟨e * (q i).num, ?_⟩
    have h : ((q i).den : ℂ) * q i = (q i).num := by exact_mod_cast Rat.den_mul_eq_num (q i)
    rw [he]; push_cast; rw [← h]; ring
  choose n hn using this
  exact ⟨n, by ext i; simpa [cz_apply_eq_intCast] using hn i⟩
omit [DecidableEq ι] in
theorem dense_ind {P : (ι → ℂ) → Prop} (hP : IsClosed {y | P y}) (h : ∀ y, IsRationalVector₂ y → P y) {y : ι → ℂ} (hy : IsRealVector₂ y) :
    P y := by
  rw [hy.eq]
  have hd : DenseRange (Pi.map fun _ : ι => (Rat.cast : ℚ → ℝ)) := DenseRange.piMap fun _ => Rat.denseRange_cast
  refine hd.induction_on (p := fun r => P (cr r)) _ (hP.preimage (f := cr) (by unfold cr; fun_prop)) fun q => ?_
  convert h _ (isRationalVector_ratCast q) using 1
  ext i; simp [cr]

def om (Ω : Matrix ι ι ℤ) (x y : ι → ℂ) : ℂ := x ⬝ᵥ mc Ω *ᵥ y
section
variable (Ω : Matrix ι ι ℤ) (x y z : ι → ℂ) (c : ℂ)
theorem om_add_left₂ : om Ω (x + y) z = om Ω x z + om Ω y z := by simp [om]
theorem om_add_right₂ : om Ω x (y + z) = om Ω x y + om Ω x z := by simp [om, mulVec_add]
theorem bilinearForm_smul_left : om Ω (c • x) y = c * om Ω x y := by simp [om]
theorem om_smul_right₂ : om Ω x (c • y) = c * om Ω x y := by simp [om, mulVec_smul]
theorem om_zero_left : om Ω 0 y = 0 := by simp [om]
theorem om_zero_right : om Ω x 0 = 0 := by simp [om]
theorem bilinearForm_mulVec_mulVec (a : Matrix ι ι ℂ) : om Ω (a *ᵥ x) (a *ᵥ y) = x ⬝ᵥ (aᵀ * mc Ω * a) *ᵥ y := by
  unfold om; rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec x, vecMul_transpose]
end
theorem exists_int_bilinearForm_of_mem_integralVectors (Ω : Matrix ι ι ℤ) {x y : ι → ℂ} (hx : x ∈ IntegralVectors ι) (hy : y ∈ IntegralVectors ι) : ∃ n : ℤ, om Ω x y = n := by
  obtain ⟨m, rfl⟩ := hx
  obtain ⟨m', h⟩ := mc_mulVec_mem_integralVectors Ω hy
  exact ⟨m ⬝ᵥ m', by unfold om; rw [← h]; simp [dotProduct, cz_apply_eq_intCast]⟩
theorem om_im_eq_zero (Ω : Matrix ι ι ℤ) {x y : ι → ℂ} (hx : IsRealVector₂ x) (hy : IsRealVector₂ y) : (om Ω x y).im = 0 := by
  rw [hx.eq, hy.eq, om, ← complexify_realMatrixOfInt, rc_mulVec_cr]; simp [dotProduct, cr]
structure Form (Ω : Matrix ι ι ℤ) : Prop where
  skew : Ωᵀ = -Ω
  sq : Ω * Ω = -1
theorem Form.comm {Ω : Matrix ι ι ℤ} (h : Form Ω) (x y : ι → ℂ) : om Ω x y + om Ω y x = 0 := by
  unfold om
  rw [dotProduct_mulVec y, ← mulVec_transpose, ← mc_T, h.skew, map_neg, neg_mulVec, dotProduct_comm]; simp
theorem Form.dual {Ω : Matrix ι ι ℤ} (h : Form Ω) (x y : ι → ℂ) : om Ω x (mc (-Ω) *ᵥ y) = x ⬝ᵥ y := by
  unfold om; rw [mulVec_mulVec, ← map_mul, mul_neg, h.sq]; simp

def Ent {ι : Type} (f : (ι → ℂ) → ℂ) : Prop :=
  Continuous f ∧ ∀ p q : ι → ℂ, Differentiable ℂ fun ζ : ℂ => f (p + ζ • q)
theorem Ent.add {ι : Type} {f f' : (ι → ℂ) → ℂ} (h : Ent f) (h' : Ent f') : Ent (fun y => f y + f' y) :=
  ⟨h.1.add h'.1, fun p q => (h.2 p q).add (h'.2 p q)⟩
theorem Ent.mul {ι : Type} {f f' : (ι → ℂ) → ℂ} (h : Ent f) (h' : Ent f') : Ent (fun y => f y * f' y) :=
  ⟨h.1.mul h'.1, fun p q => (h.2 p q).mul (h'.2 p q)⟩
theorem ent_const {ι : Type} (c : ℂ) : Ent (fun _ : ι → ℂ => c) := ⟨continuous_const, fun _ _ => differentiable_const _⟩
theorem Ent.comp {ι κ : Type} [Fintype κ] {f : (ι → ℂ) → ℂ} (h : Ent f) (T : (κ → ℂ) →ₗ[ℂ] (ι → ℂ)) (c : ι → ℂ) :
    Ent fun y => f (T y + c) := by
  refine ⟨h.1.comp (T.continuous_of_finiteDimensional.add continuous_const), fun p q => ?_⟩
  convert h.2 (T p + c) (T q) using 3
  simp only [map_add, map_smul]; abel
theorem ent_dot {κ : Type} [Fintype κ] (x : κ → ℂ) (c : ℂ) : Ent fun y => ex (c * (x ⬝ᵥ y)) := by
  refine ⟨by unfold dotProduct; fun_prop, fun p q => ?_⟩
  simp only [dotProduct_add, dotProduct_smul, smul_eq_mul]; fun_prop
theorem entire_exp_neg_half_bilinearForm (Ω : Matrix ι ι ℤ) (x : ι → ℂ) : Ent fun y => ex (-om Ω x y / 2) := by
  convert ent_dot (x ᵥ* mc Ω) (-1 / 2) using 3
  rw [om, dotProduct_mulVec]; ring
theorem line_zero {h : ℂ → ℂ} (hd : Differentiable ℂ h) (h0 : ∀ x : ℝ, h x = 0) (z : ℂ) : h z = 0 := by
  have : h = fun _ => 0 := by
    refine AnalyticOnNhd.eq_of_frequently_eq (z₀ := 0) (fun x _ => hd.analyticAt x) analyticOnNhd_const ?_
    have ht : Tendsto (fun x : ℝ => (x : ℂ)) (𝓝[≠] 0) (𝓝[≠] 0) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        ((continuous_ofReal.tendsto' 0 0 rfl).mono_left nhdsWithin_le_nhds)
        (eventually_nhdsWithin_of_forall fun x hx => by simpa using hx)
    exact ht.frequently (Frequently.of_forall h0)
  rw [this]
theorem Ent.real_zero {ι : Type} {f : (ι → ℂ) → ℂ} (h : Ent f) (h0 : ∀ y, IsRealVector₂ y → f y = 0) (y : ι → ℂ) : f y = 0 := by
  have := line_zero (h.2 (cr fun i => (y i).re) (cr fun i => (y i).im)) (fun x => h0 _ fun i => by simp [cr]) I
  convert this using 2
  ext i; apply Complex.ext <;> simp [cr]
omit [DecidableEq ι] in
theorem Ent.ident {f f' : (ι → ℂ) → ℂ} (h : Ent f) (h' : Ent f') (h0 : ∀ y, IsRationalVector₂ y → f y = f' y) (y : ι → ℂ) :
    f y = f' y := by
  have := (h.add ((ent_const (-1)).mul h')).real_zero (fun y hy => by
    have : f y = f' y := dense_ind (isClosed_eq h.1 h'.1) h0 hy
    rw [this]; ring) y
  linear_combination this

def L (Ω : Matrix ι ι ℤ) (x : ι → ℂ) : ((ι → ℂ) → ℂ) →ₗ[ℂ] ((ι → ℂ) → ℂ) where
  toFun f y := ex (-om Ω x y / 2) * f (y + x)
  map_add' f f' := by ext y; simp [mul_add]
  map_smul' c f := by ext y; simp [mul_left_comm]
theorem L_apply (Ω : Matrix ι ι ℤ) (x : ι → ℂ) (f : (ι → ℂ) → ℂ) (y : ι → ℂ) :
    L Ω x f y = ex (-om Ω x y / 2) * f (y + x) := rfl
theorem L_zero (Ω : Matrix ι ι ℤ) (f : (ι → ℂ) → ℂ) : L Ω 0 f = f := by ext y; simp [L_apply, om_zero_left, ex_zero]
theorem L_L {Ω : Matrix ι ι ℤ} (h : Form Ω) (x x' : ι → ℂ) (f : (ι → ℂ) → ℂ) :
    L Ω x (L Ω x' f) = ex (om Ω x x' / 2) • L Ω (x + x') f := by
  ext y
  simp only [L_apply, Pi.smul_apply, smul_eq_mul, ← mul_assoc, ← ex_add, add_assoc, om_add_left₂, om_add_right₂]
  congr 2; linear_combination (-1 / 2) * h.comm x x'
theorem L_ne {Ω : Matrix ι ι ℤ} (x : ι → ℂ) {f : (ι → ℂ) → ℂ} (hf : f ≠ 0) : L Ω x f ≠ 0 := by
  intro h; apply hf; ext y
  have := congrFun h (y - x)
  simpa [L_apply, ex_ne] using this
def Fix (Ω : Matrix ι ι ℤ) (f : (ι → ℂ) → ℂ) (v : ι → ℂ) : Prop := ∀ y, f (y + v) = ex (-om Ω v y / 2) * f y
def HolomorphicForComplexStructure (Ω : Matrix ι ι ℤ) (J : Matrix ι ι ℝ) : Submodule ℂ ((ι → ℂ) → ℂ) where
  carrier := {f | Ent f ∧ ∀ v, rc J *ᵥ v = I • v → Fix Ω f v}
  zero_mem' := ⟨ent_const 0, fun _ _ _ => by simp⟩
  add_mem' h h' := ⟨h.1.add h'.1, fun v hv y => by simp [h.2 v hv y, h'.2 v hv y, mul_add]⟩
  smul_mem' c f h := ⟨(ent_const c).mul h.1, fun v hv y => by simp [h.2 v hv y, mul_left_comm]⟩
theorem translationOperator_mem_functionSpace {Ω : Matrix ι ι ℤ} (h : Form Ω) {J : Matrix ι ι ℝ} {f : (ι → ℂ) → ℂ} (hf : f ∈ HolomorphicForComplexStructure Ω J) (x : ι → ℂ) :
    L Ω x f ∈ HolomorphicForComplexStructure Ω J := by
  refine ⟨(entire_exp_neg_half_bilinearForm Ω x).mul (hf.1.comp LinearMap.id x), fun v hv y => ?_⟩
  rw [L_apply, L_apply, add_right_comm, hf.2 v hv]
  simp only [← mul_assoc, ← ex_add, om_add_right₂]
  congr 2; linear_combination (-1 / 2) * h.comm x v
theorem comp_mulVec_mem_functionSpace {Ω : Matrix ι ι ℤ} {J J' : Matrix ι ι ℝ} {a : Matrix ι ι ℂ} (ha : aᵀ * mc Ω * a = mc Ω)
    (hJ : a * rc J = rc J' * a) {f : (ι → ℂ) → ℂ} (hf : f ∈ HolomorphicForComplexStructure Ω J') : (fun y => f (a *ᵥ y)) ∈ HolomorphicForComplexStructure Ω J := by
  refine ⟨by simpa using hf.1.comp a.mulVecLin 0, fun v hv y => ?_⟩
  have := hf.2 (a *ᵥ v) (by rw [mulVec_mulVec, ← hJ, ← mulVec_mulVec, hv, mulVec_smul]) (a *ᵥ y)
  rw [bilinearForm_mulVec_mulVec, ha] at this
  simpa [mulVec_add, om] using this
theorem L_comp {Ω : Matrix ι ι ℤ} {a : Matrix ι ι ℂ} (ha : aᵀ * mc Ω * a = mc Ω) (f : (ι → ℂ) → ℂ) (x y : ι → ℂ) :
    L Ω x (fun y => f (a *ᵥ y)) y = L Ω (a *ᵥ x) f (a *ᵥ y) := by
  rw [L_apply, L_apply, bilinearForm_mulVec_mulVec, ha, mulVec_add]; rfl
theorem two {Ω : Matrix ι ι ℤ} (h : Form Ω) {f : (ι → ℂ) → ℂ} (hf : f ≠ 0) {v w : ι → ℂ}
    (hv : ∀ c : ℂ, Fix Ω f (c • v)) (hw : Fix Ω f w) : om Ω v w = 0 := by
  by_contra h0
  obtain ⟨y, hy⟩ := Function.ne_iff.1 hf
  set c := (2 * om Ω v w)⁻¹ with hc
  have h1 := hw (y + c • v)
  rw [add_right_comm, hv c, hv c, hw, ← mul_assoc, ← mul_assoc, ← ex_add, ← ex_add] at h1
  obtain ⟨n, hn⟩ := ex_eq (mul_right_cancel₀ hy h1)
  simp only [om_add_right₂, bilinearForm_smul_left, om_smul_right₂] at hn
  have h2 : c * om Ω v w = 1 / 2 := by rw [hc]; field_simp
  have h3 : ((2 * n : ℤ) : ℂ) = ((-1 : ℤ) : ℂ) := by
    push_cast; linear_combination -2 * hn - 2 * h2 + c * h.comm v w
  have := Int.cast_injective h3
  omega

end SiegelZilberPink.ThetaGaloisAction
