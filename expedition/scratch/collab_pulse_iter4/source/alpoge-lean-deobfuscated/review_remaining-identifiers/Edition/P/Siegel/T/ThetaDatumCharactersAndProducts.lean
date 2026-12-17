/- Reading edition
Studies a datum consisting of a unimodular form, complex structure, character and unique
theta function, deriving character identities, lattice translation laws, norm invariance,
real period integrality, and stability under block-diagonal products.
-/

import P.Siegel.T.ThetaTranslationOperatorBasics
set_option autoImplicit false

noncomputable section
namespace Siegel2.GaloisActionOnDomainPoints
open Matrix Complex Filter Topology
variable {ι : Type} [Fintype ι] [DecidableEq ι]

structure ActionCompatibilityData (Ω : Matrix ι ι ℤ) (χ : (ι → ℤ) → ℂ) (J : Matrix ι ι ℝ) (Θ : (ι → ℂ) → ℂ) : Prop where
  form : CoordDual Ω
  sq : J * J = -1
  sp : Jᵀ * realSquareMatrix Ω + realSquareMatrix Ω * J = 0
  leftRightDotProduct : ∀ m, χ m * χ m = 1
  holomorphic : Θ ∈ polarizedHolomorphicSubmodule Ω J
  law : ∀ m, L Ω (matrixCentralizer m) Θ = χ m • Θ
  ne : Θ ≠ 0
  uniq : ∀ f ∈ polarizedHolomorphicSubmodule Ω J, (∀ m, L Ω (matrixCentralizer m) f = χ m • f) → ∃ c : ℂ, f = c • Θ

variable {Ω : Matrix ι ι ℤ} {χ : (ι → ℤ) → ℂ} {J : Matrix ι ι ℝ} {Θ : (ι → ℂ) → ℂ}

theorem CoordDual.self (h : CoordDual Ω) (x : ι → ℂ) : logDeriv2 Ω x x = 0 := by linear_combination (1 / 2) * h.mul_eq_smul_one_of_reverse x x
theorem translate_eq_smul_iff {f : (ι → ℂ) → ℂ} {x : ι → ℂ} {c : ℂ} :
    L Ω x f = c • f ↔ ∀ y, f (y + x) = c * ex (logDeriv2 Ω x y / 2) * f y := by
  have key : ∀ y, ex (logDeriv2 Ω x y / 2) * ex (-logDeriv2 Ω x y / 2) = 1 := fun y => by
    rw [← ex_add, ← ex_zero]; congr 1; ring
  refine ⟨fun h y => ?_, fun h => funext fun y => ?_⟩
  · have := congrFun h y
    simp only [translate_apply, Pi.smul_apply, smul_eq_mul] at this
    linear_combination ex (logDeriv2 Ω x y / 2) * this - f (y + x) * key y
  · simp only [translate_apply, Pi.smul_apply, smul_eq_mul, h y]
    linear_combination c * f y * key y
theorem mulVec_add_I_eigen (hIndexJ : J * J = -1) (q : ι → ℂ) : local_rules J *ᵥ (local_rules J *ᵥ q + I • q) = I • (local_rules J *ᵥ q + I • q) := by
  rw [mulVec_add, mulVec_mulVec, ← map_mul, hIndexJ, mulVec_smul, smul_add, smul_smul, I_mul_I]
  simp [neg_mulVec, add_comm]

namespace ActionCompatibilityData
variable (D : ActionCompatibilityData Ω χ J Θ)
include D
theorem mul_eq_cocycle_mul_add (m m' : ι → ℤ) : χ m * χ m' = ex (logDeriv2 Ω (matrixCentralizer m) (matrixCentralizer m') / 2) * χ (m + m') := by
  have := translate_comp D.form (matrixCentralizer m) (matrixCentralizer m') Θ
  rw [← map_add, D.law, D.law, map_smul, D.law, smul_smul, smul_smul] at this
  rw [mul_comm]; exact smul_left_injective ℂ D.ne this
theorem char_double_eq_one (m : ι → ℤ) : χ (m + m) = 1 := by
  have := D.mul_eq_cocycle_mul_add m m
  rw [D.leftRightDotProduct, D.form.self, zero_div, ex_zero, one_mul] at this; exact this.symm
theorem char_zero_eq_one : χ 0 = 1 := by simpa using D.char_double_eq_one 0
theorem char_add_double (m m' : ι → ℤ) : χ (m + (m' + m')) = χ m := by
  have := D.mul_eq_cocycle_mul_add m (m' + m')
  obtain ⟨n, hn⟩ := form_lattice_eq_int Ω (cast_mem_lattice m) (cast_mem_lattice m')
  rw [D.char_double_eq_one, map_add, form_add_right, hn, add_self_div_two, ex_intCast] at this
  simpa using this.symm
theorem theta_add_lattice (m : ι → ℤ) (y : ι → ℂ) : Θ (y + matrixCentralizer m) = χ m * ex (logDeriv2 Ω (matrixCentralizer m) y / 2) * Θ y := translate_eq_smul_iff.1 (D.law m) y
theorem theta_add_two_smul_lattice {v : ι → ℂ} (hWitness : v ∈ integerLattice4 ι) (y : ι → ℂ) : Θ (y + (2 : ℂ) • v) = ex (logDeriv2 Ω v y) * Θ y := by
  obtain ⟨m, rfl⟩ := hWitness
  rw [two_smul, ← map_add, D.theta_add_lattice, D.char_double_eq_one, map_add, form_add_left, add_self_div_two, one_mul]
theorem remaining_condition {N : ℕ} {y v : ι → ℂ} (hy : (N : ℂ) • y ∈ integerLattice4 ι) (hWitness : v ∈ integerLattice4 ι) : Θ (y + (2 * N : ℂ) • v) = Θ y := by
  obtain ⟨n, hn⟩ := form_lattice_eq_int Ω hWitness hy
  rw [mul_smul, D.theta_add_two_smul_lattice (nsmul_mem_lattice N hWitness), form_smul_left, ← form_smul_right, hn, ex_intCast, one_mul]
theorem norm_theta_add_lattice_real {y v : ι → ℂ} (hy : IsRealValued y) (hWitness : v ∈ integerLattice4 ι) : ‖Θ (y + v)‖ = ‖Θ y‖ := by
  have h1 := form_real_im_eq_zero Ω (isRational_of_mem_lattice hWitness).taggedConsistencyRows hy
  obtain ⟨m, rfl⟩ := hWitness
  have h2 : ‖χ m‖ = 1 := by
    have := congrArg norm (D.leftRightDotProduct m)
    rw [norm_mul, norm_one] at this
    nlinarith [norm_nonneg (χ m)]
  rw [D.theta_add_lattice, norm_mul, norm_mul, h2, norm_ex2]; simp [h1]
theorem split (y : ι → ℂ) : ∃ r v, IsRealValued r ∧ local_rules J *ᵥ v = I • v ∧ y = r + v := by
  refine ⟨realPeriodCoords ((fun i => (y i).re) - J *ᵥ fun i => (y i).im), _, isReal_realCoords _, mulVec_add_I_eigen D.sq (realPeriodCoords fun i => (y i).im), ?_⟩
  rw [realToComplex_mulVec_cast]; ext i; apply Complex.ext <;> simp [realPeriodCoords]

theorem real_period_integral {p : ι → ℂ} (hp : IsRealValued p) (h : ∀ y, IsTorsionPoint y → ‖Θ (y + p)‖ = ‖Θ y‖) (i : ι) : ∃ n : ℤ, p i = n := by
  have hc := D.holomorphic.1.1
  have hf := translate_mem_thetaSpace D.form D.holomorphic p
  set f := L Ω p Θ with hfd
  have h1 : ∀ y, ‖f y‖ = ‖Θ y‖ := fun y => by
    obtain ⟨r, v, hr, hWitness, rfl⟩ := D.split y
    have : ‖Θ (r + p)‖ = ‖Θ r‖ := closed_property_of_rational (isClosed_eq (by fun_prop) (by fun_prop)) h hr
    rw [hf.2 v hWitness, D.holomorphic.2 v hWitness, norm_mul, norm_mul, hfd, translate_apply, norm_mul, this, norm_ex2 (-logDeriv2 Ω p r / 2)]
    simp [form_real_im_eq_zero Ω hp hr]
  obtain ⟨y, hy⟩ := Function.ne_iff.1 D.ne
  replace hy : Θ y ≠ 0 := hy
  have h2 : ∀ q, f (y + q) * Θ y = f y * Θ (y + q) := fun q => by
    have hA := hf.1.2 y q
    have hB := D.holomorphic.1.2 y q
    have hThetaEventuallyNeZero : ∀ᶠ ζ : ℂ in 𝓝 0, Θ (y + ζ • q) ≠ 0 := hB.continuous.continuousAt.eventually_ne (by simpa using hy)
    have h3 := eventually_eq_of_isLocalMax_norm (f := fun ζ : ℂ => f (y + ζ • q) / Θ (y + ζ • q)) (c := 0)
      (hThetaEventuallyNeZero.mono fun ζ h => (hA ζ).div (hB ζ) h)
      (hThetaEventuallyNeZero.mono fun ζ h => by simp [h1, h, hy])
    have h4 : (fun ζ : ℂ => f (y + ζ • q) * Θ y) = fun ζ : ℂ => f y * Θ (y + ζ • q) := by
      refine AnalyticOnNhd.eq_of_eventuallyEq (z₀ := 0) (fun x _ => (hA.mul_const _).analyticAt x)
        (fun x _ => (hB.const_mul _).analyticAt x) ?_
      filter_upwards [h3, hThetaEventuallyNeZero] with ζ h h'
      simp only [zero_smul, add_zero] at h
      rw [div_eq_div_iff h' hy] at h; exact h
    simpa using congrFun h4 1
  have hyp : Θ (y + p) ≠ 0 := fun h0 => hy (by have := h1 y; rw [hfd, translate_apply, h0] at this; simpa using this.symm)
  set m : ι → ℤ := (-Ω) *ᵥ Pi.single i 1
  have h5 := h2 (matrixCentralizer m)
  have hχ : χ m ≠ 0 := left_ne_zero_of_mul_eq_one (D.leftRightDotProduct m)
  rw [hfd, translate_apply, translate_apply, add_right_comm, D.theta_add_lattice, D.theta_add_lattice] at h5
  obtain ⟨n, hn⟩ := ex_eq_exp_value (a := -logDeriv2 Ω p (y + matrixCentralizer m) / 2 + logDeriv2 Ω (matrixCentralizer m) (y + p) / 2)
    (b := -logDeriv2 Ω p y / 2 + logDeriv2 Ω (matrixCentralizer m) y / 2) (by
      rw [ex_add, ex_add]
      refine mul_right_cancel₀ (mul_ne_zero hχ (mul_ne_zero hy hyp)) ?_
      linear_combination h5)
  have hPairingEqCoord : logDeriv2 Ω p (matrixCentralizer m) = p i := by
    rw [← intToComplex_mulVec_cast, D.form.dualValuation]; simp [dotProduct, intVecToComplex_apply, Pi.single_apply]
  refine ⟨-n, ?_⟩
  simp only [form_add_right] at hn
  push_cast; linear_combination -hn - hPairingEqCoord + (1 / 2) * D.form.mul_eq_smul_one_of_reverse p (matrixCentralizer m)

theorem proj {f : (ι → ℂ) → ℂ} (hf : f ∈ polarizedHolomorphicSubmodule Ω J) (h0 : f ≠ 0) {E : ℕ} (hE : 0 < E)
    (hp : ∀ m : ι → ℤ, L Ω (matrixCentralizer (((2 * E : ℕ) : ℤ) • m)) f = f) :
    Θ ∈ Submodule.span ℂ {h | ∃ x, IsTorsionPoint x ∧ h = L Ω x f} := by
  set e := 2 * E with he
  have : NeZero e := ⟨by omega⟩
  have he0 : (e : ℂ) ≠ 0 := NeZero.ne _
  set M : (ι → ℤ) → ((ι → ℂ) → ℂ) →ₗ[ℂ] ((ι → ℂ) → ℂ) := fun m => χ m • L Ω (matrixCentralizer m) with hM
  have hMAdd : ∀ m m' h, M m (M m' h) = M (m + m') h := fun m m' h => by
    obtain ⟨n, hn⟩ := form_lattice_eq_int Ω (cast_mem_lattice m) (cast_mem_lattice m')
    simp only [hM, LinearMap.smul_apply, map_smul, translate_comp D.form, smul_smul, map_add]
    congr 1
    have : ex (n / 2) * ex (n / 2) = 1 := by rw [← ex_add, add_halves, ex_intCast]
    have h2 := D.mul_eq_cocycle_mul_add m m'
    rw [hn] at h2 ⊢
    linear_combination ex (n / 2) * h2 + χ (m + m') * this
  let lift : (ι → ZMod e) → ι → ℤ := fun μ i => (μ i).val
  let reduceExponentsModulo : (ι → ℤ) → ι → ZMod e := fun m i => m i
  have hlift : ∀ m μ, M m (M (lift μ) f) = M (lift (μ + reduceExponentsModulo m)) f := fun m μ => by
    have : ∀ i, ∃ k : ℤ, (m + lift μ) i - lift (μ + reduceExponentsModulo m) i = e * k := fun i => by
      refine (ZMod.intCast_zmod_eq_zero_iff_dvd _ e).1 ?_
      simp [lift, reduceExponentsModulo, add_comm]
    choose k hk using this
    have h1 : m + lift μ = lift (μ + reduceExponentsModulo m) + (e : ℤ) • k := by
      ext i; have := hk i; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at this ⊢; linarith
    have h2 : M ((e : ℤ) • k) f = f := by
      have : (e : ℤ) • k = (E : ℤ) • k + (E : ℤ) • k := by rw [← add_smul, he]; congr 1; push_cast; ring
      simp only [hM, LinearMap.smul_apply, hp]; rw [this, D.char_double_eq_one, one_smul]
    rw [hMAdd, h1, ← hMAdd, h2]
  let ψ : AddChar (ZMod e) ℂ := ZMod.stdAddChar
  let G : (ι → ZMod e) → (ι → ℂ) → ℂ := fun k => ∑ μ, ψ (k ⬝ᵥ μ) • M (lift μ) f
  have hG : ∃ k, G k ≠ 0 := by
    by_contra! hz
    have h1 : ∑ k, G k = 0 := by simp [hz]
    simp only [G] at h1
    rw [Finset.sum_comm, Finset.sum_eq_single 0] at h1
    · have : lift 0 = 0 := by ext; simp [lift]
      rw [← Finset.sum_smul] at h1
      simp [this, hM, D.char_zero_eq_one, translate_zero4, h0, NeZero.ne e] at h1
    · intro μ _ hμ
      obtain ⟨i, hi⟩ := Function.ne_iff.1 hμ
      let Ψ : AddChar (ι → ZMod e) ℂ := ⟨fun k => ψ (k ⬝ᵥ μ), by simp, fun a b => by simp [AddChar.map_add_eq_mul]⟩
      have : ∑ k, Ψ k = 0 := AddChar.sum_eq_zero_iff_ne_zero.2 fun h => hi (by
        have : Ψ (Pi.single i 1) = 1 := by rw [h]; rfl
        refine ZMod.injective_stdAddChar ?_
        simpa [Ψ, ψ] using this)
      rw [← Finset.sum_smul]; exact smul_eq_zero_of_left this _
    · simp
  obtain ⟨k, hk⟩ := hG
  have hTwistedMFixG : ∀ m, ψ (k ⬝ᵥ reduceExponentsModulo m) • M m (G k) = G k := fun m => by
    simp only [G, map_sum, map_smul, hlift, Finset.smul_sum, smul_smul]
    refine Fintype.sum_equiv (Equiv.addRight (reduceExponentsModulo m)) _ _ fun μ => ?_
    simp [AddChar.map_add_eq_mul, mul_comm]
  set x : ι → ℂ := hMem8 (-Ω) *ᵥ ((e : ℂ)⁻¹ • matrixCentralizer (lift k)) with hx
  have hxq : IsTorsionPoint x := ((isRational_of_mem_lattice (cast_mem_lattice _)).isBetweenAt_of_affine (NeZero.pos e)).mul _
  have hψ : ∀ m, ψ (k ⬝ᵥ reduceExponentsModulo m) = ex (logDeriv2 Ω (matrixCentralizer m) x) := fun m => by
    have : k ⬝ᵥ reduceExponentsModulo m = ((lift k ⬝ᵥ m : ℤ) : ZMod e) := by simp [dotProduct, lift, reduceExponentsModulo]
    rw [this, hx, D.form.dualValuation, ZMod.stdAddChar_coe, ex]
    congr 1
    simp only [dotProduct, intVecToComplex_apply, Pi.smul_apply, smul_eq_mul, Int.cast_sum, Int.cast_mul, mul_div_assoc,
      Finset.sum_div]
    congr 2; ext i; field_simp
  have hGH : G k ∈ polarizedHolomorphicSubmodule Ω J := Submodule.sum_mem _ fun μ _ =>
    Submodule.smul_mem _ _ (Submodule.smul_mem _ _ (translate_mem_thetaSpace D.form hf _))
  obtain ⟨c, hc⟩ := D.uniq _ (translate_mem_thetaSpace D.form hGH x) fun m => by
    conv_rhs => rw [← hTwistedMFixG m]
    simp only [hM, LinearMap.smul_apply, map_smul, translate_comp D.form, smul_smul, hψ]
    rw [add_comm x]; congr 1
    have : ex (logDeriv2 Ω (matrixCentralizer m) x) * ex (logDeriv2 Ω x (matrixCentralizer m) / 2) = ex (logDeriv2 Ω (matrixCentralizer m) x / 2) := by
      rw [← ex_add]; congr 1; linear_combination (1 / 2) * D.form.mul_eq_smul_one_of_reverse x (matrixCentralizer m)
    linear_combination -this - ex (logDeriv2 Ω (matrixCentralizer m) x) * ex (logDeriv2 Ω x (matrixCentralizer m) / 2) * D.leftRightDotProduct m
  have hc0 : c ≠ 0 := fun h => translate_ne_zero x hk (by rw [hc, h, zero_smul])
  rw [← Submodule.smul_mem_iff _ hc0, ← hc]
  simp only [G, map_sum, map_smul, hM, LinearMap.smul_apply, translate_comp D.form]
  exact Submodule.sum_mem _ fun μ _ => Submodule.smul_mem _ _ (Submodule.smul_mem _ _ (Submodule.smul_mem _ _
    (Submodule.subset_span ⟨_, hxq.add (isRational_of_mem_lattice (cast_mem_lattice _)), rfl⟩)))
end ActionCompatibilityData

theorem pairing_fromBlocks (x y : ι ⊕ ι → ℂ) :
    logDeriv2 (fromBlocks Ω 0 0 Ω) x y = logDeriv2 Ω (x ∘ .inl) (y ∘ .inl) + logDeriv2 Ω (x ∘ .inr) (y ∘ .inr) := by
  simp [logDeriv2, dotProduct, mulVec, intToComplex_apply]
theorem eigen_fromBlocks_iff (v : ι ⊕ ι → ℂ) : local_rules (fromBlocks J 0 0 J) *ᵥ v = I • v ↔
    local_rules J *ᵥ (v ∘ .inl) = I • (v ∘ .inl) ∧ local_rules J *ᵥ (v ∘ .inr) = I • (v ∘ .inr) := by
  simp [funext_iff, dotProduct, mulVec, realToComplex_apply]
theorem ActionCompatibilityData.abelianProd (D : ActionCompatibilityData Ω χ J Θ) : ActionCompatibilityData (fromBlocks Ω 0 0 Ω) (fun m => χ (m ∘ .inl) * χ (m ∘ .inr))
    (fromBlocks J 0 0 J) (fun y => Θ (y ∘ .inl) * Θ (y ∘ .inr)) := by
  obtain ⟨y₀, hy⟩ := Function.ne_iff.1 D.ne
  replace hy : Θ y₀ ≠ 0 := hy
  have hRealBlockDiagonal : realSquareMatrix (fromBlocks Ω 0 0 Ω) = fromBlocks (realSquareMatrix Ω) 0 0 (realSquareMatrix Ω) := by
    ext (i | i) (j | j) <;> simp [intToReal_apply]
  refine ⟨⟨?_, ?_⟩, ?_, ?_, fun m => ?_, ⟨?_, fun v hWitness y => ?_⟩, fun m => translate_eq_smul_iff.2 fun y => ?_,
    Function.ne_iff.2 ⟨Sum.elim y₀ y₀, mul_ne_zero hy hy⟩, fun f hf hl => ?_⟩
  · simp [fromBlocks_transpose, D.form.fiberPerm, fromBlocks_neg]
  · rw [← fromBlocks_one, fromBlocks_neg]; simp [fromBlocks_multiply, D.form.sq]
  · rw [← fromBlocks_one, fromBlocks_neg]; simp [fromBlocks_multiply, D.sq]
  · simp [hRealBlockDiagonal, fromBlocks_transpose, fromBlocks_multiply, fromBlocks_add, D.sp]
  · linear_combination χ (m ∘ .inr) * χ (m ∘ .inr) * D.leftRightDotProduct (m ∘ .inl) + D.leftRightDotProduct (m ∘ .inr)
  · have := (D.holomorphic.1.comp (LinearMap.funLeft ℂ ℂ (Sum.inl : ι → ι ⊕ ι)) 0).mul
      (D.holomorphic.1.comp (LinearMap.funLeft ℂ ℂ Sum.inr) 0)
    simp only [add_zero] at this; exact this
  · obtain ⟨h1, h2⟩ := (eigen_fromBlocks_iff v).1 hWitness
    change Θ (y ∘ .inl + v ∘ .inl) * Θ (y ∘ .inr + v ∘ .inr) = _
    rw [D.holomorphic.2 _ h1, D.holomorphic.2 _ h2, pairing_fromBlocks, neg_add, add_div, ex_add]; ring
  · change Θ (y ∘ .inl + matrixCentralizer (m ∘ .inl)) * Θ (y ∘ .inr + matrixCentralizer (m ∘ .inr)) = _
    rw [D.theta_add_lattice, D.theta_add_lattice, pairing_fromBlocks, add_div, ex_add]
    change _ = _ * (ex (logDeriv2 Ω (matrixCentralizer (m ∘ .inl)) _ / 2) * ex (logDeriv2 Ω (matrixCentralizer (m ∘ .inr)) _ / 2)) * _
    ring
  · have h1 : ∀ z, ∃ c : ℂ, (fun y => f (Sum.elim y z)) = c • Θ := fun z => by
      refine D.uniq _ ⟨?_, fun v hWitness y => ?_⟩ fun m => translate_eq_smul_iff.2 fun y => ?_
      · convert hf.1.comp (fromRows (1 : Matrix ι ι ℂ) (0 : Matrix ι ι ℂ)).mulVecLin (Sum.elim 0 z) using 3
        ext (i | i) <;> simp
      · have := hf.2 (Sum.elim v 0) ((eigen_fromBlocks_iff _).2 ⟨hWitness, by simp⟩) (Sum.elim y z)
        rw [pairing_fromBlocks] at this
        simpa [form_zero_left, ← Sum.elim_add_add] using this
      · have := translate_eq_smul_iff.1 (hl (Sum.elim m 0)) (Sum.elim y z)
        have h : matrixCentralizer (Sum.elim m 0 : ι ⊕ ι → ℤ) = Sum.elim (matrixCentralizer m) 0 := by ext (i | i) <;> simp [intVecToComplex_apply]
        rw [h, pairing_fromBlocks] at this
        simpa [form_zero_left, ← Sum.elim_add_add, D.char_zero_eq_one] using this
    have h2 : ∃ c : ℂ, (fun z => f (Sum.elim y₀ z)) = c • Θ := by
      refine D.uniq _ ⟨?_, fun v hWitness y => ?_⟩ fun m => translate_eq_smul_iff.2 fun y => ?_
      · convert hf.1.comp (fromRows (0 : Matrix ι ι ℂ) (1 : Matrix ι ι ℂ)).mulVecLin (Sum.elim y₀ 0) using 3
        ext (i | i) <;> simp
      · have := hf.2 (Sum.elim 0 v) ((eigen_fromBlocks_iff _).2 ⟨by simp, hWitness⟩) (Sum.elim y₀ y)
        rw [pairing_fromBlocks] at this
        simpa [form_zero_left, ← Sum.elim_add_add] using this
      · have := translate_eq_smul_iff.1 (hl (Sum.elim 0 m)) (Sum.elim y₀ y)
        have h : matrixCentralizer (Sum.elim 0 m : ι ⊕ ι → ℤ) = Sum.elim (0 : ι → ℂ) (matrixCentralizer m) := by ext (i | i) <;> simp [intVecToComplex_apply]
        rw [h, pairing_fromBlocks] at this
        simpa [form_zero_left, ← Sum.elim_add_add, D.char_zero_eq_one] using this
    obtain ⟨c, hc⟩ := h2
    refine ⟨c / Θ y₀, funext fun y => ?_⟩
    obtain ⟨c', hc'⟩ := h1 (y ∘ .inr)
    have a1 := congrFun hc' (y ∘ .inl)
    have a2 := congrFun hc' y₀
    have a3 := congrFun hc (y ∘ .inr)
    simp only [Pi.smul_apply, smul_eq_mul, Sum.elim_comp_inl_inr] at a1 a2 a3 ⊢
    field_simp
    linear_combination Θ y₀ * a1 - Θ (y ∘ .inl) * a2 + Θ (y ∘ .inl) * a3

end Siegel2.GaloisActionOnDomainPoints
