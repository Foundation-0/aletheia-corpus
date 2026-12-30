import ZilberPink.Siegel.GaloisAction.Basic
set_option autoImplicit false

noncomputable section
namespace SiegelZilberPink.ThetaGaloisAction
open Matrix Complex Filter Topology
variable {ι : Type} [Fintype ι] [DecidableEq ι]

structure Datum (Ω : Matrix ι ι ℤ) (χ : (ι → ℤ) → ℂ) (J : Matrix ι ι ℝ) (Θ : (ι → ℂ) → ℂ) : Prop where
  form : Form Ω
  sq : J * J = -1
  sp : Jᵀ * mr Ω + mr Ω * J = 0
  sgn : ∀ m, χ m * χ m = 1
  hol : Θ ∈ HolomorphicForComplexStructure Ω J
  law : ∀ m, L Ω (cz m) Θ = χ m • Θ
  ne : Θ ≠ 0
  uniq : ∀ f ∈ HolomorphicForComplexStructure Ω J, (∀ m, L Ω (cz m) f = χ m • f) → ∃ c : ℂ, f = c • Θ

variable {Ω : Matrix ι ι ℤ} {χ : (ι → ℤ) → ℂ} {J : Matrix ι ι ℝ} {Θ : (ι → ℂ) → ℂ}

theorem Form.self (h : Form Ω) (x : ι → ℂ) : om Ω x x = 0 := by linear_combination (1 / 2) * h.comm x x
theorem law_iff {f : (ι → ℂ) → ℂ} {x : ι → ℂ} {c : ℂ} :
    L Ω x f = c • f ↔ ∀ y, f (y + x) = c * ex (om Ω x y / 2) * f y := by
  have key : ∀ y, ex (om Ω x y / 2) * ex (-om Ω x y / 2) = 1 := fun y => by
    rw [← ex_add, ← ex_zero]; congr 1; ring
  refine ⟨fun h y => ?_, fun h => funext fun y => ?_⟩
  · have := congrFun h y
    simp only [L_apply, Pi.smul_apply, smul_eq_mul] at this
    linear_combination ex (om Ω x y / 2) * this - f (y + x) * key y
  · simp only [L_apply, Pi.smul_apply, smul_eq_mul, h y]
    linear_combination c * f y * key y
theorem eig_col (hJ : J * J = -1) (q : ι → ℂ) : rc J *ᵥ (rc J *ᵥ q + I • q) = I • (rc J *ᵥ q + I • q) := by
  rw [mulVec_add, mulVec_mulVec, ← map_mul, hJ, mulVec_smul, smul_add, smul_smul, I_mul_I]
  simp [neg_mulVec, add_comm]

namespace Datum
variable (D : Datum Ω χ J Θ)
include D
theorem chi_add (m m' : ι → ℤ) : χ m * χ m' = ex (om Ω (cz m) (cz m') / 2) * χ (m + m') := by
  have := L_L D.form (cz m) (cz m') Θ
  rw [← map_add, D.law, D.law, map_smul, D.law, smul_smul, smul_smul] at this
  rw [mul_comm]; exact smul_left_injective ℂ D.ne this
theorem chi_two (m : ι → ℤ) : χ (m + m) = 1 := by
  have := D.chi_add m m
  rw [D.sgn, D.form.self, zero_div, ex_zero, one_mul] at this; exact this.symm
theorem chi_zero : χ 0 = 1 := by simpa using D.chi_two 0
theorem chi_mod (m m' : ι → ℤ) : χ (m + (m' + m')) = χ m := by
  have := D.chi_add m (m' + m')
  obtain ⟨n, hn⟩ := exists_int_bilinearForm_of_mem_integralVectors Ω (cz_mem_integralVectors m) (cz_mem_integralVectors m')
  rw [D.chi_two, map_add, om_add_right₂, hn, add_self_div_two, ex_int] at this
  simpa using this.symm
theorem theta_add_intVector (m : ι → ℤ) (y : ι → ℂ) : Θ (y + cz m) = χ m * ex (om Ω (cz m) y / 2) * Θ y := law_iff.1 (D.law m) y
theorem law2 {v : ι → ℂ} (hv : v ∈ IntegralVectors ι) (y : ι → ℂ) : Θ (y + (2 : ℂ) • v) = ex (om Ω v y) * Θ y := by
  obtain ⟨m, rfl⟩ := hv
  rw [two_smul, ← map_add, D.theta_add_intVector, D.chi_two, map_add, om_add_left₂, add_self_div_two, one_mul]
theorem per {N : ℕ} {y v : ι → ℂ} (hy : (N : ℂ) • y ∈ IntegralVectors ι) (hv : v ∈ IntegralVectors ι) : Θ (y + (2 * N : ℂ) • v) = Θ y := by
  obtain ⟨n, hn⟩ := exists_int_bilinearForm_of_mem_integralVectors Ω hv hy
  rw [mul_smul, D.law2 (natCast_smul_mem_integralVectors N hv), bilinearForm_smul_left, ← om_smul_right₂, hn, ex_int, one_mul]
theorem law_abs {y v : ι → ℂ} (hy : IsRealVector₂ y) (hv : v ∈ IntegralVectors ι) : ‖Θ (y + v)‖ = ‖Θ y‖ := by
  have h1 := om_im_eq_zero Ω (QQ_of_mem_ZZ hv).rr hy
  obtain ⟨m, rfl⟩ := hv
  have h2 : ‖χ m‖ = 1 := by
    have := congrArg norm (D.sgn m)
    rw [norm_mul, norm_one] at this
    nlinarith [norm_nonneg (χ m)]
  rw [D.theta_add_intVector, norm_mul, norm_mul, h2, norm_ex]; simp [h1]
theorem split (y : ι → ℂ) : ∃ r v, IsRealVector₂ r ∧ rc J *ᵥ v = I • v ∧ y = r + v := by
  refine ⟨cr ((fun i => (y i).re) - J *ᵥ fun i => (y i).im), _, RR_cr _, eig_col D.sq (cr fun i => (y i).im), ?_⟩
  rw [rc_mulVec_cr]; ext i; apply Complex.ext <;> simp [cr]

theorem integral_of_norm_translation_invariant {p : ι → ℂ} (hp : IsRealVector₂ p) (h : ∀ y, IsRationalVector₂ y → ‖Θ (y + p)‖ = ‖Θ y‖) (i : ι) : ∃ n : ℤ, p i = n := by
  have hc := D.hol.1.1
  have hf := translationOperator_mem_functionSpace D.form D.hol p
  set f := L Ω p Θ with hfd
  have h1 : ∀ y, ‖f y‖ = ‖Θ y‖ := fun y => by
    obtain ⟨r, v, hr, hv, rfl⟩ := D.split y
    have : ‖Θ (r + p)‖ = ‖Θ r‖ := dense_ind (isClosed_eq (by fun_prop) (by fun_prop)) h hr
    rw [hf.2 v hv, D.hol.2 v hv, norm_mul, norm_mul, hfd, L_apply, norm_mul, this, norm_ex (-om Ω p r / 2)]
    simp [om_im_eq_zero Ω hp hr]
  obtain ⟨y, hy⟩ := Function.ne_iff.1 D.ne
  replace hy : Θ y ≠ 0 := hy
  have h2 : ∀ q, f (y + q) * Θ y = f y * Θ (y + q) := fun q => by
    have hA := hf.1.2 y q
    have hB := D.hol.1.2 y q
    have hne : ∀ᶠ ζ : ℂ in 𝓝 0, Θ (y + ζ • q) ≠ 0 := hB.continuous.continuousAt.eventually_ne (by simpa using hy)
    have h3 := eventually_eq_of_isLocalMax_norm (f := fun ζ : ℂ => f (y + ζ • q) / Θ (y + ζ • q)) (c := 0)
      (hne.mono fun ζ h => (hA ζ).div (hB ζ) h)
      (hne.mono fun ζ h => by simp [h1, h, hy])
    have h4 : (fun ζ : ℂ => f (y + ζ • q) * Θ y) = fun ζ : ℂ => f y * Θ (y + ζ • q) := by
      refine AnalyticOnNhd.eq_of_eventuallyEq (z₀ := 0) (fun x _ => (hA.mul_const _).analyticAt x)
        (fun x _ => (hB.const_mul _).analyticAt x) ?_
      filter_upwards [h3, hne] with ζ h h'
      simp only [zero_smul, add_zero] at h
      rw [div_eq_div_iff h' hy] at h; exact h
    simpa using congrFun h4 1
  have hyp : Θ (y + p) ≠ 0 := fun h0 => hy (by have := h1 y; rw [hfd, L_apply, h0] at this; simpa using this.symm)
  set m : ι → ℤ := (-Ω) *ᵥ Pi.single i 1
  have h5 := h2 (cz m)
  have hχ : χ m ≠ 0 := left_ne_zero_of_mul_eq_one (D.sgn m)
  rw [hfd, L_apply, L_apply, add_right_comm, D.theta_add_intVector, D.theta_add_intVector] at h5
  obtain ⟨n, hn⟩ := ex_eq (a := -om Ω p (y + cz m) / 2 + om Ω (cz m) (y + p) / 2)
    (b := -om Ω p y / 2 + om Ω (cz m) y / 2) (by
      rw [ex_add, ex_add]
      refine mul_right_cancel₀ (mul_ne_zero hχ (mul_ne_zero hy hyp)) ?_
      linear_combination h5)
  have h6 : om Ω p (cz m) = p i := by
    rw [← mc_mulVec_cz, D.form.dual]; simp [dotProduct, cz_apply_eq_intCast, Pi.single_apply]
  refine ⟨-n, ?_⟩
  simp only [om_add_right₂] at hn
  push_cast; linear_combination -hn - h6 + (1 / 2) * D.form.comm p (cz m)

theorem proj {f : (ι → ℂ) → ℂ} (hf : f ∈ HolomorphicForComplexStructure Ω J) (h0 : f ≠ 0) {E : ℕ} (hE : 0 < E)
    (hp : ∀ m : ι → ℤ, L Ω (cz (((2 * E : ℕ) : ℤ) • m)) f = f) :
    Θ ∈ Submodule.span ℂ {h | ∃ x, IsRationalVector₂ x ∧ h = L Ω x f} := by
  set e := 2 * E with he
  have : NeZero e := ⟨by omega⟩
  have he0 : (e : ℂ) ≠ 0 := NeZero.ne _
  set M : (ι → ℤ) → ((ι → ℂ) → ℂ) →ₗ[ℂ] ((ι → ℂ) → ℂ) := fun m => χ m • L Ω (cz m) with hM
  have hMM : ∀ m m' h, M m (M m' h) = M (m + m') h := fun m m' h => by
    obtain ⟨n, hn⟩ := exists_int_bilinearForm_of_mem_integralVectors Ω (cz_mem_integralVectors m) (cz_mem_integralVectors m')
    simp only [hM, LinearMap.smul_apply, map_smul, L_L D.form, smul_smul, map_add]
    congr 1
    have : ex (n / 2) * ex (n / 2) = 1 := by rw [← ex_add, add_halves, ex_int]
    have h2 := D.chi_add m m'
    rw [hn] at h2 ⊢
    linear_combination ex (n / 2) * h2 + χ (m + m') * this
  let lift : (ι → ZMod e) → ι → ℤ := fun μ i => (μ i).val
  let bar : (ι → ℤ) → ι → ZMod e := fun m i => m i
  have hlift : ∀ m μ, M m (M (lift μ) f) = M (lift (μ + bar m)) f := fun m μ => by
    have : ∀ i, ∃ k : ℤ, (m + lift μ) i - lift (μ + bar m) i = e * k := fun i => by
      refine (ZMod.intCast_zmod_eq_zero_iff_dvd _ e).1 ?_
      simp [lift, bar, add_comm]
    choose k hk using this
    have h1 : m + lift μ = lift (μ + bar m) + (e : ℤ) • k := by
      ext i; have := hk i; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at this ⊢; linarith
    have h2 : M ((e : ℤ) • k) f = f := by
      have : (e : ℤ) • k = (E : ℤ) • k + (E : ℤ) • k := by rw [← add_smul, he]; congr 1; push_cast; ring
      simp only [hM, LinearMap.smul_apply, hp]; rw [this, D.chi_two, one_smul]
    rw [hMM, h1, ← hMM, h2]
  let ψ : AddChar (ZMod e) ℂ := ZMod.stdAddChar
  let G : (ι → ZMod e) → (ι → ℂ) → ℂ := fun k => ∑ μ, ψ (k ⬝ᵥ μ) • M (lift μ) f
  have hG : ∃ k, G k ≠ 0 := by
    by_contra! hz
    have h1 : ∑ k, G k = 0 := by simp [hz]
    simp only [G] at h1
    rw [Finset.sum_comm, Finset.sum_eq_single 0] at h1
    · have : lift 0 = 0 := by ext; simp [lift]
      rw [← Finset.sum_smul] at h1
      simp [this, hM, D.chi_zero, L_zero, h0, NeZero.ne e] at h1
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
  have hMG : ∀ m, ψ (k ⬝ᵥ bar m) • M m (G k) = G k := fun m => by
    simp only [G, map_sum, map_smul, hlift, Finset.smul_sum, smul_smul]
    refine Fintype.sum_equiv (Equiv.addRight (bar m)) _ _ fun μ => ?_
    simp [AddChar.map_add_eq_mul, mul_comm]
  set x : ι → ℂ := mc (-Ω) *ᵥ ((e : ℂ)⁻¹ • cz (lift k)) with hx
  have hxq : IsRationalVector₂ x := ((QQ_of_mem_ZZ (cz_mem_integralVectors _)).div (NeZero.pos e)).mul _
  have hψ : ∀ m, ψ (k ⬝ᵥ bar m) = ex (om Ω (cz m) x) := fun m => by
    have : k ⬝ᵥ bar m = ((lift k ⬝ᵥ m : ℤ) : ZMod e) := by simp [dotProduct, lift, bar]
    rw [this, hx, D.form.dual, ZMod.stdAddChar_coe, ex]
    congr 1
    simp only [dotProduct, cz_apply_eq_intCast, Pi.smul_apply, smul_eq_mul, Int.cast_sum, Int.cast_mul, mul_div_assoc,
      Finset.sum_div]
    congr 2; ext i; field_simp
  have hGH : G k ∈ HolomorphicForComplexStructure Ω J := Submodule.sum_mem _ fun μ _ =>
    Submodule.smul_mem _ _ (Submodule.smul_mem _ _ (translationOperator_mem_functionSpace D.form hf _))
  obtain ⟨c, hc⟩ := D.uniq _ (translationOperator_mem_functionSpace D.form hGH x) fun m => by
    conv_rhs => rw [← hMG m]
    simp only [hM, LinearMap.smul_apply, map_smul, L_L D.form, smul_smul, hψ]
    rw [add_comm x]; congr 1
    have : ex (om Ω (cz m) x) * ex (om Ω x (cz m) / 2) = ex (om Ω (cz m) x / 2) := by
      rw [← ex_add]; congr 1; linear_combination (1 / 2) * D.form.comm x (cz m)
    linear_combination -this - ex (om Ω (cz m) x) * ex (om Ω x (cz m) / 2) * D.sgn m
  have hc0 : c ≠ 0 := fun h => L_ne x hk (by rw [hc, h, zero_smul])
  rw [← Submodule.smul_mem_iff _ hc0, ← hc]
  simp only [G, map_sum, map_smul, hM, LinearMap.smul_apply, L_L D.form]
  exact Submodule.sum_mem _ fun μ _ => Submodule.smul_mem _ _ (Submodule.smul_mem _ _ (Submodule.smul_mem _ _
    (Submodule.subset_span ⟨_, hxq.add (QQ_of_mem_ZZ (cz_mem_integralVectors _)), rfl⟩)))
end Datum

theorem om_fromBlocks (x y : ι ⊕ ι → ℂ) :
    om (fromBlocks Ω 0 0 Ω) x y = om Ω (x ∘ .inl) (y ∘ .inl) + om Ω (x ∘ .inr) (y ∘ .inr) := by
  simp [om, dotProduct, mulVec, mc_apply]
theorem eig_blocks (v : ι ⊕ ι → ℂ) : rc (fromBlocks J 0 0 J) *ᵥ v = I • v ↔
    rc J *ᵥ (v ∘ .inl) = I • (v ∘ .inl) ∧ rc J *ᵥ (v ∘ .inr) = I • (v ∘ .inr) := by
  simp [funext_iff, dotProduct, mulVec, rc_apply]
theorem Datum.prod (D : Datum Ω χ J Θ) : Datum (fromBlocks Ω 0 0 Ω) (fun m => χ (m ∘ .inl) * χ (m ∘ .inr))
    (fromBlocks J 0 0 J) (fun y => Θ (y ∘ .inl) * Θ (y ∘ .inr)) := by
  obtain ⟨y₀, hy⟩ := Function.ne_iff.1 D.ne
  replace hy : Θ y₀ ≠ 0 := hy
  have hmr : mr (fromBlocks Ω 0 0 Ω) = fromBlocks (mr Ω) 0 0 (mr Ω) := by
    ext (i | i) (j | j) <;> simp [realMatrixOfInt_apply]
  refine ⟨⟨?_, ?_⟩, ?_, ?_, fun m => ?_, ⟨?_, fun v hv y => ?_⟩, fun m => law_iff.2 fun y => ?_,
    Function.ne_iff.2 ⟨Sum.elim y₀ y₀, mul_ne_zero hy hy⟩, fun f hf hl => ?_⟩
  · simp [fromBlocks_transpose, D.form.skew, fromBlocks_neg]
  · rw [← fromBlocks_one, fromBlocks_neg]; simp [fromBlocks_multiply, D.form.sq]
  · rw [← fromBlocks_one, fromBlocks_neg]; simp [fromBlocks_multiply, D.sq]
  · simp [hmr, fromBlocks_transpose, fromBlocks_multiply, fromBlocks_add, D.sp]
  · linear_combination χ (m ∘ .inr) * χ (m ∘ .inr) * D.sgn (m ∘ .inl) + D.sgn (m ∘ .inr)
  · have := (D.hol.1.comp (LinearMap.funLeft ℂ ℂ (Sum.inl : ι → ι ⊕ ι)) 0).mul
      (D.hol.1.comp (LinearMap.funLeft ℂ ℂ Sum.inr) 0)
    simp only [add_zero] at this; exact this
  · obtain ⟨h1, h2⟩ := (eig_blocks v).1 hv
    change Θ (y ∘ .inl + v ∘ .inl) * Θ (y ∘ .inr + v ∘ .inr) = _
    rw [D.hol.2 _ h1, D.hol.2 _ h2, om_fromBlocks, neg_add, add_div, ex_add]; ring
  · change Θ (y ∘ .inl + cz (m ∘ .inl)) * Θ (y ∘ .inr + cz (m ∘ .inr)) = _
    rw [D.theta_add_intVector, D.theta_add_intVector, om_fromBlocks, add_div, ex_add]
    change _ = _ * (ex (om Ω (cz (m ∘ .inl)) _ / 2) * ex (om Ω (cz (m ∘ .inr)) _ / 2)) * _
    ring
  · have h1 : ∀ z, ∃ c : ℂ, (fun y => f (Sum.elim y z)) = c • Θ := fun z => by
      refine D.uniq _ ⟨?_, fun v hv y => ?_⟩ fun m => law_iff.2 fun y => ?_
      · convert hf.1.comp (fromRows (1 : Matrix ι ι ℂ) (0 : Matrix ι ι ℂ)).mulVecLin (Sum.elim 0 z) using 3
        ext (i | i) <;> simp
      · have := hf.2 (Sum.elim v 0) ((eig_blocks _).2 ⟨hv, by simp⟩) (Sum.elim y z)
        rw [om_fromBlocks] at this
        simpa [om_zero_left, ← Sum.elim_add_add] using this
      · have := law_iff.1 (hl (Sum.elim m 0)) (Sum.elim y z)
        have h : cz (Sum.elim m 0 : ι ⊕ ι → ℤ) = Sum.elim (cz m) 0 := by ext (i | i) <;> simp [cz_apply_eq_intCast]
        rw [h, om_fromBlocks] at this
        simpa [om_zero_left, ← Sum.elim_add_add, D.chi_zero] using this
    have h2 : ∃ c : ℂ, (fun z => f (Sum.elim y₀ z)) = c • Θ := by
      refine D.uniq _ ⟨?_, fun v hv y => ?_⟩ fun m => law_iff.2 fun y => ?_
      · convert hf.1.comp (fromRows (0 : Matrix ι ι ℂ) (1 : Matrix ι ι ℂ)).mulVecLin (Sum.elim y₀ 0) using 3
        ext (i | i) <;> simp
      · have := hf.2 (Sum.elim 0 v) ((eig_blocks _).2 ⟨by simp, hv⟩) (Sum.elim y₀ y)
        rw [om_fromBlocks] at this
        simpa [om_zero_left, ← Sum.elim_add_add] using this
      · have := law_iff.1 (hl (Sum.elim 0 m)) (Sum.elim y₀ y)
        have h : cz (Sum.elim 0 m : ι ⊕ ι → ℤ) = Sum.elim (0 : ι → ℂ) (cz m) := by ext (i | i) <;> simp [cz_apply_eq_intCast]
        rw [h, om_fromBlocks] at this
        simpa [om_zero_left, ← Sum.elim_add_add, D.chi_zero] using this
    obtain ⟨c, hc⟩ := h2
    refine ⟨c / Θ y₀, funext fun y => ?_⟩
    obtain ⟨c', hc'⟩ := h1 (y ∘ .inr)
    have a1 := congrFun hc' (y ∘ .inl)
    have a2 := congrFun hc' y₀
    have a3 := congrFun hc (y ∘ .inr)
    simp only [Pi.smul_apply, smul_eq_mul, Sum.elim_comp_inl_inr] at a1 a2 a3 ⊢
    field_simp
    linear_combination Θ y₀ * a1 - Θ (y ∘ .inl) * a2 + Θ (y ∘ .inl) * a3

end SiegelZilberPink.ThetaGaloisAction
