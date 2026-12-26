/- Reading edition
Shows theta data are stable under block-diagonal tensor powers, expresses translates of
theta functions through isogeny-scaled sums, and relates real period coordinates to scaled
integer matrix actions.
-/

import P.MixedShimura.T.ThetaArithmeticStatementInterfaces
import P.Siegel.T.ThetaCoordinateIdentities
import P.Siegel.T.TransportOfEndomorphismsAndSimilitudes

set_option autoImplicit false
noncomputable section
namespace MixedShimura2.MixedArithmeticBounds.I
open Matrix Complex Siegel2 Siegel2.GaloisActionOnDomainPoints
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] {Ω : Matrix ι ι ℤ}
  {χ χ' : (ι → ℤ) → ℂ} {J J' : Matrix ι ι ℝ} {Θ thetaTwo2 : (ι → ℂ) → ℂ}

theorem proj (D : ActionCompatibilityData Ω χ J Θ) {f : (ι → ℂ) → ℂ} (hf : f ∈ polarizedHolomorphicSubmodule Ω J) (h0 : f ≠ 0) {E : ℕ} (hE : 0 < E)
    (hp : ∀ m : ι → ℤ, L Ω (matrixCentralizer (((2 * E : ℕ) : ℤ) • m)) f = f) :
    ∃ (c : ℂ) (n : (ι → Fin (2 * E)) → ℤ) (y : (ι → Fin (2 * E)) → ι → ℤ), c ≠ 0 ∧
      c • Θ = ∑ μ, ex (n μ / (2 * (2 * E : ℕ))) • L Ω (((2 * E : ℕ) : ℂ)⁻¹ • matrixCentralizer (y μ)) f := by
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
  have : ∀ μ, ∃ (n : ℤ) (y : ι → ℤ), L Ω x (ψ (k ⬝ᵥ μ) • M (lift μ) f) =
      ex (n / (2 * e)) • L Ω ((e : ℂ)⁻¹ • matrixCentralizer y) f := fun μ => by
    obtain ⟨p, hp⟩ := form_lattice_eq_int Ω (cast_mem_lattice (lift μ)) (mulVec_mem_lattice (-Ω) (cast_mem_lattice (lift k)))
    obtain ⟨ε, hε⟩ : ∃ ε : ℤ, χ (lift μ) = ex (ε / 2) := (mul_self_eq_one_iff.1 (D.leftRightDotProduct _)).elim
      (fun h => ⟨0, by rw [h, Int.cast_zero, zero_div, GaloisActionOnDomainPoints.ex_zero]⟩) fun h => ⟨1, by
        rw [h, ← exp_pi_mul_I, ex]; congr 1; push_cast; ring⟩
    have h1 := hψ (lift μ)
    have h2 := D.form.mul_eq_smul_one_of_reverse x (matrixCentralizer (lift μ))
    rw [show logDeriv2 Ω (matrixCentralizer (lift μ)) x = (e : ℂ)⁻¹ * p by rw [hx, mulVec_smul, form_smul_right, hp]] at h1 h2
    rw [show reduceExponentsModulo (lift μ) = μ from funext fun i => by simp [reduceExponentsModulo, lift]] at h1
    refine ⟨p + ε * e, (-Ω) *ᵥ lift k + (e : ℤ) • lift μ, ?_⟩
    rw [map_add, intVecToComplex_zsmul, Int.cast_natCast, smul_add, inv_smul_smul₀ he0, ← intToComplex_mulVec_cast, ← mulVec_smul, ← hx]
    simp only [hM, LinearMap.smul_apply, map_smul, translate_comp D.form, smul_smul, h1, hε, ← ex_add,
      eq_neg_of_add_eq_zero_left h2]
    congr 2
    push_cast
    field_simp
    ring
  choose n y hy using this
  let q : (ι → Fin e) ≃ (ι → ZMod e) := Equiv.piCongrRight fun _ => (ZMod.finEquiv e).toEquiv
  exact ⟨c, n ∘ q, y ∘ q, hc0, by
    rw [← hc, map_sum, Finset.sum_congr rfl fun μ _ => hy μ, ← q.sum_comp]; rfl⟩

theorem first_joint_of_inputs (D₁ : ActionCompatibilityData Ω χ J Θ) (D₂ : ActionCompatibilityData Ω χ' J' thetaTwo2) {A : Matrix ι ι ℤ} {D : ℕ} (hD : 0 < D)
    (hA : Aᵀ * Ω * A = ((D : ℤ) ^ 2) • Ω) (hIndexJ : realSquareMatrix A * J = J' * realSquareMatrix A) : ∃ s : ℂ, s ≠ 0 ∧ ∀ M : ℕ, 0 < M → ∀ c : ι → ℤ,
    ∃ (n : (ι → Fin (2 * D)) → ℤ) (x : (ι → Fin (2 * D)) → ι → ℤ), ∀ y,
      s * L Ω ((M : ℂ)⁻¹ • matrixCentralizer c) thetaTwo2 ((D : ℂ)⁻¹ • hMem8 A *ᵥ y) = ∑ m, ex (n m / (2 * (2 * D ^ 2 * M) ^ 2 : ℕ)) *
        L Ω (((2 * D ^ 2 * M : ℕ) : ℂ)⁻¹ • matrixCentralizer (x m)) Θ y := by
  have hF := D₁.form
  have h0 : (D : ℂ) ≠ 0 := by exact_mod_cast hD.ne'
  have ha := scaled_similitude_preserves_form hD hA
  obtain ⟨conjData, hConj⟩ := inverse_of_form_preserving hF ha
  have hIntertwine : ((D : ℂ)⁻¹ • hMem8 A) * GaloisActionOnDomainPoints.local_rules J = GaloisActionOnDomainPoints.local_rules J' * ((D : ℂ)⁻¹ • hMem8 A) := by
    rw [smul_mul_assoc, mul_smul_comm, ← ofReal_realMatrix, ← map_mul, ← map_mul, hIndexJ]
  simp only [← smul_mulVec]
  rw [show -(hMem8 Ω * ((D : ℂ)⁻¹ • hMem8 A)ᵀ * hMem8 Ω) = (D : ℂ)⁻¹ • hMem8 (-(Ω * Aᵀ * Ω)) by simp [intToComplex_transpose]] at conjData hConj
  generalize (D : ℂ)⁻¹ • hMem8 A = a, -(Ω * Aᵀ * Ω) = B at *
  have hz : ∀ m, ((D : ℂ)⁻¹ • hMem8 B) *ᵥ matrixCentralizer m = (D : ℂ)⁻¹ • matrixCentralizer (B *ᵥ m) := fun m => by rw [smul_mulVec, intToComplex_mulVec_cast]
  generalize (D : ℂ)⁻¹ • hMem8 B = b at *
  have hb : bᵀ * hMem8 Ω * b = hMem8 Ω := by
    conv_lhs => rw [← ha, ← mul_assoc, ← mul_assoc, ← transpose_mul, mul_assoc, hConj]
    simp
  obtain ⟨s, n, x, s0, e⟩ := proj D₂ (comp_mem_thetaSpace hb (by
    linear_combination (norm := noncomm_ring) conjData * (GaloisActionOnDomainPoints.local_rules J * b) - b * hIntertwine * b - b * GaloisActionOnDomainPoints.local_rules J' * hConj) D₁.holomorphic)
    (fun h => D₁.ne (funext fun y => by simpa [conjData] using congrFun h (a *ᵥ y))) hD fun m => funext fun y => by
      rw [translate_comp_linear hb, hz, mulVec_smul, intVecToComplex_zsmul, smul_smul, show (D : ℂ)⁻¹ * ((2 * D : ℕ) : ℤ) = 2 by
        push_cast; field_simp, two_smul, ← map_add, D₁.law, D₁.char_double_eq_one, one_smul]
  refine ⟨s, s0, fun M hM c => ?_⟩
  have M0 : (M : ℂ) ≠ 0 := by exact_mod_cast hM.ne'
  choose p hp using fun m => form_lattice_eq_int Ω (cast_mem_lattice c) (cast_mem_lattice (x m))
  refine ⟨fun m => 2 * D ^ 3 * M * (n m * M + p m), fun m => B *ᵥ ((2 * D : ℤ) • c + (M : ℤ) • x m), fun y => ?_⟩
  have := congrFun (congrArg (L Ω ((M : ℂ)⁻¹ • matrixCentralizer c)) e) (a *ᵥ y)
  simp only [map_smul, map_sum, translate_comp hF, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, translate_comp_linear hb, mulVec_mulVec, conjData,
    one_mulVec, form_smul_left, form_smul_right, hp, ← mul_assoc, ← ex_add, mulVec_add, mulVec_smul, hz] at this
  refine this.trans (Finset.sum_congr rfl fun m _ => ?_)
  congr 3
  · push_cast
    field_simp
  · simp only [mulVec_add, mulVec_smul, map_add, intVecToComplex_zsmul, smul_add, smul_smul]
    push_cast
    congr 3 <;> field_simp

theorem blockDiag_mulVec_apply {R : Type} [CommRing R] (A : Matrix ι ι R) (x : ι × κ → R) (i j) :
    (rowSchedule κ A *ᵥ x) (i, j) = (A *ᵥ fun i => x (i, j)) i := by
  simp [rowSchedule, mulVec, dotProduct, Fintype.sum_prod_type, blockDiagonal_apply]

theorem blockVector_rowSchedule (x y : ι × κ → ℂ) : logDeriv2 (rowSchedule κ Ω) x y = ∑ j, logDeriv2 Ω (fun i => x (i, j)) fun i => y (i, j) := by
  rw [logDeriv2, show hMem8 (rowSchedule κ Ω) = rowSchedule κ (hMem8 Ω) from blockDiagonal_map _ _ (map_zero _), dotProduct,
    Fintype.sum_prod_type_right]
  simp only [blockDiag_mulVec_apply]
  rfl

theorem ex_blockVector_rowSchedule (c : ℂ) (x y : ι × κ → ℂ) :
    ex (c * logDeriv2 (rowSchedule κ Ω) x y) = ∏ j, ex (c * logDeriv2 Ω (fun i => x (i, j)) fun i => y (i, j)) := by
  simp only [ex, blockVector_rowSchedule, Finset.mul_sum, exp_sum]

theorem translate_product_theta (x y : ι × κ → ℂ) : L (rowSchedule κ Ω) x (fun y => ∏ j, Θ fun i => y (i, j)) y =
    ∏ j, L Ω (fun i => x (i, j)) Θ fun i => y (i, j) := by
  simp only [GaloisActionOnDomainPoints.translate_apply, div_eq_inv_mul, ← neg_mul_comm, ex_blockVector_rowSchedule, Finset.prod_mul_distrib]
  rfl

theorem pow (D : ActionCompatibilityData Ω χ J Θ) : ActionCompatibilityData (rowSchedule κ Ω) (fun m => ∏ j, χ fun i => m (i, j)) (rowSchedule κ J)
    fun y => ∏ j, Θ fun i => y (i, j) := by
  obtain ⟨y₀, hy⟩ := Function.ne_iff.1 D.ne
  replace hy : Θ y₀ ≠ 0 := hy
  have sq : ∀ {R : Type} [CommRing R] {A : Matrix ι ι R}, A * A = -1 → rowSchedule κ A * rowSchedule κ A = -1 := fun h => by
    rw [rowSchedule, ← blockDiagonal_mul, h, ← blockDiagonal_one, ← blockDiagonal_neg]; rfl
  have hEigen : ∀ v : ι × κ → ℂ, GaloisActionOnDomainPoints.local_rules (rowSchedule κ J) *ᵥ v = I • v ↔ ∀ j, (GaloisActionOnDomainPoints.local_rules J *ᵥ fun i => v (i, j)) = I • fun i => v (i, j) :=
    fun v => by
      rw [show GaloisActionOnDomainPoints.local_rules (rowSchedule κ J) = rowSchedule κ (GaloisActionOnDomainPoints.local_rules J) from blockDiagonal_map _ _ (map_zero _), funext_iff, Prod.forall,
        forall_comm]
      simp only [blockDiag_mulVec_apply, funext_iff, Pi.smul_apply]
  refine ⟨⟨by rw [rowSchedule, blockDiagonal_transpose, ← blockDiagonal_neg, D.form.fiberPerm]; rfl, sq D.form.sq⟩, sq D.sq, ?_,
    fun m => by simp only [← Finset.prod_mul_distrib, D.leftRightDotProduct, Finset.prod_const_one], ⟨?_, fun v hWitness y => ?_⟩,
    fun m => funext fun y => ?_, Function.ne_iff.2 ⟨fun p => y₀ p.1, Finset.prod_ne_zero_iff.2 fun _ _ => hy⟩,
    fun f hf hl => ?_⟩
  · rw [show realSquareMatrix (rowSchedule κ Ω) = rowSchedule κ (realSquareMatrix Ω) from blockDiagonal_map _ _ (map_zero _), rowSchedule, rowSchedule, blockDiagonal_transpose,
      ← blockDiagonal_mul, ← blockDiagonal_mul, ← blockDiagonal_add, ← blockDiagonal_zero]
    exact congrArg _ (funext fun _ => D.sp)
  · have := fun j : κ => D.holomorphic.1.comp (LinearMap.funLeft ℂ ℂ fun i => (i, j)) 0
    simp only [add_zero] at this
    exact ⟨continuous_finsetProd _ fun j _ => (this j).1, fun p q =>
      Differentiable.fun_finsetProd fun j _ => (this j).2 p q⟩
  · simp only [div_eq_inv_mul, ← neg_mul_comm, ex_blockVector_rowSchedule, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun j _ => (D.holomorphic.2 _ ((hEigen v).1 hWitness j) fun i => y (i, j)).trans (by
      rw [neg_div, div_eq_inv_mul, ← neg_mul])
  · rw [translate_product_theta, Pi.smul_apply, smul_eq_mul, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun j _ => congrFun (D.law fun i => m (i, j)) _
  have h1 : ∀ j (z : ι × κ → ℂ), ∃ c : ℂ, (fun y => f fun p => if p.2 = j then y p.1 else z p) = c • Θ := fun j z => by
    have o : ∀ v y : ι → ℂ, logDeriv2 (rowSchedule κ Ω) (fun p => if p.2 = j then v p.1 else 0)
        (fun p => if p.2 = j then y p.1 else z p) = logDeriv2 Ω v y := fun v y => by
      rw [blockVector_rowSchedule, Finset.sum_eq_single j (fun l _ h => by simp only [if_neg h]; exact form_zero_left _ _) (by simp)]
      simp
    have a : ∀ v y : ι → ℂ, (fun p : ι × κ => if p.2 = j then (y + v) p.1 else z p) =
        (fun p => if p.2 = j then y p.1 else z p) + fun p => if p.2 = j then v p.1 else 0 := fun v y =>
      funext fun p => by simp only [Pi.add_apply]; split_ifs <;> simp
    refine D.uniq _ ⟨?_, fun v hWitness y => ?_⟩ fun m => translate_eq_smul_iff.2 fun y => ?_
    · convert hf.1.comp (LinearMap.pi fun p : ι × κ => if p.2 = j then LinearMap.proj p.1 else 0)
        (fun p => if p.2 = j then 0 else z p) using 3
      ext p
      simp only [Pi.add_apply, LinearMap.pi_apply]
      split_ifs <;> simp
    · simp only [a, ← o]
      refine hf.2 _ ((hEigen _).2 fun l => ?_) _
      by_cases h : l = j
      · simpa only [if_pos h] using hWitness
      · simp only [if_neg h]
        exact (mulVec_zero _).trans (smul_zero _).symm
    · have := translate_eq_smul_iff.1 (hl fun p => if p.2 = j then m p.1 else 0) fun p => if p.2 = j then y p.1 else z p
      rw [show matrixCentralizer (fun p : ι × κ => if p.2 = j then m p.1 else 0) = fun p => if p.2 = j then matrixCentralizer m p.1 else 0 from
        funext fun p => by simp [intVecToComplex_apply], o, ← a, Finset.prod_eq_single j (fun l _ h => by
          simp only [if_neg h]; exact D.char_zero_eq_one) (by simp)] at this
      simpa only [if_true] using this
  have h2 : ∀ (s : Finset κ) z, f z * Θ y₀ ^ s.card =
      (∏ j ∈ s, Θ fun i => z (i, j)) * f fun p => if p.2 ∈ s then y₀ p.1 else z p := fun s z => by
    induction s using Finset.induction_on with
    | empty => simp
    | insert j s hj ih =>
      obtain ⟨c, hc⟩ := h1 j fun p => if p.2 ∈ s then y₀ p.1 else z p
      have e1 : (f fun p => if p.2 ∈ s then y₀ p.1 else z p) = c * Θ fun i => z (i, j) :=
        (congrArg f (funext fun p => by
          by_cases h : p.2 = j
          · subst h; simp [hj]
          · simp [h])).trans (congrFun hc _)
      have e2 : (f fun p => if p.2 ∈ insert j s then y₀ p.1 else z p) = c * Θ y₀ :=
        (congrArg f (funext fun p => by by_cases h : p.2 = j <;> simp [h])).trans (congrFun hc _)
      rw [Finset.card_insert_of_notMem hj, Finset.prod_insert hj, pow_succ, ← mul_assoc, ih, e1, e2]
      ring
  exact ⟨(f fun p => y₀ p.1) / Θ y₀ ^ Fintype.card κ, funext fun z => by
    rw [Pi.smul_apply, smul_eq_mul, div_mul_eq_mul_div, eq_div_iff (pow_ne_zero _ hy), mul_comm _ (∏ _, _)]
    simpa using h2 Finset.univ z⟩

theorem chosenPoint_eq {g : ℕ} (τ : CoordinateFamily g) (N : ℕ) (a : SymplecticIndex g → ℤ) (y : SymplecticIndex g → ℝ) :
    ThetaMatrixArithmetic.twistedTranslate (-Matrix.J (Fin g) ℤ) (ThetaMatrixArithmetic.survives N a) (ThetaAndLieBounds.realOrder τ) y =
      L (Matrix.J (Fin g) ℤ) ((N : ℂ)⁻¹ • matrixCentralizer a) (complexEquality τ) (realPeriodCoords y) := by
  rw [ThetaMatrixArithmetic.twistedTranslate, GaloisActionOnDomainPoints.translate_apply, ThetaAndLieBounds.thetaFunction_eq, show (N : ℂ)⁻¹ • matrixCentralizer a = realPeriodCoords (ThetaMatrixArithmetic.survives N a) from funext fun i => by
    simp [realPeriodCoords, ThetaMatrixArithmetic.survives, intVecToComplex_apply, div_eq_inv_mul], show realPeriodCoords (y + ThetaMatrixArithmetic.survives N a) = realPeriodCoords y + realPeriodCoords (ThetaMatrixArithmetic.survives N a) from
      funext fun i => ofReal_add _ _, ThetaMatrixArithmetic.hIdem4, ex]
  generalize Matrix.J (Fin g) ℤ = E
  congr 3
  simp [ThetaMatrixArithmetic.logDeriv2, logDeriv2, dotProduct, mulVec, realPeriodCoords, intToComplex_apply, -Fintype.sum_sum_type]

theorem periodCoords_scaled_mulVec (A : Matrix ι ι ℤ) (D : ℕ) (y : ι → ℝ) :
    realPeriodCoords ((D : ℝ)⁻¹ • ThetaMatrixArithmetic.realMatrix (ThetaMatrixArithmetic.queryKey A) *ᵥ y) = (D : ℂ)⁻¹ • hMem8 A *ᵥ realPeriodCoords y := funext fun i => by
  simp [realPeriodCoords, ThetaMatrixArithmetic.realMatrix, ThetaMatrixArithmetic.queryKey, mulVec, dotProduct, intToComplex_apply]

theorem equivC (l1 : coefficientNorm2) : ThetaSymmetry := by
  have q : ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℤ), ThetaMatrixArithmetic.realMatrix (ThetaMatrixArithmetic.queryKey A) = realSquareMatrix A := fun A =>
    Matrix.ext fun i j => Rat.cast_intCast _
  refine ⟨fun g A D hD hA τ hτ τ' hτ' hIndexJ => ?_, fun g τ hτ κ _ _ A D ⟨hD, hA, hIndexJ⟩ => ?_⟩
  · obtain ⟨s, s0, H⟩ := first_joint_of_inputs (theta_datum l1 hτ) (theta_datum l1 hτ') hD hA (q A ▸ hIndexJ)
    obtain ⟨n, x, e⟩ := H 1 one_pos 0
    refine ⟨s, n, x, s0, fun y => ?_⟩
    have := e (realPeriodCoords y)
    rw [map_zero, smul_zero, translate_zero4, ← periodCoords_scaled_mulVec, ← ThetaAndLieBounds.thetaFunction_eq, mul_one] at this
    refine this.trans (Finset.sum_congr rfl fun m _ => ?_)
    rw [chosenPoint_eq, MixedShimura2.hIdem4, ex]
    congr 4
    push_cast
    ring
  · have n : ∀ {R : Type} [CommRing R] (X : MatrixFamily g R), rowSchedule κ (-X) = -rowSchedule κ X := fun X => blockDiagonal_neg fun _ => X
    replace hIndexJ : rowSchedule κ (-hcLe2 τ) * _ = _ * rowSchedule κ (-hcLe2 τ) := hIndexJ
    rw [n, mul_neg, neg_mul, smul_neg, neg_inj] at hA
    rw [n, mul_neg, neg_mul, neg_inj, q] at hIndexJ
    obtain ⟨s, s0, H⟩ := first_joint_of_inputs (pow (theta_datum l1 hτ)) (pow (theta_datum l1 hτ)) hD hA hIndexJ.symm
    refine ⟨s, s0, fun M hM c => ?_⟩
    obtain ⟨n, x, e⟩ := H M hM c
    refine ⟨fun m => ex (n m / (2 * (2 * D ^ 2 * M) ^ 2 : ℕ)), x, fun m => by
      rw [← zpow_natCast, ← ex_int_mul2, Int.cast_natCast, mul_div_cancel₀ _ (Nat.cast_ne_zero.2 (by positivity)),
        ex_intCast], fun y => ?_⟩
    have := e (realPeriodCoords y)
    simp only [← periodCoords_scaled_mulVec, translate_product_theta] at this
    simp only [chosenPoint_eq]
    exact this

end MixedShimura2.MixedArithmeticBounds.I
