import Ising.PaperII.Arithmetic.CyclotomicNorms.Descent

set_option autoImplicit false

/-!
# Paper II, stage P2B: the magnetic fixed field (Theorem `thm:fixed`)

Source: `sections/04-coefficient-reconstruction.tex`, l.85-143 (Theorem `thm:fixed`, its proof
and (eq:invariant-ratio)), and `sections/06-magnetic-field.tex`, l.21-42
(eq:magnetic-eigenspaces), of the paper in
`IsingNonDFinite_data/evidence/paper2_2026_12_16/source/`.

The statements are for an arbitrary field `K` (the paper's `E = ℚ(y)`) and `c ∈ K`, `c ≠ 0`
(the paper's `1 - y`); `σ = p2B_sigma K`, `u = p2B_u K`, `ξ = p2B_xi c`, `K(ξ) = p2B_xiField c`,
`∂_ξ = p2B_dxi c`. Characteristic zero is assumed where `u` generates (in characteristic two
`u = 1`) and where constants are computed. The paper's theorem is `p2B_fixed_paper`
(`K = ℚ(y)`, `c = 1 - y`), and its last sentence, on the algebraic closure `Ē` of `E`, is
`p2B_fixed_closure`.

* `p2B_quadratic`, `p2B_quadratic_inv`, `p2B_quadratic_roots`: `ξ t² + (2ξ + y - 1) t + ξ = 0`,
  with roots `t` and `t⁻¹`;
* `p2B_fixed_finrank`, `p2B_fixed_finiteDimensional`, `p2B_fixed_gal`, `p2B_fixed_galEquiv`,
  `p2B_fixed_isGalois`, `p2B_fixed_field` (eq:fixed);
* `p2B_u_sq`, `p2B_c_mul_u_sq`, `p2B_X_eq_u`, `p2B_adjoin_u` (eq:anti);
* `p2B_dxi_u`, `p2B_dxi_u_mul` (eq:magnetic-pv), `p2B_dxi_mem_xiField`,
  `p2B_constants_dxi`, `p2B_fixed_isPicardVessiot`, `p2B_fixed_dGal`, `p2B_fixed_dGal_eq_top`;
* `p2B_ratio_sigma`, `p2B_ratio_mem`, `p2B_RV_sigma`, `p2B_RV_mem` (eq:invariant-ratio);
* `p2B_sigma_eq_self_iff`, `p2B_sigma_eq_neg_iff`, `p2B_eigen_decomp`
  (eq:magnetic-eigenspaces), `p2B_u_sq_mem`, `p2B_w_mem`.
-/

open Polynomial

namespace Ising3D

section field

variable {K : Type*} [Field K]

/-! ### The quadratic equation of `t` over `K(ξ)` -/

/-- **Proof of `thm:fixed`, first display.** `ξ t² + (2ξ + y - 1) t + ξ = 0`, with
`c = 1 - y`. -/
theorem p2B_quadratic (c : K) :
    p2B_xi c * RatFunc.X ^ 2 + (2 * p2B_xi c - RatFunc.C c) * RatFunc.X + p2B_xi c = 0 := by
  have h1 := p2B_one_add_X_ne_zero K
  rw [p2B_xi, p2B_s]
  field_simp
  ring

/-- `t⁻¹` satisfies the same quadratic equation. -/
theorem p2B_quadratic_inv (c : K) :
    p2B_xi c * (RatFunc.X⁻¹) ^ 2 + (2 * p2B_xi c - RatFunc.C c) * RatFunc.X⁻¹ + p2B_xi c =
      0 := by
  have hX : (RatFunc.X : RatFunc K) ≠ 0 := RatFunc.X_ne_zero
  have h1 := p2B_one_add_X_ne_zero K
  rw [p2B_xi, p2B_s]
  field_simp
  ring

/-- **"The two roots are `t` and `t⁻¹`"**: the quadratic polynomial factors as
`ξ (X - t)(X - t⁻¹)` over `K(t)`. -/
theorem p2B_quadratic_roots (c : K) :
    (C (p2B_xi c) * X ^ 2 + C (2 * p2B_xi c - RatFunc.C c) * X + C (p2B_xi c) :
        (RatFunc K)[X]) =
      C (p2B_xi c) * (X - C RatFunc.X) * (X - C (RatFunc.X)⁻¹) := by
  have hX : (RatFunc.X : RatFunc K) ≠ 0 := RatFunc.X_ne_zero
  have h1 := p2B_one_add_X_ne_zero K
  have h2 : 2 * p2B_xi c - RatFunc.C c = -(p2B_xi c * (RatFunc.X + RatFunc.X⁻¹)) := by
    rw [p2B_xi, p2B_s]
    field_simp
    ring
  have h3 : (C (RatFunc.X : RatFunc K)) * C (RatFunc.X : RatFunc K)⁻¹ = 1 := by
    rw [← C_mul, mul_inv_cancel₀ hX, C_1]
  rw [h2, C_neg, C_mul, C_add]
  linear_combination (-C (p2B_xi c)) * h3

/-! ### The fixed field (eq:fixed) -/

/-- `σ` is an involution. -/
theorem p2B_sigma_sigma (f : RatFunc K) : p2B_sigma K (p2B_sigma K f) = f := by
  have h := p2B_algEquiv_ext ((p2B_sigma K).trans (p2B_sigma K)) AlgEquiv.refl (by
    rw [AlgEquiv.trans_apply, p2B_sigma_X, map_inv₀, p2B_sigma_X, inv_inv]
    rfl)
  have h2 : ((p2B_sigma K).trans (p2B_sigma K)) f = (AlgEquiv.refl : RatFunc K ≃ₐ[K] _) f := by
    rw [h]
  exact h2

/-- `σ` is not the identity: `t⁻¹ ≠ t`. -/
theorem p2B_sigma_X_ne : p2B_sigma K RatFunc.X ≠ (RatFunc.X : RatFunc K) := by
  rw [p2B_sigma_X]
  intro h
  have h2 : (RatFunc.X : RatFunc K) ^ 2 = 1 := by
    rw [pow_two]
    nth_rewrite 1 [← h]
    exact inv_mul_cancel₀ RatFunc.X_ne_zero
  have h3 : algebraMap K[X] (RatFunc K) (X ^ 2) = algebraMap K[X] (RatFunc K) 1 := by
    rw [map_pow, RatFunc.algebraMap_X, h2, map_one]
  have h4 := congrArg natDegree (RatFunc.algebraMap_injective K h3)
  rw [natDegree_X_pow, natDegree_one] at h4
  exact absurd h4 (by norm_num)

/-- **`[E(t) : E(ξ)] = 2`** (`c = 1 - y ≠ 0`). -/
theorem p2B_fixed_finrank (c : K) (hc : c ≠ 0) :
    Module.finrank (p2B_xiField c) (RatFunc K) = 2 := by
  have hC : (C c : K[X]) ≠ 0 := by
    rwa [Ne, C_eq_zero]
  have hp : (C c * X : K[X]) ≠ 0 := mul_ne_zero hC X_ne_zero
  have hq1 : (1 + X : K[X]) ≠ 0 := by
    rw [add_comm, ← C_1]
    exact (monic_X_add_C (1 : K)).ne_zero
  have hq : ((1 + X) ^ 2 : K[X]) ≠ 0 := pow_ne_zero 2 hq1
  have hdegq : ((1 + X) ^ 2 : K[X]).natDegree = 2 := by
    rw [natDegree_pow, add_comm, ← C_1, natDegree_X_add_C]
  have hdegp : (C c * X : K[X]).natDegree = 1 := natDegree_C_mul_X c hc
  have hxi : p2B_xi c =
      algebraMap K[X] (RatFunc K) (C c * X) / algebraMap K[X] (RatFunc K) ((1 + X) ^ 2) := by
    rw [p2B_xi, p2B_s, map_mul, map_pow, map_add, map_one, RatFunc.algebraMap_C,
      RatFunc.algebraMap_X, mul_div_assoc]
  have hnum : (p2B_xi c).num.natDegree ≤ 2 := by
    rw [hxi]
    have h := natDegree_le_of_dvd (RatFunc.num_div_dvd (C c * X) hq) hp
    rw [hdegp] at h
    exact h.trans (by norm_num)
  have hden : (p2B_xi c).denom.natDegree ≤ 2 := by
    rw [hxi]
    have h := natDegree_le_of_dvd (RatFunc.denom_div_dvd (C c * X) ((1 + X) ^ 2)) hq
    rwa [hdegq] at h
  have hden2 : 2 ≤ (p2B_xi c).denom.natDegree := by
    have hd0 : (p2B_xi c).denom ≠ 0 := RatFunc.denom_ne_zero _
    have hd1 : algebraMap K[X] (RatFunc K) (p2B_xi c).denom ≠ 0 :=
      RatFunc.algebraMap_ne_zero hd0
    have hq2 : algebraMap K[X] (RatFunc K) ((1 + X) ^ 2) ≠ 0 := RatFunc.algebraMap_ne_zero hq
    have heq : algebraMap K[X] (RatFunc K) ((p2B_xi c).num * (1 + X) ^ 2) =
        algebraMap K[X] (RatFunc K) (C c * X * (p2B_xi c).denom) := by
      have h := RatFunc.num_div_denom (p2B_xi c)
      nth_rewrite 3 [hxi] at h
      rw [div_eq_div_iff hd1 hq2] at h
      rw [map_mul, map_mul, h]
    have heq2 := RatFunc.algebraMap_injective K heq
    have hcop : IsCoprime ((1 + X) ^ 2 : K[X]) (C c * X) := by
      apply IsCoprime.pow_left
      refine ⟨1, -C c⁻¹, ?_⟩
      have h6 : (C c⁻¹ * C c : K[X]) = 1 := by
        rw [← C_mul, inv_mul_cancel₀ hc, C_1]
      linear_combination (-X) * h6
    have hdvd : (1 + X) ^ 2 ∣ (p2B_xi c).denom :=
      hcop.dvd_of_dvd_mul_left ⟨(p2B_xi c).num, by rw [← heq2]; ring⟩
    have h := natDegree_le_of_dvd hdvd hd0
    rwa [hdegq] at h
  rw [RatFunc.finrank_eq_max_natDegree]
  exact le_antisymm (max_le hnum hden) (le_max_of_le_right hden2)

/-- The only automorphisms of `E(t)` over `E(ξ)` are the identity and `σ`. -/
theorem p2B_fixed_gal (c : K) (hc : c ≠ 0) (τ : RatFunc K ≃ₐ[p2B_xiField c] RatFunc K) :
    τ = 1 ∨ τ = p2B_sigmaXi c := by
  have hX : (RatFunc.X : RatFunc K) ≠ 0 := RatFunc.X_ne_zero
  have h1 := p2B_one_add_X_ne_zero K
  have hC : RatFunc.C c ≠ 0 := by
    rwa [Ne, map_eq_zero]
  have hxi0 : p2B_xi c ≠ 0 := by
    rw [p2B_xi, p2B_s]
    exact mul_ne_zero hC (div_ne_zero hX (pow_ne_zero 2 h1))
  have hτxi : τ (p2B_xi c) = p2B_xi c := by
    have h := τ.commutes (IntermediateField.AdjoinSimple.gen K (p2B_xi c))
    simpa using h
  have hτC : τ (RatFunc.C c) = RatFunc.C c := by
    have h := (τ.restrictScalars K).commutes c
    rwa [RatFunc.algebraMap_eq_C] at h
  have hfac : ∀ Y : RatFunc K, p2B_xi c * Y ^ 2 + (2 * p2B_xi c - RatFunc.C c) * Y + p2B_xi c =
      p2B_xi c * (Y - RatFunc.X) * (Y - RatFunc.X⁻¹) := by
    intro Y
    rw [p2B_xi, p2B_s]
    field_simp
    ring
  have hq := congrArg τ (p2B_quadratic c)
  rw [map_add, map_add, map_mul, map_mul, map_sub, map_mul, map_pow, map_ofNat, hτxi, hτC,
    map_zero, hfac, mul_eq_zero, mul_eq_zero] at hq
  rcases hq with (hq | hq) | hq
  · exact absurd hq hxi0
  · left
    have h := p2B_algEquiv_ext (τ.restrictScalars K) AlgEquiv.refl (by
      rw [AlgEquiv.restrictScalars_apply, sub_eq_zero.mp hq]
      rfl)
    ext f
    have h2 : (τ.restrictScalars K) f = (AlgEquiv.refl : RatFunc K ≃ₐ[K] _) f := by
      rw [h]
    exact h2
  · right
    have h := p2B_algEquiv_ext (τ.restrictScalars K) (p2B_sigma K) (by
      rw [AlgEquiv.restrictScalars_apply, sub_eq_zero.mp hq, p2B_sigma_X])
    ext f
    have h2 : (τ.restrictScalars K) f = p2B_sigma K f := by
      rw [h]
    exact h2

/-- `σ` is a non-trivial element of `Gal(E(t)/E(ξ))`. -/
theorem p2B_sigmaXi_ne_one (c : K) : p2B_sigmaXi c ≠ 1 := by
  intro h
  have h1 : p2B_sigmaXi c RatFunc.X = RatFunc.X := by
    rw [h, AlgEquiv.one_apply]
  rw [p2B_sigmaXi_apply] at h1
  exact p2B_sigma_X_ne h1

/-- **`Gal(E(t)/E(ξ)) ≅ C_2`**, generated by `σ`. -/
theorem p2B_fixed_galEquiv (c : K) (hc : c ≠ 0) :
    ∃ e : Multiplicative (ZMod 2) ≃* (RatFunc K ≃ₐ[p2B_xiField c] RatFunc K),
      e (Multiplicative.ofAdd 1) = p2B_sigmaXi c := by
  have hsq : p2B_sigmaXi c ^ 2 = 1 := by
    ext f
    rw [pow_two, AlgEquiv.mul_apply, p2B_sigmaXi_apply, p2B_sigmaXi_apply, p2B_sigma_sigma]
    rfl
  have hmod : ∀ x : ℕ, p2B_sigmaXi c ^ (x % 2) = p2B_sigmaXi c ^ x := fun x ↦ by
    conv_rhs => rw [← Nat.mod_add_div x 2, pow_add, pow_mul, hsq, one_pow, mul_one]
  have hv0 : (0 : ZMod 2).val = 0 := by decide
  have hv1 : (1 : ZMod 2).val = 1 := by decide
  let g : Multiplicative (ZMod 2) → (RatFunc K ≃ₐ[p2B_xiField c] RatFunc K) :=
    fun j ↦ p2B_sigmaXi c ^ (Multiplicative.toAdd j).val
  have hinj : Function.Injective g := by
    intro a b hab
    by_contra hne
    have hval : (Multiplicative.toAdd a).val ≠ (Multiplicative.toAdd b).val := fun h ↦
      hne (Multiplicative.toAdd.injective (ZMod.val_injective 2 h))
    have ha := ZMod.val_lt (Multiplicative.toAdd a)
    have hb := ZMod.val_lt (Multiplicative.toAdd b)
    have hcases : ((Multiplicative.toAdd a).val = 0 ∧ (Multiplicative.toAdd b).val = 1) ∨
        ((Multiplicative.toAdd a).val = 1 ∧ (Multiplicative.toAdd b).val = 0) := by omega
    simp only [g] at hab
    rcases hcases with ⟨h0, h1⟩ | ⟨h1, h0⟩
    · rw [h0, h1, pow_zero, pow_one] at hab
      exact p2B_sigmaXi_ne_one c hab.symm
    · rw [h0, h1, pow_zero, pow_one] at hab
      exact p2B_sigmaXi_ne_one c hab
  have hsurj : Function.Surjective g := by
    intro τ
    rcases p2B_fixed_gal c hc τ with rfl | rfl
    · exact ⟨Multiplicative.ofAdd 0, by simp only [g, toAdd_ofAdd, hv0, pow_zero]⟩
    · exact ⟨Multiplicative.ofAdd 1, by simp only [g, toAdd_ofAdd, hv1, pow_one]⟩
  have hmul : ∀ a b, g (a * b) = g a * g b := by
    intro a b
    simp only [g, toAdd_mul]
    rw [ZMod.val_add, hmod, pow_add]
  refine ⟨MulEquiv.mk' (Equiv.ofBijective g ⟨hinj, hsurj⟩) hmul, ?_⟩
  change p2B_sigmaXi c ^ (1 : ZMod 2).val = p2B_sigmaXi c
  rw [hv1, pow_one]

/-- The extension `E(t)/E(ξ)` is finite (`c = 1 - y ≠ 0`). -/
theorem p2B_fixed_finiteDimensional (c : K) (hc : c ≠ 0) :
    FiniteDimensional (p2B_xiField c) (RatFunc K) := by
  apply Module.finite_of_finrank_pos
  rw [p2B_fixed_finrank c hc]
  norm_num

/-- `E(t)/E(ξ)` is a Galois extension. -/
theorem p2B_fixed_isGalois (c : K) (hc : c ≠ 0) :
    IsGalois (p2B_xiField c) (RatFunc K) := by
  obtain ⟨e, -⟩ := p2B_fixed_galEquiv c hc
  have hfd := p2B_fixed_finiteDimensional c hc
  apply IsGalois.of_card_aut_eq_finrank
  rw [p2B_fixed_finrank c hc, ← Nat.card_congr e.toEquiv]
  exact Nat.card_zmod 2

/-- The elements of `E(t)` fixed by `σ` are those of `E(ξ)` ("every such function can be
written as a rational function of `ξ`"). -/
theorem p2B_sigma_eq_self_iff (c : K) (hc : c ≠ 0) (f : RatFunc K) :
    p2B_sigma K f = f ↔ f ∈ p2B_xiField c := by
  constructor
  · intro h
    have hG := p2B_fixed_isGalois c hc
    have hfd := p2B_fixed_finiteDimensional c hc
    have h1 : f ∈ (⊥ : IntermediateField (p2B_xiField c) (RatFunc K)) := by
      rw [IsGalois.mem_bot_iff_fixed]
      intro τ
      rcases p2B_fixed_gal c hc τ with rfl | rfl
      · rfl
      · exact h
    rw [IntermediateField.mem_bot] at h1
    obtain ⟨x, rfl⟩ := h1
    exact x.2
  · intro h
    exact p2B_fix_adjoin (p2B_sigma K) (p2B_xi c) (p2B_sigma_xi c) f h

/-- **`E(t)^{⟨σ⟩} = E(ξ)`**: the fixed field of the group generated by `σ` is `E(ξ)`
(`c = 1 - y ≠ 0`). -/
theorem p2B_fixed_field (c : K) (hc : c ≠ 0) :
    IntermediateField.fixedField (Subgroup.zpowers (p2B_sigma K)) = p2B_xiField c := by
  ext f
  rw [IntermediateField.mem_fixedField_iff, ← p2B_sigma_eq_self_iff c hc]
  constructor
  · intro h
    exact h _ (Subgroup.mem_zpowers _)
  · intro h g hg
    have hle : Subgroup.zpowers (p2B_sigma K) ≤
        MulAction.stabilizer (RatFunc K ≃ₐ[K] RatFunc K) f := by
      rw [Subgroup.zpowers_le]
      exact h
    exact hle hg

/-! ### The generator `u` (eq:anti) -/

/-- **(eq:anti), second identity.** `u² = 1 - 4ξ/(1 - y)`. -/
theorem p2B_u_sq (c : K) (hc : c ≠ 0) :
    p2B_u K ^ 2 = 1 - 4 * p2B_xi c / RatFunc.C c := by
  have hC : RatFunc.C c ≠ 0 := by
    rwa [Ne, map_eq_zero]
  have h := p2B_one_sub_u_sq K
  have h2 : 4 * p2B_xi c / RatFunc.C c = 4 * p2B_s K := by
    rw [p2B_xi]
    field_simp
  rw [h2, ← h]
  ring

/-- **"`(1 - y) u² = 1 - y - 4ξ`"** (proof of `thm:fixed`). -/
theorem p2B_c_mul_u_sq (c : K) : RatFunc.C c * p2B_u K ^ 2 = RatFunc.C c - 4 * p2B_xi c := by
  have h := p2B_one_sub_u_sq K
  rw [p2B_xi]
  linear_combination (-RatFunc.C c) * h

/-- **"`t = (1 - u)/(1 + u)`"** (proof of `thm:fixed`). -/
theorem p2B_X_eq_u [CharZero K] :
    (RatFunc.X : RatFunc K) = (1 - p2B_u K) / (1 + p2B_u K) := by
  have h1 := p2B_one_add_X_ne_zero K
  have h2 : (2 : RatFunc K) ≠ 0 := two_ne_zero
  have h3 : 1 + p2B_u K = 2 / (1 + RatFunc.X) := by
    rw [p2B_u]
    field_simp
    ring
  have h4 : 1 - p2B_u K = 2 * RatFunc.X / (1 + RatFunc.X) := by
    rw [p2B_u]
    field_simp
    ring
  rw [h3, h4]
  field_simp

/-- **(eq:anti), third identity.** `E(t) = E(ξ)(u)`, `u` being a square root of
`1 - 4ξ/(1 - y) ∈ E(ξ)` (`p2B_u_sq`). -/
theorem p2B_adjoin_u [CharZero K] (c : K) :
    IntermediateField.adjoin (p2B_xiField c) {p2B_u K} = ⊤ := by
  have hu := IntermediateField.mem_adjoin_simple_self (p2B_xiField c) (p2B_u K)
  have hX : (RatFunc.X : RatFunc K) ∈ IntermediateField.adjoin (p2B_xiField c) {p2B_u K} := by
    have h : (RatFunc.X : RatFunc K) = (1 - p2B_u K) / (1 + p2B_u K) := p2B_X_eq_u
    rw [h]
    exact div_mem (sub_mem (one_mem _) hu) (add_mem (one_mem _) hu)
  rw [eq_top_iff, ← RatFunc.IntermediateField.adjoin_X (p2B_xiField c),
    IntermediateField.adjoin_simple_le_iff]
  exact hX

/-- `u² ∈ E(ξ)` ("both `u²` and `w` are in the fixed field by (eq:anti)"). -/
theorem p2B_u_sq_mem (c : K) (hc : c ≠ 0) : p2B_u K ^ 2 ∈ p2B_xiField c := by
  have hC : RatFunc.C c ∈ p2B_xiField c := by
    rw [← RatFunc.algebraMap_eq_C]
    exact (p2B_xiField c).algebraMap_mem c
  have h4 : (4 : RatFunc K) ∈ p2B_xiField c := by
    have h := natCast_mem (p2B_xiField c) 4
    rwa [Nat.cast_ofNat] at h
  rw [p2B_u_sq c hc]
  exact sub_mem (one_mem _)
    (div_mem (mul_mem h4 (IntermediateField.mem_adjoin_simple_self K _)) hC)

/-- `w = 1 - u² ∈ E(ξ)`. -/
theorem p2B_w_mem (c : K) (hc : c ≠ 0) : 1 - p2B_u K ^ 2 ∈ p2B_xiField c := by
  exact sub_mem (one_mem _) (p2B_u_sq_mem c hc)

/-! ### The Picard–Vessiot structure (eq:magnetic-pv) -/

/-- **(eq:magnetic-pv).** `∂_ξ u = -2/(1 - y - 4ξ) · u`. -/
theorem p2B_dxi_u (c : K) :
    p2B_dxi c (p2B_u K) = -2 / (RatFunc.C c - 4 * p2B_xi c) * p2B_u K := by
  have h1 := p2B_one_add_X_ne_zero K
  have h2 := p2B_one_sub_X_ne_zero K
  rw [p2B_dxi_apply, p2B_deriv_u, ← p2B_c_mul_u_sq, p2B_u]
  by_cases hc : c = 0
  · simp [hc]
  · have hC : RatFunc.C c ≠ 0 := by
      rwa [Ne, map_eq_zero]
    field_simp

/-- **"Differentiating the latter identity at fixed `y` gives `2(1 - y) u ∂_ξ u = -4`."** -/
theorem p2B_dxi_u_mul (c : K) (hc : c ≠ 0) :
    2 * RatFunc.C c * p2B_u K * p2B_dxi c (p2B_u K) = -4 := by
  have h1 := p2B_one_add_X_ne_zero K
  have h2 := p2B_one_sub_X_ne_zero K
  have hC : RatFunc.C c ≠ 0 := by
    rwa [Ne, map_eq_zero]
  rw [p2B_dxi_u, ← p2B_c_mul_u_sq, p2B_u]
  field_simp
  norm_num

/-- `E(ξ)` is stable under `∂_ξ`. -/
theorem p2B_dxi_mem_xiField (c : K) (a : RatFunc K) (ha : a ∈ p2B_xiField c) :
    p2B_dxi c a ∈ p2B_xiField c := by
  rw [p2B_dxi_apply]
  refine p2B_deriv_mem_adjoin _ (p2B_xi c) ?_ a ha
  by_cases hc : c = 0
  · simp [hc]
  · rw [← p2B_dxi_apply, p2B_dxi_xi c hc]
    exact one_mem _

/-- **"Its field of constants is `E`"**: the constants of `∂_ξ` in `E(t)` are exactly `E`
(characteristic zero, `c = 1 - y ≠ 0`). -/
theorem p2B_constants_dxi [CharZero K] (c : K) (hc : c ≠ 0) :
    p2PV_constants (fun _ : Unit ↦ p2B_dxi c) = (algebraMap K (RatFunc K)).fieldRange := by
  have h1 := p2B_one_add_X_ne_zero K
  have h2 := p2B_one_sub_X_ne_zero K
  have hC : RatFunc.C c ≠ 0 := by
    rwa [Ne, map_eq_zero]
  exact p2B_constants_of_apply (p2B_dxi c) _
    (div_ne_zero (pow_ne_zero 3 h1) (mul_ne_zero hC h2)) (fun f ↦ p2B_dxi_apply c f)

/-- **`E(t)` is a Picard–Vessiot extension of `E(ξ)` for the equation (eq:magnetic-pv)**
`∂_ξ u = -2/(1 - y - 4ξ) · u`, in the sense of `P2PVDefs.lean`: `E(ξ)` is stable under `∂_ξ`,
the solution `u` is non-zero and generates `E(t)` over `E(ξ)`, and there are no new
constants. -/
theorem p2B_fixed_isPicardVessiot [CharZero K] (c : K) (hc : c ≠ 0) :
    p2PV_IsPicardVessiot (p2B_xiField c) (fun _ : Unit ↦ p2B_dxi c)
      (fun _ : Unit ↦ Matrix.of fun _ _ : Unit ↦ p2B_pvCoeff c) := by
  have h1 := p2B_one_add_X_ne_zero K
  have h2 := p2B_one_sub_X_ne_zero K
  have hC : RatFunc.C c ≠ 0 := by
    rwa [Ne, map_eq_zero]
  have hu : p2B_u K ≠ 0 := by
    rw [p2B_u]
    exact div_ne_zero h2 h1
  refine ⟨fun _ a ↦ ⟨⟨_, p2B_dxi_mem_xiField c a a.2⟩, rfl⟩,
    ⟨Matrix.of fun _ _ ↦ p2B_u K, ?_, ?_, ?_⟩, ?_⟩
  · rw [Matrix.det_unique, Matrix.of_apply, isUnit_iff_ne_zero]
    exact hu
  · intro i
    ext a b
    rw [Matrix.map_apply, Matrix.mul_apply, Fintype.sum_unique, Matrix.map_apply,
      Matrix.of_apply, Matrix.of_apply, p2B_dxi_u]
    congr 1
  · have h : (Set.range fun p : Unit × Unit ↦
        (Matrix.of fun _ _ : Unit ↦ p2B_u K) p.1 p.2) = {p2B_u K} := by
      simp only [Matrix.of_apply, Set.range_const]
    rw [h]
    exact p2B_adjoin_u c
  · intro x hx
    have h3 := hx ()
    rw [p2B_dxi_apply] at h3
    obtain ⟨a, ha⟩ := p2B_deriv_eq_zero x ((mul_eq_zero.mp h3).resolve_left
      (div_ne_zero (pow_ne_zero 3 h1) (mul_ne_zero hC h2)))
    exact ⟨algebraMap K _ a, by rw [ha, ← RatFunc.algebraMap_eq_C]; rfl⟩

/-- **"Both field automorphisms commute with `∂_ξ`"**: the differential Galois group is the
whole Galois group. -/
theorem p2B_fixed_dGal_eq_top (c : K) (hc : c ≠ 0) :
    p2PV_dGal (p2B_xiField c) (fun _ : Unit ↦ p2B_dxi c) = ⊤ := by
  rw [eq_top_iff]
  intro τ _
  rw [p2PV_mem_dGal]
  intro i x
  rcases p2B_fixed_gal c hc τ with rfl | rfl
  · rfl
  · exact (p2B_sigma_dxi c x).symm

/-- **"Its differential Galois group is generated by `σ`."** -/
theorem p2B_fixed_dGal (c : K) (hc : c ≠ 0) :
    p2PV_dGal (p2B_xiField c) (fun _ : Unit ↦ p2B_dxi c) =
      Subgroup.zpowers (p2B_sigmaXi c) := by
  rw [p2B_fixed_dGal_eq_top c hc, eq_comm, eq_top_iff]
  intro τ _
  rcases p2B_fixed_gal c hc τ with rfl | rfl
  · exact one_mem _
  · exact Subgroup.mem_zpowers _

/-! ### The invariant ratio (eq:invariant-ratio) -/

/-- For a reciprocal polynomial `P` of degree at most `N`, the ratio `P/(1 + t)^N` is invariant
under `t ↦ t⁻¹`. -/
theorem p2B_ratio_sigma (P : K[X]) (N : ℕ) (hdeg : P.natDegree ≤ N) (hrefl : P.reflect N = P) :
    p2B_sigma K (algebraMap K[X] (RatFunc K) P / (1 + RatFunc.X) ^ N) =
      algebraMap K[X] (RatFunc K) P / (1 + RatFunc.X) ^ N := by
  have hX : (RatFunc.X : RatFunc K) ≠ 0 := RatFunc.X_ne_zero
  have h1 := p2B_one_add_X_ne_zero K
  have h3 : (1 + (RatFunc.X : RatFunc K)⁻¹) = (1 + RatFunc.X) / RatFunc.X := by
    field_simp
    ring
  have h := p2B_sigma_algebraMap P N hdeg
  rw [hrefl] at h
  have h4 : p2B_sigma K (algebraMap K[X] (RatFunc K) P) =
      algebraMap K[X] (RatFunc K) P / RatFunc.X ^ N := eq_div_of_mul_eq (pow_ne_zero N hX) h
  rw [map_div₀, map_pow, map_add, map_one, p2B_sigma_X, h3, div_pow, h4]
  field_simp

/-- For a reciprocal polynomial `P` of degree at most `N`, the ratio `P/(1 + t)^N` lies in
`K(ξ)`. -/
theorem p2B_ratio_mem (c : K) (hc : c ≠ 0) (P : K[X]) (N : ℕ) (hdeg : P.natDegree ≤ N)
    (hrefl : P.reflect N = P) :
    algebraMap K[X] (RatFunc K) P / (1 + RatFunc.X) ^ N ∈ p2B_xiField c := by
  exact (p2B_sigma_eq_self_iff c hc _).mp (p2B_ratio_sigma P N hdeg hrefl)

/-! ### The eigenspaces of `σ` (eq:magnetic-eigenspaces) -/

/-- **"If `σ(f) = -f`, then `σ(f/u) = f/u`, so `f/u` belongs to the fixed field"**: the
elements of `E(t)` that change sign under `σ` are those of `u E(ξ)`. -/
theorem p2B_sigma_eq_neg_iff (c : K) (hc : c ≠ 0) (f : RatFunc K) :
    p2B_sigma K f = -f ↔ ∃ b ∈ p2B_xiField c, f = p2B_u K * b := by
  have hu : p2B_u K ≠ 0 := by
    rw [p2B_u]
    exact div_ne_zero (p2B_one_sub_X_ne_zero K) (p2B_one_add_X_ne_zero K)
  constructor
  · intro h
    refine ⟨f / p2B_u K, ?_, by field_simp⟩
    rw [← p2B_sigma_eq_self_iff c hc, map_div₀, h, p2B_sigma_u, neg_div_neg_eq]
  · rintro ⟨b, hb, rfl⟩
    rw [map_mul, p2B_sigma_u, (p2B_sigma_eq_self_iff c hc b).mpr hb, neg_mul]

/-- **(eq:magnetic-eigenspaces).** `E(t) = E(ξ) ⊕ u E(ξ)`: every element of `E(t)` is `a + u b`
with unique `a, b ∈ E(ξ)`. -/
theorem p2B_eigen_decomp [CharZero K] (c : K) (hc : c ≠ 0) (f : RatFunc K) :
    ∃! p : p2B_xiField c × p2B_xiField c,
      f = (p.1 : RatFunc K) + p2B_u K * (p.2 : RatFunc K) := by
  have hu : p2B_u K ≠ 0 := by
    rw [p2B_u]
    exact div_ne_zero (p2B_one_sub_X_ne_zero K) (p2B_one_add_X_ne_zero K)
  have h2 : (2 : RatFunc K) ≠ 0 := two_ne_zero
  have ha : (f + p2B_sigma K f) / 2 ∈ p2B_xiField c := by
    rw [← p2B_sigma_eq_self_iff c hc, map_div₀, map_add, p2B_sigma_sigma, map_ofNat, add_comm]
  have hb : (f - p2B_sigma K f) / (2 * p2B_u K) ∈ p2B_xiField c := by
    rw [← p2B_sigma_eq_self_iff c hc, map_div₀, map_sub, p2B_sigma_sigma, map_mul, map_ofNat,
      p2B_sigma_u]
    field_simp
    ring
  refine ⟨(⟨_, ha⟩, ⟨_, hb⟩), ?_, ?_⟩
  · change f = (f + p2B_sigma K f) / 2 + p2B_u K * ((f - p2B_sigma K f) / (2 * p2B_u K))
    field_simp
    ring
  · rintro ⟨⟨a, ha'⟩, ⟨b, hb'⟩⟩ h
    change f = a + p2B_u K * b at h
    have hσf : p2B_sigma K f = a - p2B_u K * b := by
      rw [h, map_add, map_mul, p2B_sigma_u, (p2B_sigma_eq_self_iff c hc a).mpr ha',
        (p2B_sigma_eq_self_iff c hc b).mpr hb']
      ring
    refine Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)
    · change a = (f + p2B_sigma K f) / 2
      rw [hσf, h]
      field_simp
      ring
    · change b = (f - p2B_sigma K f) / (2 * p2B_u K)
      rw [hσf, h]
      field_simp
      ring

end field

/-! ### The paper's case `E = ℚ(y)`, `c = 1 - y` -/

/-- `1 - y ≠ 0` in `E = ℚ(y)`. -/
theorem p2B_yc_ne_zero : p2B_yc ≠ 0 := by
  rw [p2B_yc]
  exact p2B_one_sub_X_ne_zero ℚ

/-- **Theorem `thm:fixed` (magnetic fixed field).** With `E = ℚ(y)`, `σ : t ↦ t⁻¹`,
`ξ = (1 - y) t/(1 + t)²`, `u = (1 - t)/(1 + t)` and the derivation `∂_ξ` of
(eq:magnetic-derivation):
`E(t)^{⟨σ⟩} = E(ξ)`, `[E(t) : E(ξ)] = 2`, `Gal(E(t)/E(ξ)) ≅ C_2` (eq:fixed);
`σ(u) = -u`, `u² = 1 - 4ξ/(1 - y)`, `E(t) = E(ξ)(u)` (eq:anti);
`E(t)` is a Picard–Vessiot extension of `E(ξ)` for `∂_ξ u = -2/(1 - y - 4ξ) · u`
(eq:magnetic-pv); its field of constants is `E` and its differential Galois group is generated
by `σ`. -/
theorem p2B_fixed_paper :
    IntermediateField.fixedField (Subgroup.zpowers (p2B_sigma (RatFunc ℚ))) =
        p2B_xiField p2B_yc ∧
      Module.finrank (p2B_xiField p2B_yc) (RatFunc (RatFunc ℚ)) = 2 ∧
      (∃ e : Multiplicative (ZMod 2) ≃*
          (RatFunc (RatFunc ℚ) ≃ₐ[p2B_xiField p2B_yc] RatFunc (RatFunc ℚ)),
        e (Multiplicative.ofAdd 1) = p2B_sigmaXi p2B_yc) ∧
      p2B_sigma (RatFunc ℚ) (p2B_u (RatFunc ℚ)) = -p2B_u (RatFunc ℚ) ∧
      p2B_u (RatFunc ℚ) ^ 2 = 1 - 4 * p2B_xi p2B_yc / RatFunc.C p2B_yc ∧
      IntermediateField.adjoin (p2B_xiField p2B_yc) {p2B_u (RatFunc ℚ)} = ⊤ ∧
      p2PV_IsPicardVessiot (p2B_xiField p2B_yc) (fun _ : Unit ↦ p2B_dxi p2B_yc)
        (fun _ : Unit ↦ Matrix.of fun _ _ : Unit ↦ p2B_pvCoeff p2B_yc) ∧
      p2PV_constants (fun _ : Unit ↦ p2B_dxi p2B_yc) =
        (algebraMap (RatFunc ℚ) (RatFunc (RatFunc ℚ))).fieldRange ∧
      p2PV_dGal (p2B_xiField p2B_yc) (fun _ : Unit ↦ p2B_dxi p2B_yc) =
        Subgroup.zpowers (p2B_sigmaXi p2B_yc) := by
  have hc := p2B_yc_ne_zero
  exact ⟨p2B_fixed_field _ hc, p2B_fixed_finrank _ hc, p2B_fixed_galEquiv _ hc, p2B_sigma_u _,
    p2B_u_sq _ hc, p2B_adjoin_u _, p2B_fixed_isPicardVessiot _ hc, p2B_constants_dxi _ hc,
    p2B_fixed_dGal _ hc⟩

/-- **Last sentence of the proof of `thm:fixed`.** "These are the only possibilities even after
extension of the constants to `Ē`": over an algebraic closure `Ē` of `E = ℚ(y)`, the
automorphisms of `Ē(t)` over `Ē(ξ)` are the identity and `σ`, they are distinct, they commute
with `∂_ξ`, and `σ` multiplies the solution `u` by `-1`. -/
theorem p2B_fixed_closure :
    (∀ τ : RatFunc (AlgebraicClosure (RatFunc ℚ)) ≃ₐ[p2B_xiField
          (algebraMap (RatFunc ℚ) (AlgebraicClosure (RatFunc ℚ)) p2B_yc)]
        RatFunc (AlgebraicClosure (RatFunc ℚ)),
        τ = 1 ∨ τ = p2B_sigmaXi (algebraMap (RatFunc ℚ) (AlgebraicClosure (RatFunc ℚ)) p2B_yc)) ∧
      p2B_sigmaXi (algebraMap (RatFunc ℚ) (AlgebraicClosure (RatFunc ℚ)) p2B_yc) ≠ 1 ∧
      p2PV_dGal (p2B_xiField (algebraMap (RatFunc ℚ) (AlgebraicClosure (RatFunc ℚ)) p2B_yc))
        (fun _ : Unit ↦ p2B_dxi (algebraMap (RatFunc ℚ) (AlgebraicClosure (RatFunc ℚ)) p2B_yc)) =
          ⊤ ∧
      p2B_sigma (AlgebraicClosure (RatFunc ℚ)) (p2B_u (AlgebraicClosure (RatFunc ℚ))) =
        -p2B_u (AlgebraicClosure (RatFunc ℚ)) := by
  have hc : algebraMap (RatFunc ℚ) (AlgebraicClosure (RatFunc ℚ)) p2B_yc ≠ 0 :=
    (map_ne_zero (algebraMap (RatFunc ℚ) (AlgebraicClosure (RatFunc ℚ)))).mpr p2B_yc_ne_zero
  exact ⟨fun τ ↦ p2B_fixed_gal _ hc τ, p2B_sigmaXi_ne_one _, p2B_fixed_dGal_eq_top _ hc,
    p2B_sigma_u _⟩

/-- **(eq:invariant-ratio), second clause.** `σ(R_V) = R_V` for `R_V = Q_V(t, y)/(1 + t)^V`. -/
theorem p2B_RV_sigma (L : ℕ) [NeZero L] : p2B_sigma (RatFunc ℚ) (p2B_RV L) = p2B_RV L := by
  have hdeg : (p2B_QV L).natDegree ≤ L ^ 3 := by
    rw [p2B_QV]
    exact natDegree_map_le.trans (exAH_Q_natDegree L).le
  have hrefl : (p2B_QV L).reflect (L ^ 3) = p2B_QV L := by
    rw [p2B_QV, reflect_map, exAH_Q_reflect]
  exact p2B_ratio_sigma (p2B_QV L) (L ^ 3) hdeg hrefl

/-- **(eq:invariant-ratio), third clause.** `R_V ∈ E(ξ)`, `ξ = (1 - y) t/(1 + t)²`. -/
theorem p2B_RV_mem (L : ℕ) [NeZero L] : p2B_RV L ∈ p2B_xiField p2B_yc := by
  exact (p2B_sigma_eq_self_iff p2B_yc p2B_yc_ne_zero _).mp (p2B_RV_sigma L)

end Ising3D
