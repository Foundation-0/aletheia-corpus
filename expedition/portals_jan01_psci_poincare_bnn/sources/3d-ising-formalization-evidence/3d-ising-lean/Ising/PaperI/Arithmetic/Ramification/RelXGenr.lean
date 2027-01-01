import Ising.PaperI.Arithmetic.Ramification.RelXSubst

/-!
# A generator of `L_d/K_d` with constant derivative

`s = 1/(1+y)` generates `L_d = K_d(y)` over `K_d` and satisfies `s⁴ + w s + w = 0`, `w = 1/x`
(because `x = y(1+y)³`, in characteristic two). The polynomial `p = T⁴ + wT + w` has
coefficients in `B_∞(K_d)`, and `p' = w` is constant, so the different of `L_d/K_d` at infinity
divides `(w)` (`combRD_rel_diffExp_le`), of valuation `e(L_d|∞) = 4d`.
-/

set_option autoImplicit false

namespace Ising3D

noncomputable section

local notation "Ω" => LaurentSeries (ZMod 2)
local notation "𝔽" => RatFunc (ZMod 2)

open IsDedekindDomain Polynomial

variable (n : ℕ)

/-- `1/(1+y) ∈ L_d`. -/
theorem combRD_rel_s_mem : (1 + combRD_yx)⁻¹ ∈ combRD_Ldx n :=
  inv_mem (add_mem (one_mem _) (IntermediateField.subset_adjoin _ _ (Set.mem_insert _ _)))

/-- The generator `s = 1/(1+y)` of `L_d/K_d`. -/
def combRD_rel_s : ↥(IntermediateField.extendScalars (combRD_Kx_le_Ldx n)) :=
  ⟨(1 + combRD_yx)⁻¹, (IntermediateField.mem_extendScalars _).mpr (combRD_rel_s_mem n)⟩

/-- The constant `w = 1/x` as an element of `B_∞(K_d)`. -/
def combRD_rel_c : ↥(combRD_Binf ↥(thetaTowerField combI2_q0 n)) :=
  algebraMap ↥combRD_Oinf ↥(combRD_Binf ↥(thetaTowerField combI2_q0 n)) combRD_relBase_w

/-- The polynomial `p = T⁴ + wT + w` over `B_∞(K_d)`. -/
def combRD_rel_p : Polynomial ↥(combRD_Binf ↥(thetaTowerField combI2_q0 n)) :=
  X ^ 4 + C (combRD_rel_c n) * X + C (combRD_rel_c n)

/-- `w ≠ 0`. -/
theorem combRD_rel_c_ne_zero : combRD_rel_c n ≠ 0 := by
  intro h
  have h1 := congrArg (fun b : ↥(combRD_Binf ↥(thetaTowerField combI2_q0 n)) ↦
    ((b : ↥(thetaTowerField combI2_q0 n)) : Ω)) h
  simp only [combRD_rel_c, combRD_relBase_coe_w, ZeroMemClass.coe_zero] at h1
  exact inv_ne_zero RatFunc.X_ne_zero ((algebraMap 𝔽 Ω).injective (h1.trans (map_zero _).symm))

/-- `p` is monic. -/
theorem combRD_rel_p_monic : (combRD_rel_p n).Monic := by
  unfold combRD_rel_p
  monicity!

/-- `p` has degree `4`. -/
theorem combRD_rel_p_natDegree : (combRD_rel_p n).natDegree = 4 := by
  unfold combRD_rel_p
  compute_degree!

/-- `p' = w` (characteristic two). -/
theorem combRD_rel_p_derivative : derivative (combRD_rel_p n) = C (combRD_rel_c n) := by
  have h2 : (2 : ↥(combRD_Binf ↥(thetaTowerField combI2_q0 n))) = 0 := by
    apply Subtype.ext
    exact combRD_relBase_two_eq_zero ↥(thetaTowerField combI2_q0 n)
  have h4 : ((4 : ℕ) : ↥(combRD_Binf ↥(thetaTowerField combI2_q0 n))) = 0 := by
    rw [show ((4 : ℕ) : ↥(combRD_Binf ↥(thetaTowerField combI2_q0 n))) = 2 * 2 by norm_num, h2,
      zero_mul]
  simp only [combRD_rel_p, derivative_add, derivative_X_pow, derivative_C_mul_X, derivative_C,
    h4, map_zero, zero_mul, zero_add, add_zero]

/-- `s⁴ + w s + w = 0`. -/
theorem combRD_rel_aeval_p : aeval (combRD_rel_s n) (combRD_rel_p n) = 0 := by
  obtain ⟨hy0, hy1⟩ := combRD_relBase_yx_ne_zero
  have h2 : (2 : Ω) = 0 := combRD_relBase_two_eq_zero Ω
  have hx := combRD_yx_spec
  rw [aeval_def, combRD_rel_p, eval₂_add, eval₂_add, eval₂_mul, eval₂_X_pow, eval₂_C, eval₂_X]
  apply Subtype.ext
  show ((1 + combRD_yx)⁻¹) ^ 4 + algebraMap 𝔽 Ω RatFunc.X⁻¹ * (1 + combRD_yx)⁻¹ +
    algebraMap 𝔽 Ω RatFunc.X⁻¹ = 0
  rw [map_inv₀, ← hx]
  field_simp
  linear_combination (1 + combRD_yx) * h2

/-- **`L_d = K_d(s)`**: `y = 1/s - 1`. -/
theorem combRD_rel_s_gen :
    IntermediateField.adjoin ↥(thetaTowerField combI2_q0 n) {combRD_rel_s n} = ⊤ := by
  let M : IntermediateField ↥(thetaTowerField combI2_q0 n) Ω :=
    (IntermediateField.adjoin ↥(thetaTowerField combI2_q0 n) {combRD_rel_s n}).map
      (IntermediateField.extendScalars (combRD_Kx_le_Ldx n)).val
  have hsM : (1 + combRD_yx)⁻¹ ∈ M :=
    (IntermediateField.mem_map _).mpr ⟨_, IntermediateField.mem_adjoin_simple_self _ _, rfl⟩
  have hKM : ∀ u ∈ thetaTowerField combI2_q0 n, u ∈ M := fun u hu ↦
    M.algebraMap_mem (⟨u, hu⟩ : ↥(thetaTowerField combI2_q0 n))
  have hLM : ∀ t ∈ combRD_Ldx n, RingHom.id Ω t ∈ M.restrictScalars 𝔽 := by
    intro t ht
    refine combRD_rel_map_adjoin (RingHom.id Ω) (M.restrictScalars 𝔽) (fun r ↦ ?_)
      (fun s hs ↦ ?_) ht
    · exact hKM _ (IntermediateField.algebraMap_mem _ r)
    · rcases hs with rfl | hs
      · have hy : combRD_yx = ((1 + combRD_yx)⁻¹)⁻¹ - 1 := by
          rw [inv_inv, add_sub_cancel_left]
        rw [RingHom.id_apply, IntermediateField.mem_restrictScalars, hy]
        exact sub_mem (inv_mem hsM) (one_mem _)
      · exact hKM _ (IntermediateField.subset_adjoin _ _ hs)
  rw [eq_top_iff]
  intro z _
  obtain ⟨a, ha, haz⟩ := (IntermediateField.mem_map _).mp (hLM z.1 z.2)
  rwa [show a = z from Subtype.ext haz] at ha

end

end Ising3D
