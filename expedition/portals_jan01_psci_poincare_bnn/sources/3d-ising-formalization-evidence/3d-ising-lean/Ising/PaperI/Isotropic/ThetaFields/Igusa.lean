import Ising.PaperI.Isotropic.ThetaFields.Deg

/-!
# The theta tower over `𝔽₂(x)`: Igusa's Kummer tower in the coordinate `x`

Appendix D.3 of the combined manuscript over `F₂(x)` itself. The theta element
`X_{n+2} = q E(q^{4d})⁶ (B_{M,2d-1}/B_{M,1})²` at `q = q₀(x)` (`combR_thetaX_igusaX`) is mapped by
the substitution `Ψ : x ↦ β(z)` to the library's `combI_igusaX n` (at `q = s(z)`), so the identities
proved there in `z` hold in `x` by injectivity of `Ψ`: `X_2 = x`, `X_{n+2} ≠ 0`, the Kummer
recurrence `X_{n+3}² + X_{n+2} X_{n+3} + x^{2^{n+2}} = 0` and
`X_{m+3}^{2^m} = x^{2·4^m} b_{m+2}/(b_{m+2} + b_{m+1})`. Hence `X_{n+2} ∈ K_d` (square roots) and
`F₂(x)(X_{n+2}) = K_d` (`combR_thetaX_igusaX_field`), and Igusa's curve `Y² + XY = X³ + x` has a
compatible chain of points `P_m` of exact order `2^m` with Kummer coordinates
`X(P_m)^{2^m} = X_m` (`combR_thetaX_igusa_identification`).
-/

open PowerSeries

namespace Ising3D

local notation "Ω" => LaurentSeries (ZMod 2)
local notation "𝔽" => RatFunc (ZMod 2)

/-- The theta element `X_{n+2}` at `q = q₀(x)`. -/
noncomputable def combR_thetaX_igusaX (n : ℕ) : Ω :=
  ((modTwoComp (combI_igusaXq n) combI2_q0 : (ZMod 2)⟦X⟧) : Ω)

/-- `Ψ(X_{n+2}(q₀)) = X_{n+2}(s)`. -/
theorem combR_thetaX_igusaX_Psi (n : ℕ) :
    combR_thetaX_Psi (combR_thetaX_igusaX n) = combI_igusaX n := by
  rw [combR_thetaX_igusaX, combR_thetaX_Psi_coe,
    artTowerC4_comp_assoc _ _ _ combI2_q0_spec.1 combR_thetaX_beta_cc, combR_thetaX_q0_beta]
  rfl

/-- `Ψ(b_i) = b_i` for the Artin–Schreier generators `b_{i+1} = u_{i,1}`. -/
theorem combR_thetaX_Psi_seq (i : ℕ) :
    combR_thetaX_Psi (artTowerC4I_seq combI2_q0 1 i) = thetaTowerGen i := by
  rcases i with _ | i
  · show combR_thetaX_Psi 0 = thetaTowerGen 0
    rw [map_zero]
    rfl
  · show combR_thetaX_Psi (thetaTowerU combI2_q0 i 1) = thetaTowerGen (i + 1)
    rw [combR_thetaX_Psi_U, thetaTowerField_gen_succ]

/-- `X_2 = x`. -/
theorem combR_thetaX_igusaX_zero : combR_thetaX_igusaX 0 = combI2_x := by
  apply combR_thetaX_Psi_injective
  rw [combR_thetaX_igusaX_Psi, combI_igusaX_zero, combR_thetaX_Psi_x]

/-- `X_{n+2} ≠ 0`. -/
theorem combR_thetaX_igusaX_ne_zero (n : ℕ) : combR_thetaX_igusaX n ≠ 0 := fun h ↦
  combI_igusaX_ne_zero n (by rw [← combR_thetaX_igusaX_Psi, h, map_zero])

/-- **The Kummer recurrence** `X_{n+3}² + X_{n+2} X_{n+3} + x^{2^{n+2}} = 0`. -/
theorem combR_thetaX_igusaX_rec (n : ℕ) :
    combR_thetaX_igusaX (n + 1) ^ 2 + combR_thetaX_igusaX n * combR_thetaX_igusaX (n + 1) +
      combI2_x ^ (2 ^ (n + 2)) = 0 := by
  apply combR_thetaX_Psi_injective
  rw [map_zero, map_add, map_add, map_mul, map_pow, map_pow, combR_thetaX_igusaX_Psi,
    combR_thetaX_igusaX_Psi, combR_thetaX_Psi_x]
  exact combI_igusaX_rec n

/-- `X_{m+3}^{2^m} = x^{2·4^m} b_{m+2}/(b_{m+2} + b_{m+1})`. -/
theorem combR_thetaX_igusaX_pow_gen (m : ℕ) :
    combR_thetaX_igusaX (m + 1) ^ (2 ^ m) = combI2_x ^ (2 * 4 ^ m) *
      (artTowerC4I_seq combI2_q0 1 (m + 2) /
        (artTowerC4I_seq combI2_q0 1 (m + 2) + artTowerC4I_seq combI2_q0 1 (m + 1))) := by
  apply combR_thetaX_Psi_injective
  rw [map_pow, combR_thetaX_igusaX_Psi, combI_igusaX_pow_gen, map_mul, map_pow, combR_thetaX_Psi_x,
    map_div₀, map_add, combR_thetaX_Psi_seq, combR_thetaX_Psi_seq]

/-- `b_{m+2} + b_{m+1} ≠ 0`. -/
theorem combR_thetaX_seq_add_ne_zero (m : ℕ) :
    artTowerC4I_seq combI2_q0 1 (m + 2) + artTowerC4I_seq combI2_q0 1 (m + 1) ≠ 0 := fun h ↦
  combI_gen_add_ne_zero (m + 1) (by
    rw [← combR_thetaX_Psi_seq, ← combR_thetaX_Psi_seq, ← map_add, h, map_zero])

/-- `X_{n+2} ∈ K_{2ⁿ}`. -/
theorem combR_thetaX_igusaX_mem (n : ℕ) :
    combR_thetaX_igusaX n ∈ thetaTowerField combI2_q0 n := by
  rcases n with _ | m
  · rw [combR_thetaX_igusaX_zero]
    exact combI2_x_mem 0
  · refine combI_pow_two_pow_mem m ?_
    rw [combR_thetaX_igusaX_pow_gen]
    exact mul_mem (pow_mem (combI2_x_mem _) _) (div_mem (combR_thetaX_seq_mem le_rfl)
      (add_mem (combR_thetaX_seq_mem le_rfl) (combR_thetaX_seq_mem (by omega))))

/-- **`F₂(x)(X_{n+2}) = K_{2ⁿ}`.** -/
theorem combR_thetaX_igusaX_field (n : ℕ) :
    IntermediateField.adjoin 𝔽 {combR_thetaX_igusaX n} = thetaTowerField combI2_q0 n := by
  have hchar := modTwo_laurent_charP
  have h2 : (2 : Ω) = 0 := CharTwo.two_eq_zero
  have hxF : ∀ F : IntermediateField 𝔽 Ω, combI2_x ∈ F := fun F ↦ by
    rw [combI2_x_eq_aux]
    exact IntermediateField.algebraMap_mem _ _
  induction n with
  | zero =>
    have hL0 : thetaTowerField combI2_q0 0 = ⊥ :=
      IntermediateField.finrank_eq_one_iff.mp (by rw [combR_thetaX_finrank]; rfl)
    rw [combR_thetaX_igusaX_zero, hL0, IntermediateField.adjoin_simple_eq_bot_iff]
    exact hxF ⊥
  | succ n ih =>
    refine le_antisymm (IntermediateField.adjoin_simple_le_iff.mpr
      (combR_thetaX_igusaX_mem (n + 1))) fun x hx ↦ ?_
    set a := combR_thetaX_igusaX (n + 1) with ha_def
    set F' := IntermediateField.adjoin 𝔽 {a} with hF'
    have haF : a ∈ F' := IntermediateField.mem_adjoin_simple_self 𝔽 a
    have hBF : combI2_x ∈ F' := hxF F'
    have ha0 : a ≠ 0 := combR_thetaX_igusaX_ne_zero (n + 1)
    have hbF : combR_thetaX_igusaX n ∈ F' := by
      have hr := combR_thetaX_igusaX_rec n
      have e : combR_thetaX_igusaX n = (a ^ 2 + combI2_x ^ (2 ^ (n + 2))) / a := by
        rw [eq_div_iff ha0]
        linear_combination hr - (a ^ 2 + combI2_x ^ (2 ^ (n + 2))) * h2
      rw [e]
      exact div_mem (add_mem (pow_mem haF 2) (pow_mem hBF _)) haF
    have hLn : thetaTowerField combI2_q0 n ≤ F' :=
      ih ▸ IntermediateField.adjoin_simple_le_iff.mpr hbF
    have hg2 := combR_thetaX_seq_ne (n + 1)
    have hg1 := combR_thetaX_seq_ne n
    have hS := combR_thetaX_seq_add_ne_zero n
    have hp := combR_thetaX_igusaX_pow_gen n
    rw [← ha_def] at hp
    set g₂ := artTowerC4I_seq combI2_q0 1 (n + 2)
    set g₁ := artTowerC4I_seq combI2_q0 1 (n + 1)
    have hG : g₂ / (g₂ + g₁) ∈ F' := by
      have hB := pow_ne_zero (2 * 4 ^ n) combI2_x_ne_zero
      have e : g₂ / (g₂ + g₁) = a ^ (2 ^ n) / combI2_x ^ (2 * 4 ^ n) := by
        rw [hp]
        field_simp
      rw [e]
      exact div_mem (pow_mem haF _) (pow_mem hBF _)
    have hw : combR_thetaX_w n ∈ F' := by
      have e : combR_thetaX_w n = (g₂ / (g₂ + g₁)) / (1 + g₂ / (g₂ + g₁)) := by
        show g₂ / g₁ = _
        have h1 : 1 + g₂ / (g₂ + g₁) = g₁ / (g₂ + g₁) := by
          field_simp
          linear_combination g₂ * h2
        rw [h1]
        field_simp
      rw [e]
      exact div_mem hG (add_mem (one_mem _) hG)
    obtain ⟨α, hα, β', hβ', rfl⟩ := combR_thetaX_repr n hx
    exact add_mem (hLn hα) (mul_mem (hLn hβ') hw)

local notation "Ω̄" => AlgebraicClosure (LaurentSeries (ZMod 2))

open Classical in
/-- **Identification with Igusa's Kummer tower over `F₂(x)`** (Appendix D.3): over the algebraic
closure of `F₂((x))`, Igusa's curve `E_x : Y² + XY = X³ + x` has points `P_m` (`P k = P_{k+2}`) with
`[2]P_{m+1} = P_m`, `P_m` of exact order `2^m`, Kummer coordinates `X(P_m)^{2^m} = X_m`, and
`F₂(x)(T_m) = K_{2^{m-2}}`. -/
theorem combR_thetaX_igusa_identification :
    ∃ P : ℕ → (combI_igusaCurve (algebraMap Ω Ω̄ combI2_x)).toAffine.Point,
      (∀ k, 2 • P (k + 1) = P k) ∧ (∀ k, addOrderOf (P k) = 2 ^ (k + 2)) ∧
      (∀ k, ∃ (u v : Ω̄) (h : (combI_igusaCurve (algebraMap Ω Ω̄ combI2_x)).toAffine.Nonsingular
          u v), P k = .some u v h ∧ u ^ 2 ^ (k + 2) = algebraMap Ω Ω̄ (combR_thetaX_igusaX k)) ∧
      ∀ k, IntermediateField.adjoin 𝔽 {algebraMap Ω Ω̄ (combR_thetaX_igusaX k)} =
        (thetaTowerField combI2_q0 k).map (IsScalarTower.toAlgHom 𝔽 Ω Ω̄) := by
  have := modTwo_laurent_charP
  have hK : CharP Ω̄ 2 := charP_of_injective_algebraMap (algebraMap Ω Ω̄).injective 2
  have hx : algebraMap Ω Ω̄ combI2_x ≠ 0 := (map_ne_zero _).mpr combI2_x_ne_zero
  obtain ⟨P, h1, h2, h3⟩ := combI_igusa_chain hx
    (fun k ↦ algebraMap Ω Ω̄ (combR_thetaX_igusaX k)) (by simp only [combR_thetaX_igusaX_zero])
    (fun k ↦ (map_ne_zero _).mpr (combR_thetaX_igusaX_ne_zero k))
    (fun k ↦ by
      have := congrArg (algebraMap Ω Ω̄) (combR_thetaX_igusaX_rec k)
      simpa only [map_add, map_mul, map_pow, map_zero] using this)
  refine ⟨P, h1, h2, h3, fun k ↦ ?_⟩
  rw [← combR_thetaX_igusaX_field k, IntermediateField.adjoin_map, Set.image_singleton]
  rfl

end Ising3D
