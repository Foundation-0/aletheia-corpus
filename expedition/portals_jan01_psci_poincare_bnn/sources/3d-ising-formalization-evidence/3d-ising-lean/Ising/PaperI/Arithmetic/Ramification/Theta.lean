import Ising.PaperI.Arithmetic.Ramification.Artin
import Ising.PaperI.Arithmetic.Ramification.Norm
import Ising.PaperI.Arithmetic.Ramification.ThetaStep

/-!
# The different of the theta tower at infinity (Appendix D.2, `eq:diff`)

`K_d = thetaTowerField combI2_q0 n` (`d = 2ⁿ`) over `𝔽₂(x)`, with `δ_d = combRD_deltaInf K_d`.

Statements of the manuscript (all with complete glue except the locked ones):
* `combRD_delta_one` (l.3095): `δ₁ = 0` — locked;
* `combRD_delta_two` (l.3132): `δ₂ = 2` — glue from `combRD_deltaInf_step_odd` (the
  Artin–Schreier parameter `x` has pole order `1`);
* `combRD_delta_rec` (l.3137-3138): `δ_d ≤ 2 δ_{d/2} + d²/4 + 1` (stated for all dyadic
  `d ≥ 2`; the manuscript states it for `d ≥ 4`) — glue;
* `combRD_Kx_diff` (**`eq:diff`**, l.1912-1914, l.3139-3141): `δ_d ≤ (d² + d - 2)/2` — glue.

Locked statements:
* `combRD_deltaInf_step`: generic tower step `F ≤ F' = F(W)`, `W² + W = c`, `c` with pole
  order `≤ h` at the places of `F` above `∞`: `δ∞(F') ≤ 2 δ∞(F) + h + 1`;
* `combRD_deltaInf_step_odd`: if `F` has one totally ramified place above `∞` and `c` has odd
  pole order `m` there, `δ∞(F') = 2 δ∞(F) + m + 1`;
* `combRD_igusa_pole` (l.3113): `X_{n+2} ∈ K_{2ⁿ}`, `X_{n+2} ≠ 0`, normalised pole order `d`
  (`V(X_{n+2}) = -4ⁿ`);
* `combRD_Kx_step` (l.3117-3132): `K_{2d} = K_d(W)` with `W = X_{n+3}/X_{n+2} + c`,
  `W² + W = c = x^{2d}/X_{n+2}` (the reduced class `[x^d/X_{m-1}]` of l.3132 at level
  `d' = 2d`), `W ∉ K_d`;
* `combRD_ASc_V` (l.3133-3135): `V(c) = -4ⁿ`, i.e. pole order `d'²/4` in the integral
  valuation of `K_d` (glue from `combRD_igusa_pole` is short but left to the prover).

Proofs. `deltaInf_step`, `step_odd`: the inclusion `F → F'` is made an abstract field
extension (`combRD_theta_algIF`), `[F' : F] = 2` and `W ∉ F` are transported
(`combRD_theta_dataIF`), and the generic steps of `CombRDThetaStep.lean` apply: `B_∞(F')` is the
integral closure of `B_∞(F)` in `F'`, transitivity of the different gives, at a place `Q | P`,
`δ(Q) = δ(Q|P) + e(Q|P) δ(P)`, with `e(Q|P) ≤ 2` and `δ(Q|P) ≤ h + 1` (`combRD_AS_diff_le`),
resp. `e = 2`, `δ(Q|P) = m + 1` and a single place (`combRD_AS_odd`). `igusa_pole`: the ratio
formula `X_{m+3}^{2^m} = x^{2·4^m} b_{m+2}/(b_{m+2} + b_{m+1})` (l.3111), where
`b_{m+2} + b_{m+1} = u_{m+1,2^{m+2}-1}` (sibling identity) and `b_{m+2} = u_{m+1,1}` have the
same pole (`combR_Kx_theta_pole`). `Kx_step`: the Kummer recurrence
`X_{n+3}² + X_{n+2} X_{n+3} + x^{2^{n+2}} = 0` gives `W² + W = c`; `W ∈ K_d` would give
`X_{n+3} ∈ K_d` and `K_{2d} = 𝔽₂(x)(X_{n+3}) ≤ K_d`; writing `W = α + β w_n` in the library's
basis `1, w_n` forces `β = 1`, so `1, W` is a basis too. `delta_one`: `K_1 = 𝔽₂(x)` and the
different of `B_∞/O_∞` is the unit ideal.
-/

set_option autoImplicit false

namespace Ising3D

noncomputable section

local notation "Ω" => LaurentSeries (ZMod 2)
local notation "𝔽" => RatFunc (ZMod 2)

open IsDedekindDomain

/-- The inclusion `F → F'` of subfields of `Ω` as an algebra structure. -/
abbrev combRD_theta_algIF {F F' : IntermediateField 𝔽 Ω} (hle : F ≤ F') : Algebra ↥F ↥F' :=
  (IntermediateField.inclusion hle).toRingHom.toAlgebra

/-- `𝔽₂(x) → F → F'` is a scalar tower. -/
theorem combRD_theta_towerIF {F F' : IntermediateField 𝔽 Ω} (hle : F ≤ F') :
    letI := combRD_theta_algIF hle
    IsScalarTower 𝔽 ↥F ↥F' :=
  letI := combRD_theta_algIF hle
  IsScalarTower.of_algebraMap_eq fun _ ↦ rfl

/-- Subfields of `Ω = 𝔽₂((x))` have characteristic two. -/
theorem combRD_theta_charIF (F : IntermediateField 𝔽 Ω) : CharP ↥F 2 :=
  charP_of_injective_algebraMap (algebraMap 𝔽 ↥F).injective 2

/-- The Artin–Schreier data of a step `F ≤ F' = F ⊕ F W` of subfields of `Ω`, transported to the
abstract extension `F → F'`: `W ∉ F`, `W² + W = c` and `[F' : F] = 2`. -/
theorem combRD_theta_dataIF {F F' : IntermediateField 𝔽 Ω} (hle : F ≤ F') {W c : Ω}
    (hW : W ∈ F') (hWF : W ∉ F) (hc : c ∈ F) (hWc : W ^ 2 + W = c)
    (hgen : ∀ z ∈ F', ∃ α ∈ F, ∃ β ∈ F, z = α + β * W) :
    letI := combRD_theta_algIF hle
    letI : Module ↥F ↥F' := Algebra.toModule
    (⟨W, hW⟩ : ↥F') ^ 2 + ⟨W, hW⟩ = algebraMap ↥F ↥F' ⟨c, hc⟩ ∧
      (⟨W, hW⟩ : ↥F') ∉ Set.range (algebraMap ↥F ↥F') ∧ Module.finrank ↥F ↥F' = 2 := by
  let _ := combRD_theta_algIF hle
  let _ : Module ↥F ↥F' := Algebra.toModule
  refine ⟨Subtype.ext hWc, ?_, ?_⟩
  · rintro ⟨y, hy⟩
    apply hWF
    have h := congrArg Subtype.val hy
    change (y : Ω) = W at h
    rw [← h]
    exact y.2
  · have hli : LinearIndependent ↥F ![(1 : ↥F'), ⟨W, hW⟩] := by
      rw [LinearIndependent.pair_iff]
      intro s t hst
      have h := congrArg Subtype.val hst
      change (s : Ω) * 1 + (t : Ω) * W = 0 at h
      by_cases ht : t = 0
      · refine ⟨Subtype.ext ?_, ht⟩
        rw [ht] at h
        simpa using h
      · exfalso
        apply hWF
        have ht' : (t : Ω) ≠ 0 := fun h0 ↦ ht (Subtype.ext h0)
        have e : W = -(s : Ω) / t := by
          field_simp
          linear_combination h
        rw [e]
        exact div_mem (neg_mem s.2) t.2
    have hsp : ⊤ ≤ Submodule.span ↥F (Set.range ![(1 : ↥F'), ⟨W, hW⟩]) := by
      rintro ⟨z, hz⟩ -
      obtain ⟨α, hα, β, hβ, e⟩ := hgen z hz
      have h1 : (⟨z, hz⟩ : ↥F') = (⟨α, hα⟩ : ↥F) • (1 : ↥F') + (⟨β, hβ⟩ : ↥F) • ⟨W, hW⟩ := by
        apply Subtype.ext
        change z = α * 1 + β * W
        rw [e, mul_one]
      rw [h1]
      exact add_mem (Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩))
        (Submodule.smul_mem _ _ (Submodule.subset_span ⟨1, rfl⟩))
    rw [Module.finrank_eq_card_basis (Module.Basis.mk hli hsp), Fintype.card_fin]

/-- **A quadratic Artin–Schreier step at infinity** (l.3136-3138): `δ∞(F') ≤ 2 δ∞(F) + h + 1`
when `F' = F(W)`, `W² + W = c ∈ F`, `c` of pole order `≤ h` at the places above `∞`. -/
theorem combRD_deltaInf_step (F F' : IntermediateField 𝔽 Ω) (hle : F ≤ F')
    [FiniteDimensional 𝔽 ↥F] [Algebra.IsSeparable 𝔽 ↥F] [FiniteDimensional 𝔽 ↥F']
    [Algebra.IsSeparable 𝔽 ↥F'] {W c : Ω} (hW : W ∈ F') (hWF : W ∉ F) (hc : c ∈ F)
    (hWc : W ^ 2 + W = c) (hgen : ∀ z ∈ F', ∃ α ∈ F, ∃ β ∈ F, z = α + β * W) (h : ℕ)
    (hpole : ∀ P : HeightOneSpectrum ↥(combRD_Binf ↥F),
      P.valuation ↥F ⟨c, hc⟩ ≤ WithZero.exp (h : ℤ)) :
    combRD_deltaInf ↥F' ≤ 2 * combRD_deltaInf ↥F + h + 1 := by
  let _ := combRD_theta_algIF hle
  have := combRD_theta_towerIF hle
  have := combRD_theta_charIF F
  obtain ⟨h1, h2, h3⟩ := combRD_theta_dataIF hle hW hWF hc hWc hgen
  exact combRD_theta_step_gen ↥F ↥F' h1 h2 h3 h hpole

/-- **An odd-pole Artin–Schreier step at infinity** (Stichtenoth Prop. 3.7.8, l.3132):
`δ∞(F') = 2 δ∞(F) + m + 1`. -/
theorem combRD_deltaInf_step_odd (F F' : IntermediateField 𝔽 Ω) (hle : F ≤ F')
    [FiniteDimensional 𝔽 ↥F] [Algebra.IsSeparable 𝔽 ↥F] [FiniteDimensional 𝔽 ↥F']
    [Algebra.IsSeparable 𝔽 ↥F'] {W c : Ω} (hW : W ∈ F') (hWF : W ∉ F) (hc : c ∈ F)
    (hWc : W ^ 2 + W = c) (hgen : ∀ z ∈ F', ∃ α ∈ F, ∃ β ∈ F, z = α + β * W)
    (hF : combRD_InftyUniqTotal ↥F) (m : ℕ) (hm : Odd m)
    (hpole : ∀ P : HeightOneSpectrum ↥(combRD_Binf ↥F),
      P.valuation ↥F ⟨c, hc⟩ = WithZero.exp (m : ℤ)) :
    combRD_deltaInf ↥F' = 2 * combRD_deltaInf ↥F + m + 1 := by
  let _ := combRD_theta_algIF hle
  have := combRD_theta_towerIF hle
  have := combRD_theta_charIF F
  obtain ⟨h1, -, h3⟩ := combRD_theta_dataIF hle hW hWF hc hWc hgen
  exact combRD_theta_step_odd_gen ↥F ↥F' h1 h3 hF m hm hpole

/-- The Artin–Schreier parameter `c = x^{2d}/X_{n+2}` of the step `K_d ⊂ K_{2d}`, `d = 2ⁿ`
(the reduced class `[x^{d'}/X_{m-1}]` of l.3132, `d' = 2d`, `m = n + 3`). -/
def combRD_ASc (n : ℕ) : Ω := combI2_x ^ 2 ^ (n + 1) / combR_igusaXx n

/-- The Artin–Schreier generator `W = X_{n+3}/X_{n+2} + c` of `K_{2d}/K_d`
(`℘(X_m/X_{m-1}) = c²`, l.3130). -/
def combRD_ASW (n : ℕ) : Ω := combR_igusaXx (n + 1) / combR_igusaXx n + combRD_ASc n

/-- The value of `x` in `K_{2ⁿ}`: `V(x) = -2ⁿ`. -/
theorem combRD_theta_V_x (n : ℕ) :
    artTowerC3_V (thetaTowerField combI2_q0 n) combI2_x = -2 ^ n := by
  rw [combI2_x_eq_aux, artTowerC3_V_algebraMap, combR_Kx_finrank, RatFunc.intDegree_X]
  push_cast
  ring

/-- The pole of `X_{m+3}` in `K_{2^{m+1}}`: `V(X_{m+3}) = -4^{m+1}`, from the ratio formula
`X_{m+3}^{2^m} = x^{2·4^m} u_{m+1,1}/u_{m+1,2^{m+2}-1}` and the equal poles of the two theta
elements. -/
theorem combRD_theta_V_igusa_succ (m : ℕ) :
    artTowerC3_V (thetaTowerField combI2_q0 (m + 1)) (combR_thetaX_igusaX (m + 1)) =
      -4 ^ (m + 1) := by
  have hchar := modTwo_laurent_charP
  have h2 : (2 : Ω) = 0 := CharTwo.two_eq_zero
  set K := thetaTowerField combI2_q0 (m + 1) with hK
  have hp := combR_thetaX_igusaX_pow_gen m
  set b₂ := artTowerC4I_seq combI2_q0 1 (m + 2) with hb₂
  set b₁ := artTowerC4I_seq combI2_q0 1 (m + 1) with hb₁
  have hb₂K : b₂ ∈ K := combR_thetaX_seq_mem le_rfl
  have hb₁K : b₁ ∈ K := combR_thetaX_seq_mem (by omega)
  have hb₂0 : b₂ ≠ 0 := combR_thetaX_seq_ne (m + 1)
  have hs0 : b₂ + b₁ ≠ 0 := combR_thetaX_seq_add_ne_zero m
  have hodd : Odd ((2 : ℤ) ^ (m + 2) - 1) := ⟨2 ^ (m + 1) - 1, by ring⟩
  have hsib := artTower_U_sibling combI2_q0 combI2_q0_spec.1 m 1
  have hsum : b₂ + b₁ = thetaTowerU combI2_q0 (m + 1) (2 ^ (m + 2) - 1) := by
    show thetaTowerU combI2_q0 (m + 1) 1 + thetaTowerU combI2_q0 m 1 = _
    linear_combination -hsib + thetaTowerU combI2_q0 (m + 1) 1 * h2
  have hV1 := combR_Kx_theta_pole (m + 1) (r := 1) odd_one
  have hV2 := combR_Kx_theta_pole (m + 1) hodd
  have hVeq : artTowerC3_V K b₂ = artTowerC3_V K (b₂ + b₁) := by
    rw [hsum]
    show artTowerC3_V K (thetaTowerU combI2_q0 (m + 1) 1) = _
    linarith
  have hX := combR_thetaX_igusaX_mem (m + 1)
  have hX0 := combR_thetaX_igusaX_ne_zero (m + 1)
  have hx := combI2_x_mem (m + 1)
  have hx0 := combI2_x_ne_zero
  have hV := congrArg (artTowerC3_V K) hp
  rw [artTowerC3_V_pow hX hX0, artTowerC3_V_mul (pow_mem hx _)
    (div_mem hb₂K (add_mem hb₂K hb₁K)) (pow_ne_zero _ hx0) (div_ne_zero hb₂0 hs0),
    artTowerC3_V_pow hx hx0, artTowerC3_V_div hb₂K (add_mem hb₂K hb₁K) hb₂0 hs0, hVeq,
    combRD_theta_V_x] at hV
  push_cast at hV
  have h4 : (4 : ℤ) ^ m = 2 ^ m * 2 ^ m := by rw [← mul_pow]; norm_num
  have ht : (2 : ℤ) ^ m ≠ 0 := by positivity
  apply mul_left_cancel₀ ht
  rw [hV, show (4 : ℤ) ^ (m + 1) = 4 * 4 ^ m by ring, h4]
  ring

/-- **`X_m ∈ K_d` with normalised pole order `d`** (l.3113): `V(X_{n+2}) = -4ⁿ` in
`K_{2ⁿ}`. -/
theorem combRD_igusa_pole (n : ℕ) :
    combR_igusaXx n ∈ thetaTowerField combI2_q0 n ∧ combR_igusaXx n ≠ 0 ∧
      artTowerC3_V (thetaTowerField combI2_q0 n) (combR_igusaXx n) = -4 ^ n := by
  have e : combR_igusaXx n = combR_thetaX_igusaX n := rfl
  refine ⟨e ▸ combR_thetaX_igusaX_mem n, e ▸ combR_thetaX_igusaX_ne_zero n, ?_⟩
  rw [e]
  rcases n with _ | m
  · rw [combR_thetaX_igusaX_zero, combRD_theta_V_x]
    norm_num
  · exact combRD_theta_V_igusa_succ m

/-- **The quadratic steps of `K_d` as Artin–Schreier extensions** (l.3117-3132). -/
theorem combRD_Kx_step (n : ℕ) :
    thetaTowerField combI2_q0 n ≤ thetaTowerField combI2_q0 (n + 1) ∧
      combRD_ASc n ∈ thetaTowerField combI2_q0 n ∧
      combRD_ASW n ∈ thetaTowerField combI2_q0 (n + 1) ∧
      combRD_ASW n ∉ thetaTowerField combI2_q0 n ∧
      combRD_ASW n ^ 2 + combRD_ASW n = combRD_ASc n ∧
      ∀ z ∈ thetaTowerField combI2_q0 (n + 1), ∃ α ∈ thetaTowerField combI2_q0 n,
        ∃ β ∈ thetaTowerField combI2_q0 n, z = α + β * combRD_ASW n := by
  have hchar := modTwo_laurent_charP
  have h2 : (2 : Ω) = 0 := CharTwo.two_eq_zero
  have hmono := thetaTower_mono combI2_q0 (Nat.le_succ n)
  have eX : ∀ k, combR_igusaXx k = combR_thetaX_igusaX k := fun _ ↦ rfl
  have hX := combR_thetaX_igusaX_mem n
  have hX0 := combR_thetaX_igusaX_ne_zero n
  have hX' := combR_thetaX_igusaX_mem (n + 1)
  have hc : combRD_ASc n ∈ thetaTowerField combI2_q0 n :=
    div_mem (pow_mem (combI2_x_mem n) _) (eX n ▸ hX)
  have hW : combRD_ASW n ∈ thetaTowerField combI2_q0 (n + 1) :=
    add_mem (div_mem (eX (n + 1) ▸ hX') (eX n ▸ hmono hX)) (hmono hc)
  have hWc : combRD_ASW n ^ 2 + combRD_ASW n = combRD_ASc n := by
    have hr := combR_thetaX_igusaX_rec n
    rw [combRD_ASW, combRD_ASc, eX, eX]
    have e4 : combI2_x ^ 2 ^ (n + 2) = (combI2_x ^ 2 ^ (n + 1)) ^ 2 := by
      rw [← pow_mul, ← pow_succ]
    rw [e4] at hr
    field_simp
    linear_combination hr + combR_thetaX_igusaX (n + 1) * combI2_x ^ 2 ^ (n + 1) * h2
  have hWK : combRD_ASW n ∉ thetaTowerField combI2_q0 n := by
    intro h
    apply combR_thetaX_w_not_mem n
    have hX'K : combR_thetaX_igusaX (n + 1) ∈ thetaTowerField combI2_q0 n := by
      have e : combR_thetaX_igusaX (n + 1) =
          (combRD_ASW n - combRD_ASc n) * combR_thetaX_igusaX n := by
        rw [combRD_ASW, eX, eX, add_sub_cancel_right, div_mul_cancel₀ _ hX0]
      rw [e]
      exact mul_mem (sub_mem h hc) hX
    have hle : thetaTowerField combI2_q0 (n + 1) ≤ thetaTowerField combI2_q0 n := by
      rw [← combR_thetaX_igusaX_field (n + 1)]
      exact IntermediateField.adjoin_simple_le_iff.mpr hX'K
    exact hle (combR_thetaX_w_mem n)
  refine ⟨hmono, hc, hW, hWK, hWc, ?_⟩
  obtain ⟨α, hα, β, hβ, hWe⟩ := combR_thetaX_repr n hW
  have hw := combR_thetaX_w_sq n
  have hrel : (α ^ 2 + β ^ 2 * combR_thetaX_A n + α - combRD_ASc n) +
      (β - β ^ 2) * combR_thetaX_w n = 0 := by
    linear_combination hWc - (combRD_ASW n + α + β * combR_thetaX_w n + 1) * hWe -
      β ^ 2 * hw - α * β * combR_thetaX_w n * h2
  have hβ1 : β = 1 := by
    have hu := (combR_thetaX_repr_unique n (sub_mem (add_mem (add_mem (pow_mem hα 2)
      (mul_mem (pow_mem hβ 2) (combR_thetaX_A_mem n))) hα) hc)
      (sub_mem hβ (pow_mem hβ 2)) hrel).2
    have hβ' : β * (1 - β) = 0 := by linear_combination hu
    rcases mul_eq_zero.mp hβ' with h0 | h1
    · exact absurd (by rw [hWe, h0, zero_mul, add_zero]; exact hα) hWK
    · linear_combination -h1
  intro z hz
  obtain ⟨a, ha, b, hb, rfl⟩ := combR_thetaX_repr n hz
  refine ⟨a - b * α, sub_mem ha (mul_mem hb hα), b, hb, ?_⟩
  rw [hWe, hβ1]
  ring

/-- **The pole order of the Artin–Schreier parameter** (l.3133-3135): `V(c) = -4ⁿ`, and
`c ≠ 0`. -/
theorem combRD_ASc_V (n : ℕ) :
    combRD_ASc n ≠ 0 ∧ artTowerC3_V (thetaTowerField combI2_q0 n) (combRD_ASc n) = -4 ^ n := by
  obtain ⟨hX, hX0, hV⟩ := combRD_igusa_pole n
  have hx := combI2_x_mem n
  have hx0 := combI2_x_ne_zero
  refine ⟨div_ne_zero (pow_ne_zero _ hx0) hX0, ?_⟩
  rw [combRD_ASc, artTowerC3_V_div (pow_mem hx _) hX (pow_ne_zero _ hx0) hX0,
    artTowerC3_V_pow hx hx0, hV, combRD_theta_V_x]
  have h4 : (4 : ℤ) ^ n = 2 ^ n * 2 ^ n := by rw [← mul_pow]; norm_num
  push_cast
  rw [h4]
  ring

/-- **`δ₁ = 0`** (l.3095): `K_1 = 𝔽₂(x)`. -/
theorem combRD_delta_one : combRD_deltaInf ↥(thetaTowerField combI2_q0 0) = 0 :=
  combRD_theta_deltaInf_of_finrank_one _ (by rw [combR_Kx_finrank]; rfl)

/-- The valuation of the Artin–Schreier parameter at the place above `∞`:
`v_P(c) = exp(4ⁿ)`. -/
theorem combRD_ASc_val (n : ℕ)
    (P : HeightOneSpectrum ↥(combRD_Binf ↥(thetaTowerField combI2_q0 n))) :
    P.valuation ↥(thetaTowerField combI2_q0 n) ⟨combRD_ASc n, (combRD_Kx_step n).2.1⟩ =
      WithZero.exp ((4 : ℤ) ^ n) := by
  obtain ⟨hU, hval, -, hx⟩ := combR_Kx_infty n
  have hx' : artTowerC3_V (thetaTowerField combI2_q0 n) (algebraMap 𝔽 Ω RatFunc.X) =
      -(Module.finrank 𝔽 ↥(thetaTowerField combI2_q0 n) : ℤ) := by
    rw [hx, combR_Kx_finrank]
    push_cast
    ring
  have hc0 : (⟨combRD_ASc n, (combRD_Kx_step n).2.1⟩ : ↥(thetaTowerField combI2_q0 n)) ≠ 0 :=
    fun h ↦ (combRD_ASc_V n).1 (congrArg Subtype.val h)
  rw [combRD_norm_val _ hU hval hx' P _ hc0]
  simp only [(combRD_ASc_V n).2, neg_neg]

/-- **`δ₂ = 2`** (l.3132, l.3142): the parameter `x` of `K_2 = K_1(u)`, `u² + u = x`, has
pole order `1`. -/
theorem combRD_delta_two : combRD_deltaInf ↥(thetaTowerField combI2_q0 1) = 2 := by
  obtain ⟨hle, hc, hW, hWF, hWc, hgen⟩ := combRD_Kx_step 0
  have h := combRD_deltaInf_step_odd _ _ hle hW hWF hc hWc hgen (combRD_Kx_infty 0) 1 odd_one
    (fun P ↦ by rw [combRD_ASc_val 0 P]; norm_num)
  rw [h, combRD_delta_one]

/-- **The recursion of Appendix D.2** (l.3137-3138): `δ_d ≤ 2 δ_{d/2} + d²/4 + 1` for
`d = 2^{n+1}`. -/
theorem combRD_delta_rec (n : ℕ) :
    combRD_deltaInf ↥(thetaTowerField combI2_q0 (n + 1)) ≤
      2 * combRD_deltaInf ↥(thetaTowerField combI2_q0 n) + (2 ^ (n + 1)) ^ 2 / 4 + 1 := by
  obtain ⟨hle, hc, hW, hWF, hWc, hgen⟩ := combRD_Kx_step n
  have h4 : (2 ^ (n + 1)) ^ 2 / 4 = 4 ^ n := by
    rw [← pow_mul, show (n + 1) * 2 = 2 * n + 2 by ring, pow_add, pow_mul]
    norm_num
  rw [h4]
  refine combRD_deltaInf_step _ _ hle hW hWF hc hWc hgen (4 ^ n) fun P ↦ ?_
  rw [combRD_ASc_val n P]
  push_cast
  exact le_rfl

/-- **`eq:diff`** (l.1912-1914): the different exponent `δ_d` of `K_d/𝔽₂(x)` at infinity
satisfies `δ_d ≤ (d² + d - 2)/2`, `d = 2ⁿ`. -/
theorem combRD_Kx_diff (n : ℕ) :
    combRD_deltaInf ↥(thetaTowerField combI2_q0 n) ≤ ((2 ^ n) ^ 2 + 2 ^ n - 2) / 2 := by
  have key : ∀ n : ℕ,
      2 * combRD_deltaInf ↥(thetaTowerField combI2_q0 n) + 2 ≤ (2 ^ n) ^ 2 + 2 ^ n := by
    intro n
    induction n with
    | zero => simp [combRD_delta_one]
    | succ n ih =>
      have hr := combRD_delta_rec n
      have h4 : (2 ^ (n + 1)) ^ 2 / 4 = (2 ^ n) ^ 2 := by
        rw [show ((2 : ℕ) ^ (n + 1)) ^ 2 = 4 * (2 ^ n) ^ 2 by ring]
        exact Nat.mul_div_cancel_left _ (by norm_num)
      rw [h4] at hr
      have e1 : (2 : ℕ) ^ (n + 1) = 2 * 2 ^ n := by ring
      rw [e1]
      nlinarith
  have hk := key n
  have hpos : 1 ≤ 2 ^ n := Nat.one_le_two_pow
  rw [Nat.le_div_iff_mul_le (by norm_num)]
  omega

end

end Ising3D
