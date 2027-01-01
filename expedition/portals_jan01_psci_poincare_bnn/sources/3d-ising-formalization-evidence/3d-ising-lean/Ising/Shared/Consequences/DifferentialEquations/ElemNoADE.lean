import Ising.Shared.Anisotropic.DifferentialEquations.ElemPoly
import Ising.Shared.Anisotropic.DifferentialEquations.ElemLog
import Ising.Shared.Consequences.DifferentialEquations.BivariateObstruction

/-!
# No algebraic differential equation for `F + h₀`: statement C24 of `Challenge_full.lean`

`G = F + h₀` with `h₀ = ln 2 - ½ ln(1 - q) - ln(1 - u)` satisfies no algebraic differential
equation over `ℂ(q, u)`.

Write `G = G₁ + ½ M` with `G₁ = F + ln 2 - ln(1 - u)` (`adeElemRatPart`) and `M = -ln(1 - q)`.
The layers of `G₁` are those of `F` up to constants, so `G₁` has the pole structure of `F`
(`transversePoles_holds`). The series `M` depends on `q` alone, its derivatives are rational with
poles at `q = 1` only, and `δ M = 0`; hence

`jet_i G = jet_i G₁ + κ_i` for `i ≠ (0, 0)`,   `jet_{(0,0)} G = G₁ + ½ M`,

where the `κ_i` have rational layers with denominators powers of `1 - q`. A relation
`P(jet G) = 0` therefore reads `W(M) = 0` for a polynomial `W` in one variable whose coefficients
have rational layers. As `M` is transcendental over the series with rational layers
(`adeElem_eq_zero_of_eval_qConst_eq_zero`, from `adeElem_neg_log_not_isAlgebraic`), `W = 0`, and
its constant term gives `P(jet G₁ + κ) = 0`: a relation for the jets of `G₁` with coefficients in
the ring `adeElemCoeffRing` of series whose layers are rational with denominators powers of
`1 - q`. This is excluded by `eq_zero_of_aeval_jetFamily_eq_zero_of_fresh_poles`.
-/

open scoped Polynomial PowerSeries

namespace Ising3D

noncomputable section

/-- `ln(1 - q)` as a two-variable power series. -/
def adeElemLogQ : MvPowerSeries (Fin 2) ℂ :=
  (PowerSeries.log ℂ).subst (-(MvPowerSeries.X 0 : MvPowerSeries (Fin 2) ℂ))

/-- The part `G₁ = F + ln 2 - ln(1 - u)` of `F + h₀` with rational layers. -/
def adeElemRatPart : MvPowerSeries (Fin 2) ℂ :=
  MvPowerSeries.map (algebraMap ℚ ℂ) equalTransverse + MvPowerSeries.C (Real.log 2 : ℂ) -
    (PowerSeries.log ℂ).subst (-(MvPowerSeries.X 1 : MvPowerSeries (Fin 2) ℂ))

/-- `F + h₀ = G₁ + ½ (-ln(1 - q))`. -/
theorem adeElem_decomp :
    MvPowerSeries.map (algebraMap ℚ ℂ) equalTransverse + elementaryPart₂ =
      adeElemRatPart + MvPowerSeries.C (1 / 2 : ℂ) * (-adeElemLogQ) := by
  rw [elementaryPart₂, adeElemRatPart, adeElemLogQ, MvPowerSeries.smul_eq_C_mul]
  ring

/-- Multiplying by a constant multiplies every layer by it. -/
theorem adeElem_uLayer_C_mul (c : ℂ) (H : MvPowerSeries (Fin 2) ℂ) (n : ℕ) :
    uLayer n (MvPowerSeries.C c * H) = PowerSeries.C c * uLayer n H := by
  rw [← MvPowerSeries.smul_eq_C_mul, map_smul, PowerSeries.smul_eq_C_mul]

/-- The layers of `-ln(1 - q)`: only the layer `0`. -/
theorem adeElem_uLayer_neg_logQ (n : ℕ) :
    uLayer n (-adeElemLogQ) =
      if n = 0 then -(PowerSeries.rescale (-1 : ℂ) (PowerSeries.log ℂ)) else 0 := by
  rw [map_neg, adeElemLogQ, adeElem_uLayer_subst_neg_X_zero]
  split_ifs
  · rfl
  · exact neg_zero

/-- The layers of `G₁` are the complexified transverse coefficients up to constants. -/
theorem adeElem_uLayer_ratPart (n : ℕ) :
    ∃ c : ℂ, uLayer n adeElemRatPart =
      PowerSeries.map (algebraMap ℚ ℂ) (transverseCoeff n) + PowerSeries.C c := by
  refine ⟨(if n = 0 then (Real.log 2 : ℂ) else 0) -
    (-1) ^ n * PowerSeries.coeff n (PowerSeries.log ℂ), ?_⟩
  rw [adeElemRatPart, map_sub, map_add, uLayer_map_equalTransverse, adeElem_uLayer_C,
    adeElem_uLayer_subst_neg_X_one, map_sub, add_sub_assoc]
  split_ifs
  · rfl
  · rw [map_zero]

/-- A layer of `G₁` lies in a differential subring iff the transverse coefficient does. -/
theorem adeElem_uLayer_ratPart_mem_iff {𝒮 : Subring ℂ⟦X⟧} (h𝒮 : IsDiffSubring 𝒮) (n : ℕ) :
    uLayer n adeElemRatPart ∈ 𝒮 ↔ PowerSeries.map (algebraMap ℚ ℂ) (transverseCoeff n) ∈ 𝒮 := by
  obtain ⟨c, hc⟩ := adeElem_uLayer_ratPart n
  rw [hc]
  constructor
  · intro h
    have h' := Subring.sub_mem _ h (adeElem_C_mem h𝒮 c)
    rwa [add_sub_cancel_right] at h'
  · intro h
    exact Subring.add_mem _ h (adeElem_C_mem h𝒮 c)

/-- The layers of `G₁` are rational. -/
theorem adeElem_ratPart_mem : adeElemRatPart ∈ adeElemLayerSubring ratSeriesC := by
  intro n
  rw [adeElem_uLayer_ratPart_mem_iff isDiffSubring_ratSeriesC]
  obtain ⟨R, hR⟩ := ade_transverseCoeff_rational n
  exact ade_map_mem_ratSeriesC hR

/-- The coefficient ring for C24: the two-variable series all of whose layers are rational with
denominator a power of `1 - q`. It contains `ℂ[q, u]` and the jets `∂_q^b ln(1 - q)`, `b ≥ 1`. -/
def adeElemCoeffRing : Subring (MvPowerSeries (Fin 2) ℂ) :=
  adeElemLayerSubring (fracSeries (Submonoid.powers (1 - Polynomial.X : ℂ[X])))

/-- The layers of the elements of `adeElemCoeffRing` are rational. -/
theorem adeElemCoeffRing_le_rat : adeElemCoeffRing ≤ adeElemLayerSubring ratSeriesC := by
  refine adeElemLayerSubring_mono (adeElem_fracSeries_mono (Submonoid.powers_le.mpr ?_))
  refine mem_nonZeroDivisors_of_ne_zero fun h ↦ ?_
  have h0 := congrArg (Polynomial.eval 0) h
  simp at h0

/-- The layers of the elements of `adeElemCoeffRing` are regular at every `ζ ≠ 1`. -/
theorem adeElemCoeffRing_le_reg {ζ : ℂ} (hζ : ζ ≠ 1) :
    adeElemCoeffRing ≤ adeElemLayerSubring (regSeries ζ) := by
  refine adeElemLayerSubring_mono (adeElem_fracSeries_mono (Submonoid.powers_le.mpr ?_))
  change (1 - Polynomial.X : ℂ[X]).eval ζ ≠ 0
  rw [Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_X]
  exact sub_ne_zero.mpr hζ.symm

/-- The coefficient of the variable `Y` in the substitution `y_i ↦ jet_i G₁ + κ_i + slope_i Y`:
`½` for `i = (0, 0)` and `0` otherwise. -/
def adeElemSlope (i : ℕ × ℕ) : MvPowerSeries (Fin 2) ℂ :=
  if i = (0, 0) then MvPowerSeries.C (1 / 2 : ℂ) else 0

/-- The shifts `κ_i`: the jets `δ^a ∂_q^b (½ (-ln(1 - q)))` for `(a, b) ≠ (0, 0)`, and `0` for
`(a, b) = (0, 0)`. -/
def adeElemShift (i : ℕ × ℕ) : MvPowerSeries (Fin 2) ℂ :=
  if i = (0, 0) then 0 else jetFamily (MvPowerSeries.C (1 / 2 : ℂ) * (-adeElemLogQ)) i

/-- The jets of `F + h₀`: `jet_i G = jet_i G₁ + κ_i + slope_i * (-ln(1 - q))`. -/
theorem adeElem_jetFamily_decomp (i : ℕ × ℕ) :
    jetFamily (MvPowerSeries.map (algebraMap ℚ ℂ) equalTransverse + elementaryPart₂) i =
      jetFamily adeElemRatPart i + adeElemShift i + adeElemSlope i * (-adeElemLogQ) := by
  rw [adeElem_decomp, jetFamily, mixedJet_add, adeElemShift, adeElemSlope]
  by_cases hi : i = (0, 0)
  · subst hi
    simp only [ite_true, add_zero]
    rfl
  · simp only [hi, ite_false, zero_mul, add_zero]
    rfl

/-- The slopes have rational layers (they are constants). -/
theorem adeElemSlope_mem (i : ℕ × ℕ) : adeElemSlope i ∈ adeElemLayerSubring ratSeriesC := by
  rw [adeElemSlope]
  split_ifs
  · intro n
    rw [adeElem_uLayer_C]
    split_ifs
    · exact adeElem_C_mem isDiffSubring_ratSeriesC _
    · exact Subring.zero_mem _
  · exact Subring.zero_mem _

/-- The shifts `κ_i` lie in the coefficient ring `adeElemCoeffRing`. -/
theorem adeElemShift_mem (i : ℕ × ℕ) : adeElemShift i ∈ adeElemCoeffRing := by
  rw [adeElemShift]
  split_ifs with hi
  · exact Subring.zero_mem _
  · refine adeElem_jetFamily_qConst_mem (isDiffSubring_fracSeries _) (fun n hn ↦ ?_) ?_ hi
    · rw [adeElem_uLayer_C_mul, adeElem_uLayer_neg_logQ]
      simp only [hn, ite_false, mul_zero]
    · rw [adeElem_uLayer_C_mul, adeElem_uLayer_neg_logQ]
      simp only [ite_true]
      rw [Derivation.leibniz, PowerSeries.derivative_C, smul_zero, add_zero, smul_eq_mul,
        map_neg]
      exact Subring.mul_mem _ (adeElem_C_mem (isDiffSubring_fracSeries _) _)
        (Subring.neg_mem _ adeElem_derivative_log_mem)

/-- **Algebraic independence of the jets of `F + h₀` over `ℂ[q, u]`.** -/
theorem adeElem_eq_zero_of_aeval_eq_zero
    (P : MvPolynomial (ℕ × ℕ) (MvPolynomial (Fin 2) ℂ))
    (hP : MvPolynomial.aeval (jetFamily
      (MvPowerSeries.map (algebraMap ℚ ℂ) equalTransverse + elementaryPart₂)) P = 0) :
    P = 0 := by
  -- the one-variable polynomial `W` with `W(-ln(1 - q)) = P(jet G)`
  set W : Polynomial (MvPowerSeries (Fin 2) ℂ) := MvPolynomial.aeval
    (fun i ↦ Polynomial.C (jetFamily adeElemRatPart i + adeElemShift i) +
      Polynomial.C (adeElemSlope i) * Polynomial.X) P with hW
  have hWM : W.eval (-adeElemLogQ) = 0 := by
    have hfam : (fun i ↦ jetFamily adeElemRatPart i + adeElemShift i +
        adeElemSlope i * (-adeElemLogQ)) = jetFamily
          (MvPowerSeries.map (algebraMap ℚ ℂ) equalTransverse + elementaryPart₂) :=
      funext fun i ↦ (adeElem_jetFamily_decomp i).symm
    rw [hW, adeElem_eval_aeval, hfam, hP]
  have hWc : ∀ k n, uLayer n (W.coeff k) ∈ ratSeriesC := fun k ↦
    adeElem_coeff_aeval_mem (adeElemLayerSubring ratSeriesC)
      (fun r n ↦ uLayer_algebraMap_mem isDiffSubring_ratSeriesC r n) _ _
      (fun i ↦ Subring.add_mem _
        (adeElem_jetFamily_mem isDiffSubring_ratSeriesC adeElem_ratPart_mem i)
        (adeElemCoeffRing_le_rat (adeElemShift_mem i)))
      adeElemSlope_mem P k
  -- `-ln(1 - q)` is transcendental over the series with rational layers
  have hW0 : W = 0 := by
    refine adeElem_eq_zero_of_eval_qConst_eq_zero (-adeElemLogQ) (fun n hn ↦ ?_) ?_ W hWc hWM
    · rw [adeElem_uLayer_neg_logQ]
      simp only [hn, ite_false]
    · rw [adeElem_uLayer_neg_logQ]
      simp only [ite_true]
      exact adeElem_neg_log_not_isAlgebraic
  -- the constant term of `W`: a relation for the jets of `G₁`, translated by the `κ_i`
  have h2 : MvPolynomial.aeval (fun i ↦ jetFamily adeElemRatPart i + adeElemShift i) P = 0 := by
    have h := adeElem_eval_aeval (R := MvPolynomial (Fin 2) ℂ)
      (fun i ↦ jetFamily adeElemRatPart i + adeElemShift i) adeElemSlope 0 P
    rw [← hW, hW0, Polynomial.eval_zero] at h
    simpa only [mul_zero, add_zero] using h.symm
  -- move the coefficients to `adeElemCoeffRing` and translate the variables
  have hdom : IsDomain (MvPowerSeries (Fin 2) ℂ) := NoZeroDivisors.to_isDomain _
  let f : MvPolynomial (Fin 2) ℂ →+* adeElemCoeffRing :=
    (algebraMap (MvPolynomial (Fin 2) ℂ) (MvPowerSeries (Fin 2) ℂ)).codRestrict adeElemCoeffRing
      (fun r n ↦ uLayer_algebraMap_mem (isDiffSubring_fracSeries _) r n)
  have hf : Function.Injective f := fun a b h ↦
    ade_algebraMap_mvPolynomial_injective (congrArg Subtype.val h)
  have hchar : CharZero adeElemCoeffRing := charZero_of_injective_ringHom hf
  let κ : ℕ × ℕ → adeElemCoeffRing := fun i ↦ ⟨adeElemShift i, adeElemShift_mem i⟩
  have h3 := adeElem_aeval_translate_map f (fun _ ↦ rfl) (jetFamily adeElemRatPart) κ P
  have hpole : ∀ r₀ : ℕ, ∃ r, r₀ ≤ r ∧ r.Prime ∧ ∀ ζ : ℂ, IsPrimitiveRoot ζ r →
      (∀ (c : adeElemCoeffRing) (m : ℕ),
        uLayer m (algebraMap adeElemCoeffRing (MvPowerSeries (Fin 2) ℂ) c) ∈ regSeries ζ) ∧
      (∀ m < 2 * r - 1, uLayer m adeElemRatPart ∈ regSeries ζ) ∧
        uLayer (2 * r - 1) adeElemRatPart ∉ regSeries ζ := by
    intro r₀
    obtain ⟨r, hr₀, hr⟩ := Nat.exists_infinite_primes r₀
    refine ⟨r, hr₀, hr, fun ζ hζ ↦ ⟨fun c m ↦
      adeElemCoeffRing_le_reg (hζ.ne_one hr.one_lt) c.2 m, fun m hm ↦ ?_, ?_⟩⟩
    · rw [adeElem_uLayer_ratPart_mem_iff (isDiffSubring_regSeries ζ)]
      obtain ⟨R, hR⟩ := ade_transverseCoeff_rational m
      rw [ade_map_mem_regSeries_iff hR]
      exact (transversePoles_holds r hr ζ hζ).1 m hm R hR
    · rw [adeElem_uLayer_ratPart_mem_iff (isDiffSubring_regSeries ζ)]
      obtain ⟨R, hR⟩ := ade_transverseCoeff_rational (2 * r - 1)
      rw [ade_map_mem_regSeries_iff hR]
      exact (transversePoles_holds r hr ζ hζ).2 R hR
  have h4 := eq_zero_of_aeval_jetFamily_eq_zero_of_fresh_poles (K := adeElemCoeffRing)
    Subtype.val_injective (fun c m ↦ adeElemCoeffRing_le_rat c.2 m) adeElemRatPart
    adeElem_ratPart_mem hpole _ (h3.trans h2)
  exact MvPolynomial.map_injective f hf
    ((adeElem_translate_eq_zero κ _ h4).trans (map_zero _).symm)

/-- **C24** (Theorem A45 (N1), "the same holds for `F + h₀`"). -/
theorem equalTransverse_add_elementary_no_ADE :
    ¬ SatisfiesADE₂ (MvPowerSeries.map (algebraMap ℚ ℂ) equalTransverse + elementaryPart₂) := by
  intro hADE
  obtain ⟨P, hP0, hP⟩ := (satisfiesADE₂_iff_jetFamily _).mp hADE
  exact hP0 (adeElem_eq_zero_of_aeval_eq_zero P hP)

end

end Ising3D
