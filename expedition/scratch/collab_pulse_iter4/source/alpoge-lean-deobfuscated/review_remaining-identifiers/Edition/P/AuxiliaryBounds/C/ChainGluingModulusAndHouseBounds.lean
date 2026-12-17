/- Reading edition
Derives lower bounds for coordinate moduli and upper bounds for logarithms, cardinalities,
reciprocal scales and number field houses from admissible chain gluing parameters.
-/

module
public import P.AuxiliaryBounds.R.RingCoordinateSplittingModuli
public import P.AuxiliaryBounds.C.ChainSplittingCoordinateBounds

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

noncomputable section
open scoped BigOperators NumberField
namespace ZeroEstimates.Field.ChainGluingData.EmbeddingCoords
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates ZeroEstimates.Field ZeroEstimates.Field.Quantitative2

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {w : ZeroEstimates.Field.Quantitative2.Setup2 L} {G : ChainGluingData (w.galoisConjugateBasis 1) w.supportedSet}
  {c : ℕ} {sc : InfiniteDepthScaling} {g : ExtendedGridPoint} {p₀ : Place2 L} {τ₀ τ₁ : L ≃ₐ[ℚ] L} {G₀ e₀ ε₀ : ℝ}

namespace ChainScaleBounds

variable (G) in
theorem modulus_product_pos : 0 < G.S * G.u * G.B₀ * G.topModulus :=
  Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (pow_pos G.q₀.2.pos _) (pow_pos G.q₀.2.pos _)) G.b0_pos)
    (Nat.pos_of_ne_zero (NeZero.ne _))

variable (G) in
theorem log_modulus_product_nonneg : 0 ≤ Real.log ((G.S * G.u * G.B₀ * G.topModulus : ℕ) : ℝ) :=
  Real.log_nonneg (Nat.one_le_cast.mpr (modulus_product_pos G))

variable (w) in
theorem one_le_card_index : (1 : ℝ) ≤ Fintype.card w.D :=
  Nat.one_le_cast.mpr (Fintype.card_pos_iff.mpr (w.galoisConjugateBasis 1).index_nonempty)

theorem mul_log_card_le_scale (hF : G.AdmissibleScale w c sc g p₀ τ₀ τ₁ G₀ e₀ ε₀) {t : ℝ}
    (ht : t ≤ ((G.n : ℝ) + 2) * Fintype.card w.D) :
    t * Real.log ((G.S * G.u * G.B₀ * G.topModulus : ℕ) : ℝ) ≤ sc.T :=
  (mul_le_mul_of_nonneg_right ht (log_modulus_product_nonneg G)).trans hF.size_le

theorem card_pow_le_exp_scale (hF : G.AdmissibleScale w c sc g p₀ τ₀ τ₁ G₀ e₀ ε₀) {m : ℕ}
    (hm : (m : ℝ) ≤ ((G.n : ℝ) + 2) * Fintype.card w.D) :
    (((G.S * G.u * G.B₀ * G.topModulus) ^ m : ℕ) : ℝ) ≤ Real.exp sc.T := by
  have hP : (0 : ℝ) < ((G.S * G.u * G.B₀ * G.topModulus : ℕ) : ℝ) := by exact_mod_cast modulus_product_pos G
  rw [Nat.cast_pow, ← Real.exp_log hP, ← Real.exp_nat_mul, Real.exp_le_exp]
  exact mul_log_card_le_scale hF hm

theorem card_mul_log_le_T_of_le_product (hF : G.AdmissibleScale w c sc g p₀ τ₀ τ₁ G₀ e₀ ε₀) {x : ℕ} (hx : 0 < x)
    (hxP : x ≤ G.S * G.u * G.B₀ * G.topModulus) : (Fintype.card w.D : ℝ) * Real.log x ≤ sc.T :=
  calc (Fintype.card w.D : ℝ) * Real.log x
      ≤ (Fintype.card w.D : ℝ) * Real.log ((G.S * G.u * G.B₀ * G.topModulus : ℕ) : ℝ) :=
        mul_le_mul_of_nonneg_left (Real.log_le_log (by exact_mod_cast hx) (by exact_mod_cast hxP))
          (Nat.cast_nonneg _)
    _ ≤ sc.T := mul_log_card_le_scale hF (le_mul_of_one_le_left (Nat.cast_nonneg _)
        (by linarith [(G.n.cast_nonneg : (0 : ℝ) ≤ G.n)]))

theorem log_one_add_le_scale (hF : G.AdmissibleScale w c sc g p₀ τ₀ τ₁ G₀ e₀ ε₀) {h : ℝ} (h0 : 0 ≤ h)
    (hh : 1 + h ≤ ((G.S * G.u * G.B₀ * G.topModulus : ℕ) : ℝ)) : Real.log (1 + h) ≤ sc.T :=
  calc Real.log (1 + h) ≤ Real.log ((G.S * G.u * G.B₀ * G.topModulus : ℕ) : ℝ) := Real.log_le_log (by linarith) hh
    _ = 1 * Real.log ((G.S * G.u * G.B₀ * G.topModulus : ℕ) : ℝ) := (one_mul _).symm
    _ ≤ sc.T := mul_log_card_le_scale hF (by
        nlinarith [one_le_card_index w, mul_nonneg (G.n.cast_nonneg : (0 : ℝ) ≤ G.n)
          (zero_le_one.trans (one_le_card_index w))])

variable (G) in
theorem modulusBound_le_base : G.topModulus ≤ G.B₀ := by
  have h1 : (1 : ℝ) ≤ w.supportedSet ^ 4 * G.lowerScale := one_le_mul_of_one_le_of_one_le (one_le_pow₀ G.law.one_le) G.hOneLeLowerScale
  have h3 : (G.topModulus : ℝ) ≤ w.supportedSet ^ 4 * G.lowerScale * (G.topModulus : ℝ) := le_mul_of_one_le_left (Nat.cast_nonneg _) h1
  exact_mod_cast h3.trans G.hScaleProductLeBZero

variable (G) in
theorem bound_le_topModulus (a : ℕ) : G.B₀ ≤ G.stepModulus a :=
  le_mul_of_one_le_left (Nat.zero_le _) (Nat.one_le_pow _ _ G.q₀.2.pos)

variable (G) in
theorem base_le_M (m : ℕ) : G.B₀ ≤ G.M m :=
  le_mul_of_one_le_left (Nat.zero_le _) (Nat.one_le_pow _ _ G.q₀.2.pos)

variable (G) in
theorem iteratedBound_le_modulus_product (a : ℕ) : G.stepModulus a ≤ G.S * G.u * G.B₀ * G.topModulus := by
  have hq := G.q₀.2.pos
  have h2 : 2 * G.e * (G.n - a - 1) ≤ 2 * G.e * G.n := Nat.mul_le_mul_left _ (by omega)
  calc G.stepModulus a ≤ (G.q₀ : ℕ) ^ (2 * G.e * G.n + G.e) * G.B₀ :=
        Nat.mul_le_mul_right _ (Nat.pow_le_pow_right hq (by linarith))
    _ = G.S * G.u * G.B₀ := by rw [pow_add]
    _ ≤ _ := le_mul_of_one_le_right (Nat.zero_le _) (Nat.pos_of_ne_zero (NeZero.ne _))

variable (G) in
theorem M_le_modulus_product (m : ℕ) : G.M m ≤ G.S * G.u * G.B₀ * G.topModulus := by
  have hq := G.q₀.2.pos
  calc G.M m ≤ G.S * G.B₀ :=
        Nat.mul_le_mul_right _ (Nat.pow_le_pow_right hq (Nat.mul_le_mul_left _ (Nat.sub_le _ _)))
    _ ≤ G.S * G.u * G.B₀ :=
        Nat.mul_le_mul_right _ (le_mul_of_one_le_right (Nat.zero_le _) (Nat.one_le_pow _ _ hq))
    _ ≤ _ := le_mul_of_one_le_right (Nat.zero_le _) (Nat.pos_of_ne_zero (NeZero.ne _))

variable (G) in
theorem modulusBound_le_modulus_product : G.topModulus ≤ G.S * G.u * G.B₀ * G.topModulus :=
  le_mul_of_one_le_left (Nat.zero_le _)
    (Nat.mul_pos (Nat.mul_pos (pow_pos G.q₀.2.pos _) (pow_pos G.q₀.2.pos _)) G.b0_pos)

variable (G) in
theorem u_le_s : G.u ≤ G.s := Nat.pow_le_pow_right G.q₀.2.pos (by omega)

variable (G) in
theorem one_add_s_le_modulus_product (hn : 0 < G.n) : 1 + G.s ≤ G.S * G.u * G.B₀ * G.topModulus := by
  have hq := G.q₀.2.pos
  have hsS : G.s ≤ G.S := Nat.pow_le_pow_right hq (Nat.le_mul_of_pos_right _ hn)
  have hu2 : 2 ≤ G.u :=
    calc 2 ≤ (G.q₀ : ℕ) := G.q₀.2.two_le
      _ = (G.q₀ : ℕ) ^ 1 := (pow_one _).symm
      _ ≤ G.u := Nat.pow_le_pow_right hq G.hECondition3
  have hs1 : 1 ≤ G.s := Nat.one_le_pow _ _ hq
  have hm := Nat.mul_le_mul hsS hu2
  calc 1 + G.s ≤ G.S * G.u := by linarith
    _ ≤ G.S * G.u * G.B₀ := le_mul_of_one_le_right (Nat.zero_le _) G.b0_pos
    _ ≤ _ := le_mul_of_one_le_right (Nat.zero_le _) (Nat.pos_of_ne_zero (NeZero.ne _))

variable (G) in
theorem lowerScale_le_u : G.lowerScale ≤ (G.u : ℝ) :=
  (le_mul_of_one_le_left (zero_le_one.trans G.hOneLeLowerScale) (one_le_pow₀ G.law.one_le)).trans G.le_u

omit [IsGalois ℚ L] in
theorem house_zero : NumberField.house (0 : L) = 0 := by
  simpa using NumberField.house_intCast (K := L) (0 : ℤ)

theorem scale_T_nonneg (hF : G.AdmissibleScale w c sc g p₀ τ₀ τ₁ G₀ e₀ ε₀) : 0 ≤ sc.T :=
  le_trans (mul_nonneg (by positivity) (Nat.cast_nonneg _)) hF.card_le

end ChainScaleBounds

open ChainScaleBounds in
theorem large_coordinate_modulus_lower (hF : G.AdmissibleScale w c sc g p₀ τ₀ τ₁ G₀ e₀ ε₀) {k : ℕ} (hk : k < G.n) (γ : Fin k ⊕ Fin (G.n - k)) :
    sc.Y ^ sc.n * (g.β * sc.T) ^ c ≤ (familyModulus G k γ : ℝ) := by
  refine hF.hScaleLeModulusPow.trans (Nat.cast_le.mpr ?_)
  rcases γ with a | j
  · exact (modulusBound_le_base G).trans (bound_le_topModulus G a)
  · exact (modulusBound_le_base G).trans (base_le_M G _)

open ChainScaleBounds in
theorem small_coordinate_modulus_lower (hF : G.AdmissibleScale w c sc g p₀ τ₀ τ₁ G₀ e₀ ε₀) {k : ℕ} (hk : k < G.n)
    (γ : Fin k ⊕ Fin (G.n - k)) : sc.Y ^ sc.n * (g.β * sc.T) ^ c ≤ (familyModulusWithTop G k γ : ℝ) := by
  refine hF.hScaleLeModulusPow.trans (Nat.cast_le.mpr ?_)
  rcases γ with a | j
  · exact (modulusBound_le_base G).trans (bound_le_topModulus G a)
  · by_cases h : k + 1 + (j : ℕ) < G.n
    · rw [show familyModulusWithTop G k (.inr j) = G.stepModulus (k + 1 + j) from if_pos h]
      exact (modulusBound_le_base G).trans (bound_le_topModulus G _)
    · rw [show familyModulusWithTop G k (.inr j) = G.topModulus from if_neg h]

open ChainScaleBounds in
theorem card_mul_log_large_modulus_le_T (hF : G.AdmissibleScale w c sc g p₀ τ₀ τ₁ G₀ e₀ ε₀) {k : ℕ} (hk : k < G.n) (γ : Fin k ⊕ Fin (G.n - k)) :
    (Fintype.card w.D : ℝ) * Real.log (familyModulus G k γ) ≤ sc.T := by
  rcases γ with a | j
  · exact card_mul_log_le_T_of_le_product hF (NeZero.pos _) (iteratedBound_le_modulus_product G a)
  · exact card_mul_log_le_T_of_le_product hF (NeZero.pos _) (M_le_modulus_product G _)

open ChainScaleBounds in
theorem card_mul_log_small_modulus_le_T (hF : G.AdmissibleScale w c sc g p₀ τ₀ τ₁ G₀ e₀ ε₀) {k : ℕ} (hk : k < G.n)
    (γ : Fin k ⊕ Fin (G.n - k)) : (Fintype.card w.D : ℝ) * Real.log (familyModulusWithTop G k γ) ≤ sc.T := by
  rcases γ with a | j
  · exact card_mul_log_le_T_of_le_product hF (NeZero.pos _) (iteratedBound_le_modulus_product G a)
  · by_cases h : k + 1 + (j : ℕ) < G.n
    · rw [show familyModulusWithTop G k (.inr j) = G.stepModulus (k + 1 + j) from if_pos h]
      exact card_mul_log_le_T_of_le_product hF (NeZero.pos _) (iteratedBound_le_modulus_product G _)
    · rw [show familyModulusWithTop G k (.inr j) = G.topModulus from if_neg h]
      exact card_mul_log_le_T_of_le_product hF (NeZero.pos _) (modulusBound_le_modulus_product G)

open ChainScaleBounds in
theorem card_mul_log_iteratedBound_le_T (hF : G.AdmissibleScale w c sc g p₀ τ₀ τ₁ G₀ e₀ ε₀) (k : ℕ) :
    (Fintype.card w.D : ℝ) * Real.log (G.stepModulus k) ≤ sc.T :=
  card_mul_log_le_T_of_le_product hF (NeZero.pos _) (iteratedBound_le_modulus_product G k)

open ChainScaleBounds in
theorem large_family_card_le_exp_T (hF : G.AdmissibleScale w c sc g p₀ τ₀ τ₁ G₀ e₀ ε₀) (k : ℕ) :
    (Fintype.card (PrefixSpace G k) : ℝ) ≤ Real.exp sc.T :=
  (Nat.cast_le.mpr (card_prefixSpace_le G k)).trans (card_pow_le_exp_scale hF (by
    push_cast
    linarith [(Nat.cast_nonneg _ : (0 : ℝ) ≤ Fintype.card w.D)]))

open ChainScaleBounds in
theorem small_family_card_le_exp_T (hF : G.AdmissibleScale w c sc g p₀ τ₀ τ₁ G₀ e₀ ε₀) (k : ℕ) :
    (Fintype.card (TailSpace G k) : ℝ) ≤ Real.exp sc.T :=
  (Nat.cast_le.mpr (card_tailSpace_le G k)).trans (card_pow_le_exp_scale hF (by
    push_cast
    linarith [(Nat.cast_nonneg _ : (0 : ℝ) ≤ Fintype.card w.D)]))

open ChainScaleBounds in
theorem first_large_modulus_mul_pow_le_bound (hF : G.AdmissibleScale w c sc g p₀ τ₀ τ₁ G₀ e₀ ε₀) {k : ℕ} (hk : k < G.n) (j : Fin (G.n - k))
    (hj : (j : ℕ) = 0) : (familyModulus G k (.inr j) : ℝ) * sc.T ^ c ≤ G.stepModulus k := by
  have hN : G.stepModulus k = G.M (k + 1 + j) * G.u := by
    show (G.q₀ : ℕ) ^ (G.e + 2 * G.e * (G.n - k - 1)) * G.B₀ =
      (G.q₀ : ℕ) ^ (2 * G.e * (G.n - (k + 1 + j))) * G.B₀ * (G.q₀ : ℕ) ^ G.e
    rw [hj, add_zero, Nat.sub_sub, pow_add]
    ring
  calc (familyModulus G k (.inr j) : ℝ) * sc.T ^ c ≤ (G.M (k + 1 + j) : ℝ) * G.u :=
        mul_le_mul_of_nonneg_left hF.hPowerLower5 (Nat.cast_nonneg _)
    _ = G.stepModulus k := by rw [hN]; exact (Nat.cast_mul _ _).symm

open ChainScaleBounds in
theorem first_small_modulus_mul_pow_le_bound (hF : G.AdmissibleScale w c sc g p₀ τ₀ τ₁ G₀ e₀ ε₀) {k : ℕ} (hk : k < G.n) (j : Fin (G.n - k))
    (hj : (j : ℕ) = 0) : (familyModulusWithTop G k (.inr j) : ℝ) * sc.T ^ c ≤ G.stepModulus k := by
  have hq := G.q₀.2.pos
  have key : familyModulusWithTop G k (.inr j) * G.u ≤ G.stepModulus k := by
    by_cases h : k + 1 + (j : ℕ) < G.n
    · rw [show familyModulusWithTop G k (.inr j) = G.stepModulus (k + 1 + j) from if_pos h]
      rw [hj, add_zero] at h ⊢
      have hm : G.n - k - 1 = (G.n - (k + 1) - 1) + 1 := by omega
      show (G.q₀ : ℕ) ^ (G.e + 2 * G.e * (G.n - (k + 1) - 1)) * G.B₀ * (G.q₀ : ℕ) ^ G.e ≤
        (G.q₀ : ℕ) ^ (G.e + 2 * G.e * (G.n - k - 1)) * G.B₀
      rw [mul_right_comm, ← pow_add, hm, mul_add_one]
      exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right hq (by linarith))
    · rw [show familyModulusWithTop G k (.inr j) = G.topModulus from if_neg h]
      have h0 : G.n - k - 1 = 0 := by omega
      calc G.topModulus * G.u ≤ G.B₀ * G.u := Nat.mul_le_mul (modulusBound_le_base G) le_rfl
        _ = G.stepModulus k := by
          show G.B₀ * (G.q₀ : ℕ) ^ G.e = (G.q₀ : ℕ) ^ (G.e + 2 * G.e * (G.n - k - 1)) * G.B₀
          rw [h0, mul_zero, add_zero, mul_comm]
  calc (familyModulusWithTop G k (.inr j) : ℝ) * sc.T ^ c ≤ (familyModulusWithTop G k (.inr j) : ℝ) * G.u :=
        mul_le_mul_of_nonneg_left hF.hPowerLower5 (Nat.cast_nonneg _)
    _ ≤ G.stepModulus k := by exact_mod_cast key

theorem card_div_u_le_tau_quarter (hF : G.AdmissibleScale w c sc g p₀ τ₀ τ₁ G₀ e₀ ε₀) :
    (Fintype.card w.D : ℝ) / G.u ≤ sc.τ / 4 := by
  have h := hF.ratio_le_tau
  have hx : 0 ≤ (Fintype.card w.D : ℝ) / G.u := by positivity
  rw [mul_div_assoc] at h
  have hn : (0 : ℝ) ≤ G.n := Nat.cast_nonneg _
  nlinarith [mul_nonneg hn hx]

theorem one_div_u_le_tau_quarter (hF : G.AdmissibleScale w c sc g p₀ τ₀ τ₁ G₀ e₀ ε₀) : 1 / (G.u : ℝ) ≤ sc.τ / 4 :=
  calc 1 / (G.u : ℝ) ≤ (Fintype.card w.D : ℝ) / G.u :=
        div_le_div_of_nonneg_right (ChainScaleBounds.one_le_card_index w) (Nat.cast_nonneg _)
    _ ≤ sc.τ / 4 := card_div_u_le_tau_quarter hF

open ChainScaleBounds in
theorem log_one_add_house_s_le_T (hF : G.AdmissibleScale w c sc g p₀ τ₀ τ₁ G₀ e₀ ε₀) {k : ℕ} (hk : k < G.n) :
    Real.log (1 + NumberField.house (((G.s : ℕ) : 𝓞 L) : L)) ≤ sc.T := by
  have hh : NumberField.house (((G.s : ℕ) : 𝓞 L) : L) = (G.s : ℝ) := by
    have h := NumberField.house_intCast (K := L) (G.s : ℤ)
    rw [Int.cast_natCast, Nat.abs_cast, Int.cast_natCast] at h
    have e : (((G.s : ℕ) : 𝓞 L) : L) = ((G.s : ℕ) : L) := by first | norm_cast | simp | rfl
    rw [e, h]
  rw [hh]
  exact log_one_add_le_scale hF (Nat.cast_nonneg _) (by exact_mod_cast one_add_s_le_modulus_product G (by omega))

open ChainScaleBounds in
theorem log_one_add_house_adjusted_pi_le_T (hF : G.AdmissibleScale w c sc g p₀ τ₀ τ₁ G₀ e₀ ε₀) {k : ℕ} (hk : k < G.n) {c₀ : ℤ}
    (hc : c₀ = 0 ∨ c₀ = 1) :
    Real.log (1 + NumberField.house (((if k + 1 < G.n then G.π k else G.π k * (c₀ : 𝓞 L)) : 𝓞 L) : L)) ≤
      sc.T := by
  have hc1 : ((|c₀| : ℤ) : ℝ) ≤ 1 := by rcases hc with rfl | rfl <;> simp
  have hH : NumberField.house (((if k + 1 < G.n then G.π k else G.π k * (c₀ : 𝓞 L)) : 𝓞 L) : L) ≤ G.lowerScale := by
    split_ifs
    · exact G.houseBound3 k
    · have e1 : (((G.π k * (c₀ : 𝓞 L)) : 𝓞 L) : L) = ((G.π k : 𝓞 L) : L) * ((c₀ : ℤ) : L) := by push_cast; rfl
      rw [e1]
      calc _ ≤ NumberField.house ((G.π k : 𝓞 L) : L) * NumberField.house ((c₀ : ℤ) : L) :=
            NumberField.house_mul_le _ _
        _ ≤ G.lowerScale * 1 := by
          rw [NumberField.house_intCast]
          exact mul_le_mul (G.houseBound3 k) hc1 (by positivity) (zero_le_one.trans G.hOneLeLowerScale)
        _ = G.lowerScale := mul_one _
  have h0 := NumberField.house_nonneg (((if k + 1 < G.n then G.π k else G.π k * (c₀ : 𝓞 L)) : 𝓞 L) : L)
  refine log_one_add_le_scale hF h0 ?_
  have hs : (1 : ℝ) + G.s ≤ ((G.S * G.u * G.B₀ * G.topModulus : ℕ) : ℝ) := by
    rw [← Nat.cast_one, ← Nat.cast_add]
    exact Nat.cast_le.mpr (one_add_s_le_modulus_product G (by omega))
  have hus : (G.u : ℝ) ≤ G.s := Nat.cast_le.mpr (u_le_s G)
  linarith [lowerScale_le_u G]

theorem log_one_add_house_zero_le_T (hF : G.AdmissibleScale w c sc g p₀ τ₀ τ₁ G₀ e₀ ε₀) :
    Real.log (1 + NumberField.house ((0 : 𝓞 L) : L)) ≤ sc.T := by
  rw [show (((0 : 𝓞 L)) : L) = 0 from map_zero _, ChainScaleBounds.house_zero, add_zero, Real.log_one]
  exact ChainScaleBounds.scale_T_nonneg hF

end ZeroEstimates.Field.ChainGluingData.EmbeddingCoords
