/- Reading edition
Bounds the house of a finite product and controls the probability of wraparound when
lifting a digit shifted by a weighted auxiliary value.
-/

module
public import P.ZeroEstimates.W.WeightedDigitsAndTopResidues
public import P.ZeroEstimates.I.IntegerLiftShiftOverflowProbability
public import P.ZeroEstimates.I.IntegralBasisCoordinateAndHouseBounds

@[expose] public section

noncomputable section
open scoped BigOperators NumberField
namespace ZeroEstimates.Field.DisjointSwapHelpers
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates

variable {L : Type} [Field L] [NumberField L] {D : Type} [Fintype D] [DecidableEq D]

private theorem house_prod_le_pow_card (s : Finset ℕ) (g : ℕ → 𝓞 L) {H : ℝ} (hH : 0 ≤ H)
    (hg : ∀ i, NumberField.house ((g i : 𝓞 L) : L) ≤ H) :
    NumberField.house (((∏ i ∈ s, g i : 𝓞 L)) : L) ≤ H ^ s.card := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have h1 : (((∏ i ∈ (∅ : Finset ℕ), g i : 𝓞 L)) : L) = ((1 : ℤ) : L) := by simp
    rw [h1, NumberField.house_intCast]
    simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha, pow_succ]
    have hm : (((g a * ∏ i ∈ s, g i : 𝓞 L)) : L) = ((g a : 𝓞 L) : L) * (((∏ i ∈ s, g i : 𝓞 L)) : L) := by
      push_cast
      rfl
    rw [hm]
    calc NumberField.house (((g a : 𝓞 L) : L) * (((∏ i ∈ s, g i : 𝓞 L)) : L))
        ≤ NumberField.house ((g a : 𝓞 L) : L) * NumberField.house (((∏ i ∈ s, g i : 𝓞 L)) : L) :=
          NumberField.house_mul_le _ _
      _ ≤ H * H ^ s.card := mul_le_mul (hg a) ih (NumberField.house_nonneg _) hH
      _ = H ^ s.card * H := by ring

variable {b : Module.Basis D ℤ (𝓞 L)} {c : ℝ} (G : ChainGluingData b c)

theorem measure_integer_lift_shift_ne_add_le {j k : ℕ} (hj : j < G.N) (hk : k < G.n) :
    prob (fun ω => lift2 b (shiftByElement b (G.X k ω) (G.piSuffixProd k * lift2 b (G.modulus5 j ω))) ≠ lift2 b (G.X k ω) + G.piSuffixProd k * lift2 b (G.modulus5 j ω)) ≤
      1 / (G.u : ℝ) := by
  classical
  let e := ((Equiv.piSplitAt (⟨k, hk⟩ : Fin G.n)
      (fun i : Fin G.n => ResidueVector D ((G.q₀ : ℕ) ^ (G.e + 2 * G.e * (G.n - i - 1)) * G.B₀))).prodCongr
      (Equiv.refl (ResidueVector D G.B₀ × ResidueVector D ((G.q₀ : ℕ) ^ (2 * G.e * G.n) * G.R') ×
        (Fin G.N → ResidueVector D ((G.q₀ : ℕ) ^ (2 * G.e * G.n) * G.R') × ResidueVector D G.B₀)))).trans
      (Equiv.prodAssoc _ _ _)
  have hNondegEquiv : Uniform2 fun ω => e ((fun i : Fin G.n => G.X i ω), G.Z ω, G.R ω,
      fun i : Fin G.N => (G.modulus5 i ω, G.baseCondition3 i ω)) := Locality.nondegenerate_comp_equiv G.exists_uniform_multiplier_of_lifts e
  obtain ⟨hNondegFst, -, hind⟩ := (nondegenerate_pair_iff
    (E := fun ω => (e ((fun i : Fin G.n => G.X i ω), G.Z ω, G.R ω,
      fun i : Fin G.N => (G.modulus5 i ω, G.baseCondition3 i ω))).1)
    (E' := fun ω => (e ((fun i : Fin G.n => G.X i ω), G.Z ω, G.R ω,
      fun i : Fin G.N => (G.modulus5 i ω, G.baseCondition3 i ω))).2)).mp hNondegEquiv
  have hF : determinedBy (fun ω => G.piSuffixProd k * lift2 b (G.modulus5 j ω)) (fun ω => (e ((fun i : Fin G.n => G.X i ω), G.Z ω,
      G.R ω, fun i : Fin G.N => (G.modulus5 i ω, G.baseCondition3 i ω))).2) := by
    intro ω ω' h
    have h2 := congrArg (fun p => (p.2.2.2 ⟨j, hj⟩).1) h
    have hR : G.modulus5 j ω = G.modulus5 j ω' := h2
    show G.piSuffixProd k * lift2 b (G.modulus5 j ω) = G.piSuffixProd k * lift2 b (G.modulus5 j ω')
    rw [hR]
  have hNondegXk : Uniform2 (G.X k) := hNondegFst
  have hXkIndepLift : Indep (G.X k) (fun ω => G.piSuffixProd k * lift2 b (G.modulus5 j ω)) := hind.mono (fun _ _ h => h) hF
  have hu : (0 : ℝ) < (G.u : ℝ) := Nat.cast_pos.mpr (pow_pos G.q₀.2.pos _)
  have hN : (0 : ℝ) < (G.stepModulus k : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne _))
  have hc1 : 1 ≤ c := G.law.one_le
  have hCardDLeC : (Fintype.card D : ℝ) ≤ c := G.law.card_le
  have hc3 : 0 ≤ c ^ 3 := pow_nonneg (by linarith) 3
  have hLowerScaleNonneg : 0 ≤ G.lowerScale := by linarith [G.hOneLeLowerScale]
  have hPi : NumberField.house ((G.piSuffixProd k : 𝓞 L) : L) ≤ G.lowerScale ^ (G.n - k) := by
    have := house_prod_le_pow_card (Finset.Ico k G.n) G.π hLowerScaleNonneg G.houseBound3
    rw [Nat.card_Ico] at this
    exact this
  have hK0 : 0 ≤ c ^ 3 * G.lowerScale ^ (G.n - k) * (G.topModulus : ℝ) :=
    mul_nonneg (mul_nonneg hc3 (pow_nonneg hLowerScaleNonneg _)) (Nat.cast_nonneg _)
  have hB : ∀ ω, maxCoordAbs b (G.piSuffixProd k * lift2 b (G.modulus5 j ω)) ≤ ⌊c ^ 3 * G.lowerScale ^ (G.n - k) * (G.topModulus : ℝ)⌋₊ := by
    intro ω
    apply Nat.le_floor
    have hlt : (maxCoordAbs b (lift2 b (G.modulus5 j ω)) : ℝ) ≤ (G.topModulus : ℝ) := by
      exact_mod_cast (maxCoordAbs_integerLift_lt b (G.modulus5 j ω)).le
    calc (maxCoordAbs b (G.piSuffixProd k * lift2 b (G.modulus5 j ω)) : ℝ)
        ≤ c ^ 3 * NumberField.house ((G.piSuffixProd k : 𝓞 L) : L) * maxCoordAbs b (lift2 b (G.modulus5 j ω)) :=
          G.law.maxCoordAbs_mul_le _ _
      _ ≤ c ^ 3 * G.lowerScale ^ (G.n - k) * (G.topModulus : ℝ) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hPi hc3) hlt (Nat.cast_nonneg _)
            (mul_nonneg hc3 (pow_nonneg hLowerScaleNonneg _))
  have hKu : c ^ 4 * G.lowerScale ^ (G.n - k) * (G.topModulus : ℝ) * (G.u : ℝ) ≤ (G.stepModulus k : ℝ) := by
    obtain ⟨m, hm⟩ : ∃ m, G.n - k = m + 1 := ⟨G.n - k - 1, by omega⟩
    have hm' : G.n - k - 1 = m := by omega
    have hScaleCastEq : (G.stepModulus k : ℝ) = (G.u : ℝ) * (G.s : ℝ) ^ m * (G.B₀ : ℝ) := by
      simp only [ChainGluingData.stepModulus, ChainGluingData.u, ChainGluingData.s]
      rw [hm']
      push_cast
      ring
    have hle : c ^ 4 * G.lowerScale * (G.topModulus : ℝ) ≤ (G.B₀ : ℝ) := G.hScaleProductLeBZero
    have hLowerScaleLeU : G.lowerScale ≤ (G.u : ℝ) := by
      have h4 : 1 ≤ c ^ 4 := one_le_pow₀ hc1
      have h5 : c ^ 4 * G.lowerScale ≤ (G.u : ℝ) := G.le_u
      nlinarith
    have hus : (G.u : ℝ) ≤ (G.s : ℝ) := by
      have hSEqUMulU : (G.s : ℝ) = (G.u : ℝ) * (G.u : ℝ) := by
        simp only [ChainGluingData.s, ChainGluingData.u]
        push_cast
        ring
      have hu1 : (1 : ℝ) ≤ (G.u : ℝ) := by
        exact_mod_cast Nat.one_le_iff_ne_zero.mpr (pow_ne_zero _ G.q₀.2.ne_zero)
      rw [hSEqUMulU]
      nlinarith
    have hLowerScalePowLe : G.lowerScale ^ m ≤ (G.s : ℝ) ^ m := pow_le_pow_left₀ hLowerScaleNonneg (hLowerScaleLeU.trans hus) m
    rw [hScaleCastEq, hm, pow_succ]
    calc c ^ 4 * (G.lowerScale ^ m * G.lowerScale) * (G.topModulus : ℝ) * (G.u : ℝ)
        = (c ^ 4 * G.lowerScale * (G.topModulus : ℝ)) * (G.lowerScale ^ m * (G.u : ℝ)) := by ring
      _ ≤ (G.B₀ : ℝ) * ((G.s : ℝ) ^ m * (G.u : ℝ)) :=
          mul_le_mul hle (mul_le_mul_of_nonneg_right hLowerScalePowLe hu.le)
            (mul_nonneg (pow_nonneg hLowerScaleNonneg _) hu.le) (Nat.cast_nonneg _)
      _ = (G.u : ℝ) * (G.s : ℝ) ^ m * (G.B₀ : ℝ) := by ring
  refine (prob_integerLift_shift_ne_le b hNondegXk hXkIndepLift hB).trans ?_
  apply (div_le_div_iff₀ hN hu).mpr
  have hfl : (⌊c ^ 3 * G.lowerScale ^ (G.n - k) * (G.topModulus : ℝ)⌋₊ : ℝ) ≤ c ^ 3 * G.lowerScale ^ (G.n - k) * (G.topModulus : ℝ) :=
    Nat.floor_le hK0
  calc (Fintype.card D : ℝ) * (⌊c ^ 3 * G.lowerScale ^ (G.n - k) * (G.topModulus : ℝ)⌋₊ : ℝ) * (G.u : ℝ)
      ≤ c * (c ^ 3 * G.lowerScale ^ (G.n - k) * (G.topModulus : ℝ)) * (G.u : ℝ) :=
        mul_le_mul_of_nonneg_right (mul_le_mul hCardDLeC hfl (Nat.cast_nonneg _) (by linarith)) hu.le
    _ = c ^ 4 * G.lowerScale ^ (G.n - k) * (G.topModulus : ℝ) * (G.u : ℝ) := by ring
    _ ≤ (G.stepModulus k : ℝ) := hKu
    _ = 1 * (G.stepModulus k : ℝ) := by ring

end ZeroEstimates.Field.DisjointSwapHelpers
