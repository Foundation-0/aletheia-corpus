/- Reading edition
Establishes equivariance and partition pairing invariance for sums of Galois approximants,
bounds their norms across scales, and estimates a conditional entropy error.
-/

module
public import P.AuxiliaryBounds.G.GaloisProfileSumsAndResidueLifts
public import P.AuxiliaryBounds.W.WindowedLiftGramEstimates
public import P.AuxiliaryBounds.B.BoxSumNormAndZeroProfileGram
public import P.AuxiliaryBounds.L.LogWeightedPairingsAndEntropyScale
public import P.ZeroEstimates.S.ScaleAndBinaryEntropyBounds
public import P.AuxiliaryBounds.N.NondegeneratePairToolkit

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

noncomputable section
open scoped NNReal BigOperators
namespace ZeroEstimates.Field.Quantitative2.GaloisApproximantBounds
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZeroEstimates.Field ZeroEstimates.Field.Quantitative2

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem eqv_foldr_cone_add (w : Setup2 L) {q : ℕ} [NeZero q] {σ : Type} (x : σ → (SampleDomain → ResidueVector w.D q) → w.W.M.F)
    (hx : ∀ i, Eqv (x i)) (l : List σ) : Eqv fun E => ((l.map fun i => x i E).foldr (· ⊞₂ ·) 0) := by
  induction l with
  | nil => intro g E _; simp [action_zero]
  | cons a l ih =>
    simp only [List.map_cons, List.foldr_cons]
    exact Eqv.box (hx a) ih

theorem eqv_galois_approximant_sum (w : Setup2 L) {sc : InfiniteDepthScaling} {q : ℕ} [NeZero q] {a : (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0}
    (J : w.VanishingWeightsFamily sc q a) : Eqv fun E => w.sumVanishingWeights J E := by
  unfold Setup2.sumVanishingWeights coneSum
  exact eqv_foldr_cone_add w (fun τ' => (J τ').Y) (fun τ' => (J τ').eqv) _

theorem gram_galois_sum_partition_eq (w : Setup2 L) {sc : InfiniteDepthScaling} {q : ℕ} [NeZero q] {a : (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0}
    (J : w.VanishingWeightsFamily sc q a) {X X' : SampleDomain → ResidueVector w.D q} (hX : Uniform2 X) (hX' : Uniform2 X') {Γ : Type} (f : ResidueVector w.D q → Γ) :
    pairing2 (w.sumVanishingWeights J X) (partitionValue w.W (f ∘ X)) = pairing2 (w.sumVanishingWeights J X') (partitionValue w.W (f ∘ X')) :=
  Eqv.inner_eq_integral_mul (x := fun E => w.sumVanishingWeights J E) (y := fun E : SampleDomain → ResidueVector w.D q => partitionValue w.W (f ∘ E)) (eqv_galois_approximant_sum w J)
    (fun g E hE => smul_partitionElement g (hE.1.comp f)) hX' hX

theorem norm_galois_approximant_sum_le (w : Setup2 L) {sc : InfiniteDepthScaling} {q : ℕ} [NeZero q] {a : (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0}
    (J : w.VanishingWeightsFamily sc q a) {X : SampleDomain → ResidueVector w.D q} (hX : Uniform2 X) :
    norm2 (w.sumVanishingWeights J X) ≤ (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) * (2 * √sc.T) := by
  unfold Setup2.sumVanishingWeights
  refine (ZeroProfileEstimates.norm_finset_box_sum_le w _ _).trans ?_
  refine (Finset.sum_le_sum fun τ' _ => Setup2.VanishingWeights.norm_le_of_boundedBy w (J τ') hX).trans ?_
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

theorem norm_galois_sum_le_other_scale (w : Setup2 L) {sc sc' : InfiniteDepthScaling} {q q' : ℕ} [NeZero q] [NeZero q']
    {a : (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0} (J : w.VanishingWeightsFamily sc q a) (J' : w.VanishingWeightsFamily sc' q' a) {X : SampleDomain → ResidueVector w.D q}
    {X' : SampleDomain → ResidueVector w.D q'} (hX : Uniform2 X) (hX' : Uniform2 X') (hn : sc'.n = sc.n) (he : 100 * sc.e * sc.T ≤ 1)
    (hOneLeE4 : 100 * sc'.e * sc'.T ≤ 1) :
    norm2 (w.sumVanishingWeights J' X') ≤ (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) * (3 * √sc.T) := by
  have hT : (100 : ℝ) ≤ sc.T := sc.hundred_le_T
  have hNormJYLe : ∀ τ', norm2 ((J' τ').Y X') ≤ 3 * √sc.T := by
    intro τ'
    have h1 := Setup2.VanishingWeights.normSq_sub_crossEnergy_le w (J τ') hX
    have h2 := Setup2.VanishingWeights.normSq_sub_crossEnergy_le w (J' τ') hX'
    have h3 := Setup2.VanishingWeights.norm_le_of_boundedBy w (J τ') hX
    have h4 : norm2 ((J τ').Y X) ^ 2 ≤ 4 * sc.T := by
      have := mul_le_mul h3 h3 (normOf_nonneg _) (by positivity)
      nlinarith [Real.sq_sqrt (by linarith : (0 : ℝ) ≤ sc.T)]
    have h5 : norm2 ((J' τ').Y X') ^ 2 ≤ (3 * √sc.T) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by linarith)]
      have hg : crossEnergy sc'.n (a τ') (a τ') = crossEnergy sc.n (a τ') (a τ') := by rw [hn]
      have hAbsLower := (abs_le.mp h1).1
      have h7 := (abs_le.mp h2).2
      linarith
    exact abs_le_of_sq_le_sq' h5 (by positivity) |>.2
  unfold Setup2.sumVanishingWeights
  refine (ZeroProfileEstimates.norm_finset_box_sum_le w _ _).trans ?_
  refine (Finset.sum_le_sum fun τ' _ => hNormJYLe τ').trans ?_
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

theorem conditional_entropy_error_le_inv_pow {T x : ℝ} (hT : 100 ≤ T) (hx0 : 0 ≤ x) (hx : x ≤ (T ^ 40)⁻¹) :
    ZeroEstimates.entropyScale x (T ^ 20) ≤ 2 * (T ^ 10)⁻¹ := by
  have hTPos : 0 < T := by linarith
  have hInvPowEq : (T ^ 40)⁻¹ = ((T ^ 20)⁻¹) ^ 2 := by rw [inv_pow, ← pow_mul]
  have hx2 : x ≤ 1 / 2 := by
    refine hx.trans ?_
    rw [inv_eq_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]
    have : (2 : ℝ) ≤ T ^ 40 := by
      calc (2 : ℝ) ≤ T := by linarith
        _ ≤ T ^ 40 := le_self_pow₀ (by linarith) (by norm_num)
    linarith
  have hsx : √x ≤ (T ^ 20)⁻¹ := by
    rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ (T ^ 20)⁻¹)]
    exact Real.sqrt_le_sqrt (hInvPowEq ▸ hx)
  have hb := ZeroEstimates.bin_entropy_le_three_mul_sqrt_of_le_half hx0 hx2
  have hxPowLeInv : x * T ^ 20 ≤ (T ^ 20)⁻¹ := by
    calc x * T ^ 20 ≤ (T ^ 40)⁻¹ * T ^ 20 := mul_le_mul_of_nonneg_right hx (by positivity)
      _ = (T ^ 20)⁻¹ := by field_simp
  unfold ZeroEstimates.entropyScale
  have key : Real.binEntropy x + x * T ^ 20 ≤ (2 * (T ^ 10)⁻¹) ^ 2 := by
    have : (2 * (T ^ 10)⁻¹) ^ 2 = 4 * (T ^ 20)⁻¹ := by
      rw [mul_pow, inv_pow, ← pow_mul] <;> norm_num
    rw [this]; linarith
  calc √(Real.binEntropy x + x * T ^ 20) ≤ √((2 * (T ^ 10)⁻¹) ^ 2) := Real.sqrt_le_sqrt key
    _ = 2 * (T ^ 10)⁻¹ := Real.sqrt_sq (by positivity)

end ZeroEstimates.Field.Quantitative2.GaloisApproximantBounds
