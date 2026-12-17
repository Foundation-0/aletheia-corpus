/- Reading edition
Relates exponential asymptotic rates of analytic functions to rational growth of
valuations, compares powers via their rates, and derives divisibility of quadratic forms
from asymptotic encodings.
-/

import P.MixedShimura.P.PackedStagesAndCenteredEmbeddings
import P.MixedShimura.T.ThetaValuationIntegrality
import P.Siegel.M.MonodromyCongruencesFromPhaseShifts
set_option autoImplicit false
noncomputable section
namespace MixedShimura2.Special2.OrbitCountingAndSpecialization
open Matrix Complex Siegel2 Filter Topology Metric
open Siegel2.AnalyticUniformization (Point3 sym ParameterFiberPair StepFiber IsEquivariantSheetCover upperHalf actFiber act5)
open Siegel2.FrobeniusProjectiveFiltration (integralHull integralClosureSubring baseKernel val intPolyEval ImportedModel SeparatedByPoints IsSaturated2 diagonalEqualizer HasPermutationExpansion)
open Siegel2.uniformHeightOrSubspace (AuxVar2 toFamily2 intToComplex IsCharacteristicCover placeDividesInt Control IsHeightBounded3 complexify2 shiftedRenamedPoly netParams IsFiniteUpToGroup IsUpperRayLift upperRay IsSpanQuotient upper_companion isAlgebraicAlongCurve hasExpAsymptotic IsAdaptedPoint reindex_finSuccEquiv_apply mem_closure_of_nat_mul_mem)
variable {g r M m n : ℕ}
open Siegel2.uniformHeightOrSubspace.R (isIntegralAnalytic_pow growth_pow)
open MixedShimura2.ValuationGaloisDescent (wt pp pairSupportIndicator)

theorem block_coordinate_of_weight_eq {L : ℕ} (hL : 0 < L) {a : AuxVar2 (g + r)} {o : UpperIndex r} (h : wt a = pairSupportIndicator o) : HasLinearLift L a :=
  ⟨o, 1, by rw [abs_one]; exact_mod_cast hL, fun j => by rw [Int.cast_one, one_mul, ← MixedShimura2.ValuationGaloisDescent.pairIndicator_cast_eq, ← h]; rfl⟩
theorem weight_single_eq_zero_or_single (i : SymplecticIndex (g + r)) : wt (Pi.single i 1 : AuxVar2 (g + r)) = 0 ∨
    ∃ p, i = e3 g r (.inr (.inr p)) ∧ wt (Pi.single i 1 : AuxVar2 (g + r)) = Pi.single p 1 := by
  by_cases h : ∃ p, i = e3 g r (.inr (.inr p))
  · obtain ⟨p, rfl⟩ := h
    exact .inr ⟨p, rfl, by ext j; simp [wt, Pi.single_apply]⟩
  · exact .inl (funext fun j => Pi.single_eq_of_ne (fun e => h ⟨j, e.symm⟩) _)
theorem place_divides_of_form_divisible {L : ℕ} (hL : 0 < L) (h2 : IsCoprime (2 : ℤ) L) {A : MatrixFamily (g + r) ℤ}
    (s : placeDividesInt L (Aᵀ * J (Fin (g + r)) ℤ + J (Fin (g + r)) ℤ * A)) (h : ∀ a, HasLinearLift L a → (L : ℤ) ∣ toFamily2 (A *ᵥ a) a) : placeDividesInt L A := by
  have hDvdDiff : ∀ a b, (L : ℤ) ∣ toFamily2 (A *ᵥ a) b - toFamily2 (A *ᵥ b) a := fun a b => by
    have : toFamily2 (A *ᵥ a) b - toFamily2 (A *ᵥ b) a = a ⬝ᵥ (Aᵀ * J (Fin (g + r)) ℤ + J (Fin (g + r)) ℤ * A) *ᵥ b := by
      rw [Siegel2.ValuationGaloisDescent.pairing_antisymm a, sub_neg_eq_add, toFamily2, toFamily2, add_mulVec, dotProduct_add, ← mulVec_mulVec, ← mulVec_mulVec,
        dotProduct_mulVec a Aᵀ, vecMul_transpose]
    rw [this]
    exact Finset.dvd_sum (s := Finset.univ) fun i _ =>
      (Finset.dvd_sum (s := Finset.univ) fun j _ => (s i j).mul_right (b j)).mul_left (a i)
  have l1 : ∀ i, HasLinearLift L (Pi.single i 1 : AuxVar2 (g + r)) := fun i => by
    rcases weight_single_eq_zero_or_single i with e | ⟨p, -, e⟩
    · exact block_coordinate_of_weight_eq (o := none) hL e
    · obtain ⟨o, ho⟩ := MixedShimura2.ValuationGaloisDescent.exists_pair_eq_single p; exact block_coordinate_of_weight_eq hL (e.trans ho.symm)
  have hPairSum : ∀ i j, i ≠ j → HasLinearLift L (Pi.single i 1 + Pi.single j 1 : AuxVar2 (g + r)) := fun i j hij => by
    rcases weight_single_eq_zero_or_single i with e | ⟨p, rfl, e⟩ <;> rcases weight_single_eq_zero_or_single j with e' | ⟨p', rfl, e'⟩
    · exact block_coordinate_of_weight_eq (o := none) hL (by rw [map_add, e, e', add_zero]; rfl)
    · obtain ⟨o, ho⟩ := MixedShimura2.ValuationGaloisDescent.exists_pair_eq_single p'; exact block_coordinate_of_weight_eq hL (by rw [map_add, e, e', zero_add, ho])
    · obtain ⟨o, ho⟩ := MixedShimura2.ValuationGaloisDescent.exists_pair_eq_single p; exact block_coordinate_of_weight_eq hL (by rw [map_add, e, e', add_zero, ho])
    · obtain ⟨o, ho⟩ := MixedShimura2.ValuationGaloisDescent.exists_pair_eq_single_add (i := p) (i' := p') fun e => hij (e ▸ rfl)
      exact block_coordinate_of_weight_eq hL (by rw [map_add, e, e', ho])
  have b : ∀ i j, (L : ℤ) ∣ toFamily2 (A *ᵥ Pi.single j 1) (Pi.single i 1) := fun i j => by
    by_cases e : j = i
    · rw [e]; exact h _ (l1 i)
    have k := dvd_add (dvd_sub (dvd_sub (h _ (hPairSum j i e)) (h _ (l1 i))) (h _ (l1 j))) (hDvdDiff (Pi.single j 1) (Pi.single i 1))
    refine h2.symm.dvd_of_dvd_mul_left ?_
    convert k using 1
    simp only [mulVec_add, Siegel2.ValuationGaloisDescent.pairing_add_left4, Siegel2.ValuationGaloisDescent.pairing_add_right2]
    ring
  intro i j
  have := Siegel2.ValuationGaloisDescent.dvd_of_dvd_symplectic_pairing (l := L) (d := A *ᵥ Pi.single j 1) (fun x => by
    rw [Siegel2.ValuationGaloisDescent.pairing_antisymm, dvd_neg, toFamily2, dotProduct_mulVec]
    refine Finset.dvd_sum (s := Finset.univ) fun i _ => Dvd.dvd.mul_right ?_ _
    have := b i j
    rwa [toFamily2, dotProduct_mulVec, dotProduct_single, mul_one] at this) i
  simpa using this

theorem encoded_implication_of_asymptotic (hA : ModularThetaTransformStatement) (H : ThetaTorsionAxiomsStatement) (lw : Lw g M) {c₀ : LayeredIndex g M} {τ : ℂ → CoordinateFamily (g + r)} {R : SubFamily (g + r)} {e L : ℕ}
    (hR : HasLocalProductExpansion M R) (sq : (R.1 - 1) * (R.1 - 1) = 0) (relativeMass : 0 < L) (hCoprime25 : IsCoprime (2 * M : ℤ) L)
    (hu : ∀ u ∈ upperHalf, τ u ∈ siegelBlockMatrices g r ∧ MixedShimura2.co M (τ u) (none, c₀) ≠ 0 ∧ τ (u + e) = act2 R.1 (τ u)) {s₀ ρ : ℚ} {μ k : ℤ} {D : ℕ}
    (hm : s₀ * e = μ) {a : AuxVar2 (g + r)} {η : AuxVar2 g} (hDPos4 : hasExpAsymptotic (fun u => hom_isSaturated_mono L c₀ (τ u) ((4 : ℤ) • a + (2 * L : ℤ) • toGeometricPoint3 η)) ρ)
    (e1 : D * ρ = k * s₀) : IsLevelCongruent L (R.1 - 1) (-2 * μ) a D k := by
  have M0 := pos_of_level_witness lw
  obtain ⟨q, hq⟩ : 4 ∣ M := Dvd.dvd.trans (by norm_num) lw.1
  obtain ⟨-, pm, κ, hκ⟩ := hA g r M lw c₀ R hR.1 fun a b => dvd_trans (by norm_num) (hR.2 a b)
  have hWtSubOne : ∀ x, wt ((R.1 - 1) *ᵥ x) = 0 := fun x => funext fun j => by
    rw [sub_mulVec, one_mulVec]; exact sub_eq_zero.2 (adjoint_mulVec_upper_coord (pm L) x j)
  obtain ⟨ν, hν⟩ : ∃ ν, R.1 = 1 + ν := ⟨R.1 - 1, by abel⟩
  rw [hν, add_sub_cancel_left] at sq hWtSubOne ⊢
  have up : ∀ n : ℕ, ∀ u ∈ upperHalf, u + n ∈ upperHalf := fun n u a => by
    change 0 < (u + n).im
    rw [add_im, natCast_im, add_zero]; exact a
  have it : ∀ (n : ℕ) x, ∀ u ∈ upperHalf, hom_isSaturated_mono L c₀ (τ u) x =
      (Special2.seq2 M ^ κ) ^ n * hom_isSaturated_mono L c₀ (τ (u + (n * e : ℕ))) (x + (n : ℤ) • ν *ᵥ x) := fun n x u a => by
    induction n with
    | zero => simp
    | succ n ih =>
      obtain ⟨b1, b2, hUpSpec⟩ := hu _ (up (n * e) u a)
      rw [ih, (hκ _ b1 b2 L relativeMass).1, ← hUpSpec, ← mul_assoc, ← pow_succ, hν]
      congr 2
      · congr 1; push_cast; ring
      · rw [add_mulVec, one_mulVec, mulVec_add, mulVec_smul, mulVec_mulVec, sq, zero_mulVec]
        push_cast; module
  have hPowEightMSqEqOne : Special2.seq2 M ^ (8 * M ^ 2) = 1 := Siegel2.uniformHeightOrSubspace.R.exp_pow_eq_one M0
  generalize hx : (4 : ℤ) • a + (2 * L : ℤ) • toGeometricPoint3 η = x at hDPos4
  have l1 : (L : ℂ) ≠ 0 := by exact_mod_cast relativeMass.ne'
  obtain ⟨c, hc⟩ := FrobeniusInputs.exp_asymptotic_shift_integrality (w := (4 * q ^ 2 * toFamily2 (ν *ᵥ x) x : ℤ) / L) (T := 8 * M ^ 2 * L * e) hDPos4 fun u a => by
    obtain ⟨b1, b2, -⟩ := hu _ (up (8 * M ^ 2 * L * e) u a)
    rw [it (8 * M ^ 2 * L) x u a, pow_right_comm, pow_mul, hPowEightMSqEqOne, one_pow, one_pow, one_mul,
      (MixedShimura2.ValuationGaloisDescent.truncated_block_and_nonvanishing H relativeMass.ne' b1 b2).1.change_support_weight_bound x (((M : ℤ) ^ 2) • pp (ν *ᵥ x)) (by rw [map_smul]; push_cast; module)
        (by rw [map_smul, hWtSubOne, smul_zero]), Siegel2.ValuationGaloisDescent.pairing_smul_left4, intToComplex]
    congr 2
    rw [hq]; push_cast; field_simp; ring
  have e3 : 8 * M ^ 2 * μ * L ^ 2 * k = D * (L * c - 4 * q ^ 2 * toFamily2 (ν *ᵥ x) x) := by
    have l1 : (L : ℚ) ≠ 0 := by positivity
    field_simp at hc
    rw [← Int.cast_inj (α := ℚ)]
    push_cast at hc ⊢
    linear_combination D * hc - 8 * M ^ 2 * L ^ 2 * e * e1 - 8 * M ^ 2 * L ^ 2 * k * hm
  refine ⟨4 * q ^ 2 * (8 * toFamily2 (ν *ᵥ a) (toGeometricPoint3 η) + 8 * toFamily2 (ν *ᵥ toGeometricPoint3 η) a + 4 * L * toFamily2 (ν *ᵥ toGeometricPoint3 η) (toGeometricPoint3 η)) - c,
    (2 * M) ^ 2, hCoprime25.pow_left, ?_⟩
  rw [← hx] at e3
  simp only [mulVec_add, mulVec_smul, Siegel2.ValuationGaloisDescent.pairing_add_left4, Siegel2.ValuationGaloisDescent.pairing_add_right2, Siegel2.ValuationGaloisDescent.pairing_smul_left4, Siegel2.ValuationGaloisDescent.pairing_smul_right4, hq] at e3 ⊢
  push_cast at e3 ⊢
  linear_combination -e3
theorem divides_form_of_two_implications {L D : ℕ} {N N' : MatrixFamily (g + r) ℤ} {s s' k : ℤ} {a : AuxVar2 (g + r)} (D_one_pos : 0 < D) (h : IsLevelCongruent L N s a D k)
    (h' : IsLevelCongruent L N' s' a D k) : (L : ℤ) ∣ toFamily2 ((s' • N - s • N') *ᵥ a) a := by
  obtain ⟨b, t, h1, h2⟩ := h
  obtain ⟨b', t', hBPrimeSpec, hTPrimeSpec⟩ := h'
  refine (h1.mul_left hBPrimeSpec).symm.dvd_of_dvd_mul_left ⟨t * s * b' - t' * s' * b, mul_left_cancel₀
    (show (D : ℤ) ≠ 0 by positivity) ?_⟩
  simp only [sub_mulVec, smul_mulVec, Siegel2.ValuationGaloisDescent.pairing_sub_left, Siegel2.ValuationGaloisDescent.pairing_smul_left4]
  linear_combination t * s * hTPrimeSpec - t' * s' * h2

section
variable {Γ : Type} [LinearOrderedCommGroupWithZero Γ] {γ x z : Γ} {ρ σ : ℚ}
def IsRationalPower (γ x : Γ) (ρ : ℚ) : Prop := ∃ (d : ℕ) (a : ℤ), 0 < d ∧ d * ρ = a ∧ x ^ d = γ ^ a
theorem pow_eq_iff_growth_rates (h0 : 0 < γ) (h1 : γ ≠ 1) (hx : IsRationalPower γ x ρ) (hz : IsRationalPower γ z σ) (D : ℕ) (k : ℤ) :
    x ^ D = z ^ k ↔ D * ρ = k * σ := by
  obtain ⟨d, a, d0, e1, e2⟩ := hx
  obtain ⟨d', a', hDPrimePos, f1, f2⟩ := hz
  have p1 : (x ^ D) ^ (d * d') = γ ^ (a * (D * d' : ℕ)) := by
    rw [_root_.zpow_mul, ← e2, _root_.zpow_natCast, ← pow_mul, ← pow_mul]; congr 1; ring
  have p2 : (z ^ k) ^ (d * d') = γ ^ (a' * (k * d)) := by
    rw [_root_.zpow_mul, ← f2, ← _root_.zpow_natCast (z ^ k), ← _root_.zpow_natCast z, ← _root_.zpow_mul,
      ← _root_.zpow_mul]
    congr 1; push_cast; ring
  rw [← pow_left_inj₀ zero_le zero_le (mul_pos d0 hDPrimePos).ne', p1, p2, (zpow_right_injective₀ h0 h1).eq_iff,
    ← Int.cast_inj (α := ℚ)]
  push_cast
  rw [← e1, ← f1, ← mul_right_inj' (show (d : ℚ) * d' ≠ 0 by positivity) (b := D * ρ)]
  constructor <;> intro h <;> linear_combination h
theorem section_growth_sub_of_pow_mul (h0 : 0 < γ) {E : ℕ} (h : IsRationalPower γ (γ ^ E * x) ρ) : IsRationalPower γ x (ρ - E) := by
  obtain ⟨d, a, d0, e1, e2⟩ := h
  refine ⟨d, a - (E * d : ℕ), d0, by push_cast; linear_combination e1, ?_⟩
  rw [zpow_sub₀ h0.ne', ← e2, mul_pow, ← pow_mul, zpow_natCast, mul_div_cancel_left₀ _ (pow_ne_zero _ h0.ne')]
end
theorem section_growth_of_exp_asymptotic {s : ℝ} {y : Fin n → ℂ} {u₀ : ℂ} {O : ValuationSubring ℂ} (o : IsAdaptedPoint s y u₀ O) {f w : ℂ → ℂ} (hw : isAlgebraicAlongCurve s y w)
    (hWOne : hasExpAsymptotic w 1) (h : isAlgebraicAlongCurve s y f) {ρ : ℚ} (h0 : 0 ≤ ρ) (a : hasExpAsymptotic f ρ) : IsRationalPower (O.valuation (w u₀)) (O.valuation (f u₀)) ρ := by
  obtain ⟨k, hk⟩ := Int.eq_ofNat_of_zero_le (Rat.num_nonneg.2 h0)
  have e : (ρ.den : ℚ) * ρ = k * 1 := by rw [Rat.den_mul_eq_num, hk]; simp
  refine ⟨ρ.den, k, ρ.pos, by simpa using e, ?_⟩
  rw [zpow_natCast, ← map_pow, ← map_pow]
  exact le_antisymm ((o.2.2 _ _ _ _ (isIntegralAnalytic_pow h _) (isIntegralAnalytic_pow hw _) (growth_pow a _) (growth_pow hWOne _)).2 e.ge)
    ((o.2.2 _ _ _ _ (isIntegralAnalytic_pow hw _) (isIntegralAnalytic_pow h _) (growth_pow hWOne _) (growth_pow a _)).2 e.le)
theorem exp_asymptotic_sub_of_scaled {s : ℝ} (hs : 0 < s) {f : ℂ → ℂ} {E : ℕ} {ρ : ℚ} (h : hasExpAsymptotic (fun u => (s * ex u) ^ E * f u) ρ) :
    hasExpAsymptotic f (ρ - E) := by
  obtain ⟨c, c0, h⟩ := h
  have s0 : (s : ℂ) ^ E ≠ 0 := pow_ne_zero _ (ofReal_ne_zero.2 hs.ne')
  refine ⟨c / s ^ E, div_ne_zero c0 s0, (h.div_const _).congr fun u => ?_⟩
  have e : ex (ρ * u) = ex u ^ E * ex ((ρ - E : ℚ) * u) := by
    rw [FrobeniusInputs.ex_pow_eq_ex_mul, ← FrobeniusInputs.ex_add]; congr 1; push_cast; ring
  have a := pow_ne_zero E (FrobeniusInputs.ex_ne_zero u)
  have b := FrobeniusInputs.ex_ne_zero ((ρ - E : ℚ) * u)
  beta_reduce
  rw [e, mul_pow]
  generalize ex ((ρ - E : ℚ) * u) = B at b
  generalize ex u ^ E = A at a
  generalize (s : ℂ) ^ E = C at s0
  field_simp
end MixedShimura2.Special2.OrbitCountingAndSpecialization
