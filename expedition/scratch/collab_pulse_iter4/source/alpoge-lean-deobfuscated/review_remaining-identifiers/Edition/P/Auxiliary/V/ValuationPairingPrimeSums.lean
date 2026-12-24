/- Reading edition
Defines an auxiliary pairing as a finite sum over primes of local valuation pairings and
proves vanishing, finiteness of support, and Lipschitz and size bounds involving log|u|.
-/

module

public import P.Auxiliary.A.AdjustedDegreeDefectEstimates
public import P.Auxiliary.P.PrimeLogValuationSum
import P.Auxiliary.C.CenteredFiltrationDistanceSplitting

@[expose] public section

open Filter Topology
open scoped NNReal BigOperators
noncomputable section

namespace AuxiliaryTheory
open MetricCone CompleteCATZeroSpace

namespace IndexSet
variable {𝔏 : Type} [CompleteValuedLattice 𝔏] (v : IndexSet 𝔏)

theorem busemann_zero_left (n : v.T.toMeasuredLattice.X) : v.b 0 n = 0 := by
  have h := v.busemann_smul_shift 0 0 0 n
  rwa [Filtration2.translate_zero, MetricCone.zero_smul2, NNReal.coe_zero, zero_mul] at h

theorem center_dist_le (y y' : Filtration2 𝔏) : dist (v.nu2 y) (v.nu2 y') ≤ dist y y' :=
  (v.center_properties y y').1.trans (Filtration2.dist_truncation_le v.mass_eq_one y y')

private theorem abs_pairing_sub_le_norm_mul_dist (y z z' : Filtration2 𝔏) :
    |v.b y (v.nu2 z) - v.b y (v.nu2 z')| ≤ norm2 y * dist z z' := by
  have h := (v.center_properties y 0).2.2.2.2 (v.nu2 z) (v.nu2 z') (v.center_properties z z).2.1
    (v.center_properties z' z').2.1
  rw [v.busemann_zero_left, v.busemann_zero_left, sub_zero, sub_zero] at h
  exact h.trans (mul_le_mul (Filtration2.dist_truncation_le v.mass_eq_one y 0) (v.center_dist_le z z') dist_nonneg
    dist_nonneg)

theorem busemann_center_sub_le (y y' z z' : Filtration2 𝔏) :
    v.b y (v.nu2 z) - v.b y' (v.nu2 z') ≤ dist y y' * norm2 z + norm2 y' * dist z z' := by
  have h₁ := (v.center_properties y y').2.2.2.2 (v.nu2 z) ImportedChain.o (v.center_properties z z).2.1 v.height_origin
  rw [v.busemann_origin, v.busemann_origin, sub_zero, sub_zero, v.dist_center_origin] at h₁
  have h₂ := (le_abs_self _).trans (v.abs_pairing_sub_le_norm_mul_dist y' z z')
  have h₃ : dist y.center2 y'.center2 * norm2 z.center2 ≤ dist y y' * norm2 z :=
    mul_le_mul (Filtration2.dist_truncation_le v.mass_eq_one y y') (Filtration2.norm_truncation_le v.mass_eq_one z) (MetricCone.normOf_nonneg _)
      dist_nonneg
  linarith [(le_abs_self _).trans h₁]

end IndexSet

namespace ArithmeticModel
variable {A : ArithmeticModel}

theorem local_pairing_zero_of_valuation_zero {ℓ : Nat.Primes} {u : ℤ} (h : padicValInt ℓ u = 0) (y z : A.M.F) :
    A.localValuationPairing ℓ u y z = 0 := by
  rw [localValuationPairing, h, Nat.cast_zero, ((A.pl ℓ).center_properties z z).2.2.2.1, (A.pl ℓ).busemann_origin, mul_zero]

private theorem finite_support_localValuationPairing (u : ℤ) (y z : A.M.F) :
    (Function.support fun ℓ => A.localValuationPairing ℓ u y z).Finite := by
  refine (u.natAbs.primeFactors.finite_toSet.preimage Subtype.val_injective.injOn).subset
    fun ℓ hℓ => ?_
  have hWitness : padicValNat ℓ u.natAbs ≠ 0 := fun h => hℓ (local_pairing_zero_of_valuation_zero h y z)
  exact Nat.mem_primeFactors.2 ⟨ℓ.2, dvd_of_one_le_padicValNat (by omega),
    fun h => hWitness (by rw [h, padicValNat_zero_right])⟩

theorem has_sum_local_valuation_pairing (u : ℤ) (y z : A.M.F) :
    HasSum (fun ℓ => A.localValuationPairing ℓ u y z) (A.valuationPairingSum u y z) := by
  rw [valuationPairingSum, finsum_eq_sum _ (finite_support_localValuationPairing u y z)]
  exact hasSum_sum_of_ne_finset_zero fun ℓ hℓ => by simpa using hℓ

private theorem abs_hasSum_le_of_abs_le {f g : Nat.Primes → ℝ} {a b : ℝ} (hf : HasSum f a)
    (hg : HasSum g b) (h : ∀ ℓ, |f ℓ| ≤ g ℓ) : |a| ≤ b :=
  abs_le.2 ⟨hasSum_le (fun ℓ => (neg_le_neg (h ℓ)).trans (neg_abs_le (f ℓ))) hg.neg hf,
    hasSum_le (fun ℓ => (le_abs_self _).trans (h ℓ)) hf hg⟩

theorem valuation_pairing_sub_le (u : ℤ) (y y' z z' : A.M.F) :
    A.valuationPairingSum u y z - A.valuationPairingSum u y' z' ≤
      Real.log |(u : ℝ)| * (dist y y' * norm2 z + norm2 y' * dist z z') := by
  refine hasSum_le (fun ℓ => ?_) ((has_sum_local_valuation_pairing u y z).sub (has_sum_local_valuation_pairing u y' z'))
    ((hasSum_log_mul_padicValInt u).mul_right _)
  have hl : 0 ≤ Real.log ℓ := Real.log_nonneg (by exact_mod_cast ℓ.2.one_lt.le)
  have h := (A.pl ℓ).busemann_center_sub_le y y' ((padicValInt ℓ u : ℝ≥0) • z)
    ((padicValInt ℓ u : ℝ≥0) • z')
  rw [MetricCone.normOf_smul, MetricCone.dist_smul_smul] at h
  simp only [localValuationPairing, ← mul_sub, mul_assoc]
  refine mul_le_mul_of_nonneg_left (h.trans_eq ?_) hl
  push_cast
  ring

theorem valuation_pairing_zero_left (u : ℤ) (z : A.M.F) : A.valuationPairingSum u 0 z = 0 := by
  simp only [valuationPairingSum, localValuationPairing, IndexSet.busemann_zero_left, mul_zero, finsum_zero]

theorem abs_valuation_pairing_le (u : ℤ) (y z : A.M.F) :
    |A.valuationPairingSum u y z| ≤ Real.log |(u : ℝ)| * (norm2 y * norm2 z) := by
  have h₁ := valuation_pairing_sub_le u y 0 z z
  have h₂ := valuation_pairing_sub_le u 0 y z z
  rw [valuation_pairing_zero_left, sub_zero] at h₁
  rw [valuation_pairing_zero_left, dist_comm (0 : A.M.F)] at h₂
  simp only [dist_self, mul_zero, add_zero, MetricCone.normOf_zero] at h₁ h₂
  change _ ≤ Real.log |(u : ℝ)| * (norm2 y * norm2 z) at h₁ h₂
  exact abs_le.2 ⟨by linarith, h₁⟩

theorem valuation_pairing_mul_pow_diff_le {v' u : ℤ} (hWitness : v' ≠ 0) (hu : u ≠ 0) (r : ℕ) (y z w : A.M.F) :
    |A.valuationPairingSum (v' * u ^ r) y z - A.valuationPairingSum u y w| ≤
      Real.log |(v' : ℝ)| * (norm2 y * norm2 z) +
        Real.log |(u : ℝ)| * (norm2 y * dist w ((r : ℝ≥0) • z)) := by
  refine abs_hasSum_le_of_abs_le ((has_sum_local_valuation_pairing _ y z).sub (has_sum_local_valuation_pairing u y w))
    (((hasSum_log_mul_padicValInt v').mul_right _).add ((hasSum_log_mul_padicValInt u).mul_right _))
    fun ℓ => ?_
  have : Fact (ℓ : ℕ).Prime := ⟨ℓ.2⟩
  have hl : 0 ≤ Real.log ℓ := Real.log_nonneg (by exact_mod_cast ℓ.2.one_lt.le)
  have hk : padicValInt ℓ (v' * u ^ r) = padicValInt ℓ v' + r * padicValInt ℓ u := by
    rw [padicValInt.mul hWitness (pow_ne_zero r hu), padicValInt, padicValInt, Int.natAbs_pow,
      padicValNat.pow]
    rfl
  set a := padicValInt ℓ v'
  set c := padicValInt ℓ u
  have e : ((r * c : ℕ) : ℝ≥0) • z = (c : ℝ≥0) • (r : ℝ≥0) • z := by
    rw [← mul_smul, Nat.cast_mul, mul_comm]
  have hd : dist (((a + r * c : ℕ) : ℝ≥0) • z) ((c : ℝ≥0) • w) ≤
      a * norm2 z + c * dist w ((r : ℝ≥0) • z) := by
    refine (dist_triangle _ (((r * c : ℕ) : ℝ≥0) • z) _).trans_eq ?_
    rw [MetricCone.dist_scale, e, MetricCone.dist_smul_smul, dist_comm w]
    push_cast
    rw [add_sub_cancel_right, abs_of_nonneg (by positivity)]
    rfl
  simp only [localValuationPairing, hk, ← mul_sub, abs_mul, abs_of_nonneg hl]
  calc _ ≤ Real.log ℓ * (norm2 y * (a * norm2 z + c * dist w ((r : ℝ≥0) • z))) :=
        mul_le_mul_of_nonneg_left (((A.pl ℓ).abs_pairing_sub_le_norm_mul_dist y _ _).trans
          (mul_le_mul_of_nonneg_left hd (MetricCone.normOf_nonneg _))) hl
    _ = _ := by ring

end ArithmeticModel

end AuxiliaryTheory
