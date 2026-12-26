/- Reading edition
Defines a cone over a finite set of primes from residue-weighted equivariant pieces.
Bounds its support weight from above. Combines norm and pairing estimates to bound its
weighted support sum from below.
-/

module
public import P.AuxiliaryBounds.R.ResidueQuotientMixtureBounds
public import P.AuxiliaryBounds.P.PrimeIndexedLocalPoints

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

open scoped NNReal BigOperators
noncomputable section
namespace ZeroEstimates
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates AuxiliaryTheory.MetricCone

variable (w : Setup2) {σ : Type} [Fintype σ] [DecidableEq σ] {q Ω v : σ → ℕ} [∀ α, NeZero (q α)]
  [∀ α, NeZero (v α)]

def primeSieveCone (Ps : Finset Nat.Primes) (X : ∀ α, SampleDomain → ZMod (q α)) (s : Nat.Primes → σ → ℝ≥0) :
    ArithmeticModel.LocalPointData w.A :=
  restrictedLocalPointData Ps fun P => mixRows w.A.toEquivariantModel (fun α => residueQuotientPair P (Ω α) (v α) (X α)) (s P)

theorem supportWeight_sieveCone_le (hq : ∀ α, q α = Ω α * v α) {X : ∀ α, SampleDomain → ZMod (q α)}
    (hX : Uniform2 fun ω α => X α ω) (Ps : Finset Nat.Primes) (s : Nat.Primes → σ → ℝ≥0) (radius7 : Nat.Primes → ℝ)
    (hs : ∀ P α, (s P α : ℝ) ≤ radius7 P) {z : ℝ} (hz : ∀ α, Real.log (q α) ≤ z) :
    supportWeight (primeSieveCone w (Ω := Ω) (v := v) Ps X s) ≤
      ∑ P ∈ Ps, Real.log P * (radius7 P * Real.sqrt (Fintype.card σ * z)) := by
  unfold primeSieveCone
  refine restricted_local_height_le_sum_log_mul _ _ fun P hP => ?_
  have h1 := dist_mixture_sq_le w hq hX P (s P) (hs P) hz
  rw [(w.A.pl P).dist_center_origin] at h1
  have h2 : norm2 (mixRows w.A.toEquivariantModel (fun α => residueQuotientPair P (Ω α) (v α) (X α)) (s P)).center2 ≤
      |radius7 P| * Real.sqrt (Fintype.card σ * z) := by
    have h3 := Real.abs_le_sqrt (h := h1)
    rw [mul_assoc, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq_eq_abs] at h3
    exact le_trans (le_abs_self _) h3
  rcases isEmpty_or_nonempty σ with he | hNonzero
  · have h0 : (Fintype.card σ : ℝ) = 0 := by simp
    rw [h0, zero_mul, Real.sqrt_zero, mul_zero] at h2 ⊢
    exact h2
  · obtain ⟨α₀⟩ := hNonzero
    have hM : 0 ≤ radius7 P := le_trans (NNReal.coe_nonneg _) (hs P α₀)
    rwa [abs_of_nonneg hM] at h2

theorem weightedSupport_sieveCone_ge (hq : ∀ α, q α = Ω α * v α) (S : ∀ α, (SampleDomain → ZMod (q α)) → w.A.M.F)
    (hS : ∀ α, Eqv (S α)) (hS0 : ∀ α X, Uniform2 X → (S α X).mean2 = 0) {X : ∀ α, SampleDomain → ZMod (q α)}
    (hX : Uniform2 fun ω α => X α ω) (Ps : Finset Nat.Primes) (s : Nat.Primes → σ → ℝ≥0)
    (radius7 : Nat.Primes → ℝ≥0) (hs : ∀ P α, s P α ≤ radius7 P) (r : ℕ) (hr : 1 ≤ r) {T τ σ₀ κ₁ κ₂ : ℝ}
    (hT : ∀ P ∈ Ps, ∀ α, Real.log ((P : ℕ) * q α) ≤ T) (hτ : ∀ P ∈ Ps, ∀ α, (P : ℝ) / Ω α ≤ τ)
    (hTauLe18 : τ ≤ 1 / 4) (hnorm : ∀ α, norm2 (S α (X α)) ≤ 2 * √T)
    (hshift : ∀ P ∈ Ps, ∀ α (Δ : Type) [Fintype Δ] (Z : SampleDomain → Δ) (κ : Δ → ℤ), Indep (X α) Z → Loc Z →
      H Z ≤ (2 * r : ℕ) * Real.log P → (∀ c, 0 ≤ κ c ∧ κ c < P) →
      dist (S α (shift2 (X α) (κ ∘ Z)) ⊞₂ partitionValue w.A.toEquivariantModel Z) (S α (X α) ⊞₂ partitionValue w.A.toEquivariantModel Z) ≤ σ₀)
    (hpos : ∀ α (Δ : Type) (Z : SampleDomain → Δ), Loc Z → H Z ≤ T → -κ₁ ≤ pairing2 (S α (X α)) (partitionValue w.A.toEquivariantModel Z))
    (hRemainderLe : ∀ α, pairing2 (S α (X α)) (partitionValue w.A.toEquivariantModel (digitQuotient (Ω α) (v α) (X α))) ≤ κ₂) :
    weightedSum8 (primeSieveCone w (Ω := Ω) (v := v) Ps X s) (coneSum Finset.univ (fun α => S α (X α)) ⊞₂
             ((2 * r : ℕ) : ℝ≥0) • partitionValue w.A.toEquivariantModel (fun ω α => digitQuotient (Ω α) (v α) (X α) ω)) -
        2 * weightedSum8 (primeSieveCone w (Ω := Ω) (v := v) Ps X s)
          ((r : ℝ≥0) • partitionValue w.A.toEquivariantModel (fun ω α => digitQuotient (Ω α) (v α) (X α) ω)) ≤
      ∑ P ∈ Ps, Real.log P * (∑ α, (s P α : ℝ) * Real.log P +
        radius7 P * (Fintype.card σ * (κ₂ + 2 * κ₁ + 4 * T / (2 * r : ℕ) +
          10 * (2 * r : ℕ) * T * (σ₀ + 2 * entropyScale (2 * τ) T))) +
        2 * norm2 (coneSum Finset.univ (fun α => S α (X α)) ⊞₂
          ((2 * r : ℕ) : ℝ≥0) • partitionValue w.A.toEquivariantModel (fun ω α => digitQuotient (Ω α) (v α) (X α) ω)).center2) := by
  classical
  unfold weightedSum8 primeSieveCone
  rw [supp_restricted_local_point_data, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_le_sum fun P hP => ?_
  rw [restricted_local_point_data_apply_of_mem _ hP]
  set t : σ → ℝ≥0 := fun α => s P α / radius7 P with htDef2
  have hst : s P = radius7 P • t := by
    funext α
    simp only [htDef2, Pi.smul_apply, smul_eq_mul]
    rcases eq_or_ne (radius7 P) 0 with h0 | h0
    · have h := hs P α
      rw [h0] at h ⊢
      simpa using le_antisymm h zero_le
    · rw [mul_div_cancel₀ _ h0]
  have hTLeOne : ∀ α, t α ≤ 1 := fun α => div_le_one_of_le₀ (hs P α) zero_le
  have hBound := b_mixture_combined_bound w hq S hS hS0 hX P (s P) t (radius7 P) hst hTLeOne r hr (hT P hP) (hτ P hP) hTauLe18 hnorm
    (hshift P hP) hpos hRemainderLe
  have hEstimate := mul_sum_log_le_b w hq hX P (s P) (r : ℝ≥0)
  have hLogNonneg : 0 ≤ Real.log P := Real.log_nonneg (by exact_mod_cast P.2.one_lt.le)
  have e : ∑ α, (s P α : ℝ) * (Real.log P + (2 * r : ℕ) * Real.log (v α)) =
      ∑ α, (s P α : ℝ) * Real.log P + 2 * ((r : ℝ≥0) : ℝ) * ∑ α, (s P α : ℝ) * Real.log (v α) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun α _ => ?_
    push_cast
    ring
  rw [e] at hBound
  have h1 := mul_le_mul_of_nonneg_left hBound hLogNonneg
  have h2 := mul_le_mul_of_nonneg_left hEstimate hLogNonneg
  nlinarith [h1, h2]

end ZeroEstimates
