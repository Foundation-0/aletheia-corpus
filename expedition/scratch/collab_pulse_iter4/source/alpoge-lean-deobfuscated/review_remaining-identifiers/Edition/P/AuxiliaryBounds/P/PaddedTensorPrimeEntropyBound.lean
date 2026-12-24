/- Reading edition
Bounds a sum over small primes of weighted partition contributions from a nondegenerate
padded tensor by the sum of log P times the supremal weight times the square root of the
coordinate count times z.
-/

module
public import P.AuxiliaryBounds.P.PrimeSieveConeEstimates
public import P.AuxiliaryBounds.M.ModularSplittingResidueQuotient
public import P.AuxiliaryBounds.B.BoxSumReindexingLemmas

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

open scoped NNReal BigOperators
namespace ZeroEstimates
namespace EntropyNormBounds
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates AuxiliaryTheory.MetricCone

theorem padded_partition_entropy_sum_le (w : Setup2) {σ : Type} [Fintype σ] [DecidableEq σ] {N commonModulus : ℕ} [NeZero commonModulus]
    (Ω : σ → ℕ) (hOmegaDvdModulus : ∀ α, Ω α ∣ commonModulus) (hOneLeOmega : ∀ α, 1 ≤ Ω α) {T z : ℝ} (hT : 100 ≤ T)
    (hTPowLeOmega : ∀ α, T ^ 41 ≤ (Ω α : ℝ)) (Ps : Finset Nat.Primes) (hPs : ∀ P ∈ Ps, (P : ℝ) ≤ T)
    (hLogModulusLeZ : Real.log commonModulus ≤ z) (hzLeT : z ≤ T)
    (inputs2 : σ × Fin N → SampleDomain → ZMod commonModulus) (hInputsNondeg : Uniform2 fun ω k => inputs2 k ω) (S : σ → (SampleDomain → ZMod commonModulus) → w.A.M.F)
    (hSEqv : ∀ α, Eqv (S α)) (hFirstMomentZero10 : ∀ α X, Uniform2 X → (S α X).mean2 = 0)
    (hnorm : ∀ α X, Uniform2 X → norm2 (S α X) ≤ 2 * Real.sqrt (2 * T))
    (hshift : ∀ α X, Uniform2 X → ∀ (Δ : Type) [Fintype Δ] (Z : SampleDomain → Δ) (κ : Δ → ℤ), Indep X Z → Loc Z →
        H Z ≤ T ^ 10 → (∀ d, |(κ d : ℝ)| ≤ T) →
        dist (S α (shift2 X (κ ∘ Z)) ⊞₂ partitionValue w.A.toEquivariantModel Z) (S α X ⊞₂ partitionValue w.A.toEquivariantModel Z) ≤ (T ^ 20)⁻¹)
    (hpos : ∀ α X, Uniform2 X → ∀ (Δ : Type) (Z : SampleDomain → Δ), Loc Z → H Z ≤ T ^ 10 →
        -(T ^ 20)⁻¹ ≤ pairing2 (S α X) (partitionValue w.A.toEquivariantModel Z))
    (hRemainderLe : ∀ α X, Uniform2 X → pairing2 (S α X) (partitionValue w.A.toEquivariantModel (fun ω => (X ω).val / Ω α)) ≤ (T ^ 20)⁻¹)
    (s : σ → Nat.Primes → ℝ) (radius7 : Nat.Primes → ℝ) (hs0 : ∀ α P, 0 ≤ s α P)
    (hSLeSupWeight : ∀ α P, s α P ≤ radius7 P) (hSupWeightNonneg2 : ∀ P, 0 ≤ radius7 P) :
    weightedSum8 (restrictedLocalPointData Ps (fun P => coneSum Finset.univ fun k : σ × Fin N =>
             (s k.1 P).toNNReal • partitionValue w.A.toEquivariantModel
               (fun ω => (((inputs2 k ω).val : ZMod (P : ℕ)), (inputs2 k ω).val / Ω k.1, (0 : Fin 1)))))
        (coneSum Finset.univ (fun k : σ × Fin N => S k.1 (inputs2 k)) ⊞₂
          (2 * (⌈T ^ 3⌉₊ : ℝ≥0)) • partitionValue w.A.toEquivariantModel (fun ω (k : σ × Fin N) => (inputs2 k ω).val / Ω k.1)) -
      2 * weightedSum8 (restrictedLocalPointData Ps (fun P => coneSum Finset.univ fun k : σ × Fin N =>
          (s k.1 P).toNNReal • partitionValue w.A.toEquivariantModel
            (fun ω => (((inputs2 k ω).val : ZMod (P : ℕ)), (inputs2 k ω).val / Ω k.1, (0 : Fin 1)))))
        ((⌈T ^ 3⌉₊ : ℝ≥0) • partitionValue w.A.toEquivariantModel (fun ω (k : σ × Fin N) => (inputs2 k ω).val / Ω k.1)) ≤
      ∑ P ∈ Ps, Real.log P *
        (∑ copyIndex2 : σ × Fin N, s copyIndex2.1 P * Real.log P + radius7 P * (Fintype.card (σ × Fin N) *
          (3 * (T ^ 20)⁻¹ + 4 * (2 * T) / (2 * ⌈T ^ 3⌉₊ : ℕ) + 10 * (2 * ⌈T ^ 3⌉₊ : ℕ) * (2 * T) *
            ((T ^ 20)⁻¹ + 2 * entropyScale (2 * (T ^ 40)⁻¹) (2 * T)))) +
          2 * norm2 (coneSum Finset.univ (fun k : σ × Fin N => S k.1 (inputs2 k)) ⊞₂
            (2 * (⌈T ^ 3⌉₊ : ℝ≥0)) • partitionValue w.A.toEquivariantModel
              (fun ω (k : σ × Fin N) => (inputs2 k ω).val / Ω k.1)).center2) ∧
    supportWeight (restrictedLocalPointData Ps (fun P => coneSum Finset.univ fun k : σ × Fin N =>
          (s k.1 P).toNNReal • partitionValue w.A.toEquivariantModel
            (fun ω => (((inputs2 k ω).val : ZMod (P : ℕ)), (inputs2 k ω).val / Ω k.1, (0 : Fin 1))))) ≤
      ∑ P ∈ Ps, Real.log P * (radius7 P * Real.sqrt (Fintype.card (σ × Fin N) * z)) := by
  have hTPos : (0 : ℝ) < T := by linarith
  have hOneLeT : (1 : ℝ) ≤ T := by linarith
  have hqv : ∀ k : σ × Fin N, commonModulus = Ω k.1 * (commonModulus / Ω k.1) := fun k => (Nat.mul_div_cancel' (hOmegaDvdModulus k.1)).symm
  have hQuotNeZero : ∀ k : σ × Fin N, NeZero (commonModulus / Ω k.1) := fun k =>
    ⟨Nat.pos_iff_ne_zero.mp (Nat.div_pos (Nat.le_of_dvd (NeZero.pos commonModulus) (hOmegaDvdModulus k.1)) (hOneLeOmega k.1))⟩
  have hPsBoxSum : restrictedLocalPointData Ps (fun P => coneSum Finset.univ fun k : σ × Fin N =>
      (s k.1 P).toNNReal • partitionValue w.A.toEquivariantModel
        (fun ω => (((inputs2 k ω).val : ZMod (P : ℕ)), (inputs2 k ω).val / Ω k.1, (0 : Fin 1)))) =
      primeSieveCone w (Ω := fun k : σ × Fin N => Ω k.1) (v := fun k => commonModulus / Ω k.1) Ps inputs2
        (fun P k => (s k.1 P).toNNReal) := by
    simp only [primeSieveCone, mixRows]
    congr 1
    funext P
    congr 1
    funext k
    congr 1
    exact partition_trivial_eq_residueQuotient _ _ (hqv k) (inputs2 k)
  have hlt : ∀ (α : σ) (x : ZMod commonModulus), x.val / Ω α < commonModulus / Ω α := fun α x =>
    Nat.div_lt_div_of_lt_of_dvd (hOmegaDvdModulus α) (ZMod.val_lt x)
  have hPartDivEq : ∀ (X : SampleDomain → ZMod commonModulus) (α : σ), partitionValue w.A.toEquivariantModel (fun ω => (X ω).val / Ω α) =
      partitionValue w.A.toEquivariantModel (digitQuotient (Ω α) (commonModulus / Ω α) X) := by
    intro X α
    apply partitionElement_eq_of_refines
    · intro ω ω' h
      simp only [digitQuotient] at h
      have := congrArg ZMod.val h
      rwa [ZMod.val_cast_of_lt (hlt α (X ω)), ZMod.val_cast_of_lt (hlt α (X ω'))] at this
    · intro ω ω' h
      simp only [digitQuotient, h]
  have hPartTensorDivEq : partitionValue w.A.toEquivariantModel (fun ω (k : σ × Fin N) => (inputs2 k ω).val / Ω k.1) =
      partitionValue w.A.toEquivariantModel (fun ω (k : σ × Fin N) => digitQuotient (Ω k.1) (commonModulus / Ω k.1) (inputs2 k) ω) := by
    apply partitionElement_eq_of_refines
    · intro ω ω' h
      funext k
      have h' := congrFun h k
      simp only [digitQuotient] at h'
      have := congrArg ZMod.val h'
      rwa [ZMod.val_cast_of_lt (hlt k.1 (inputs2 k ω)), ZMod.val_cast_of_lt (hlt k.1 (inputs2 k ω'))] at this
    · intro ω ω' h
      funext k
      simp only [digitQuotient, congrFun h k]
  refine ⟨?_, ?_⟩
  · have hr1 : 1 ≤ ⌈T ^ 3⌉₊ := Nat.one_le_iff_ne_zero.mpr (by positivity)
    have hLogPLeT : ∀ P ∈ Ps, Real.log (P : ℕ) ≤ T := fun P hP => by
      have hP0 : (0 : ℝ) < ((P : ℕ) : ℝ) := by exact_mod_cast P.2.pos
      linarith [Real.log_le_sub_one_of_pos hP0, hPs P hP]
    have hTwoCeilMulTLe : ((2 * ⌈T ^ 3⌉₊ : ℕ) : ℝ) * T ≤ T ^ 10 := by
      push_cast
      have hOneLeTCube : (1 : ℝ) ≤ T ^ 3 := one_le_pow₀ hOneLeT
      have hCeilTCubeLe : (⌈T ^ 3⌉₊ : ℝ) ≤ T ^ 3 + 1 := (Nat.ceil_lt_add_one (by positivity)).le
      calc 2 * (⌈T ^ 3⌉₊ : ℝ) * T ≤ 2 * (2 * T ^ 3) * T := by gcongr; linarith
        _ = 4 * T ^ 4 := by ring
        _ ≤ T * T ^ 4 := by gcongr; linarith
        _ = T ^ 5 := by ring
        _ ≤ T ^ 10 := pow_le_pow_right₀ hOneLeT (by norm_num)
    have hTwoTLeTPowTen : 2 * T ≤ T ^ 10 := by
      calc 2 * T ≤ T * T := mul_le_mul_of_nonneg_right (by linarith) hTPos.le
        _ = T ^ 2 := by ring
        _ ≤ T ^ 10 := pow_le_pow_right₀ hOneLeT (by norm_num)
    have key := weightedSupport_sieveCone_ge w (σ := σ × Fin N) (q := fun _ => commonModulus) (Ω := fun k => Ω k.1)
      (v := fun k => commonModulus / Ω k.1) hqv (fun k => S k.1) (fun k => hSEqv k.1)
      (fun k X hX => hFirstMomentZero10 k.1 X hX) hInputsNondeg Ps (fun P k => (s k.1 P).toNNReal)
      (fun P => (radius7 P).toNNReal) (fun P k => Real.toNNReal_le_toNNReal (hSLeSupWeight k.1 P)) ⌈T ^ 3⌉₊ hr1
      (T := 2 * T) (τ := (T ^ 40)⁻¹) (σ₀ := (T ^ 20)⁻¹) (κ₁ := (T ^ 20)⁻¹) (κ₂ := (T ^ 20)⁻¹)
      (fun P hP k => by
        have hP0 : (0 : ℝ) < ((P : ℕ) : ℝ) := by exact_mod_cast P.2.pos
        have hModPos : (0 : ℝ) < (commonModulus : ℝ) := by exact_mod_cast NeZero.pos commonModulus
        rw [Real.log_mul hP0.ne' hModPos.ne']
        linarith [hLogPLeT P hP])
      (fun P hP k => by
        rw [div_le_iff₀ (by linarith [hTPowLeOmega k.1, pow_pos hTPos 41]), ← div_eq_inv_mul,
          le_div_iff₀ (pow_pos hTPos 40)]
        calc (P : ℝ) * T ^ 40 ≤ T * T ^ 40 := by gcongr; exact hPs P hP
          _ = T ^ 41 := by ring
          _ ≤ _ := hTPowLeOmega k.1)
      (by
        rw [inv_le_comm₀ (pow_pos hTPos 40) (by norm_num)]
        calc (1 / 4 : ℝ)⁻¹ = 4 := by norm_num
          _ ≤ T := by linarith
          _ ≤ T ^ 40 := le_self_pow₀ hOneLeT (by norm_num))
      (fun k => hnorm k.1 (inputs2 k) (nondegenerate_apply_of_nondegenerate2 hInputsNondeg k))
      (fun P hP k Δ _ Z κ hZCond hZCondition hH hκ => hshift k.1 (inputs2 k) (nondegenerate_apply_of_nondegenerate2 hInputsNondeg k) Δ Z κ hZCond hZCondition
        (le_trans hH (le_trans (mul_le_mul_of_nonneg_left (hLogPLeT P hP) (Nat.cast_nonneg _)) hTwoCeilMulTLe))
        (fun d => by
          obtain ⟨h0, h1⟩ := hκ d
          have : (κ d : ℝ) < ((P : ℕ) : ℝ) := by exact_mod_cast h1
          rw [abs_of_nonneg (by exact_mod_cast h0)]
          linarith [hPs P hP]))
      (fun k Δ Z hZCondition hH => hpos k.1 (inputs2 k) (nondegenerate_apply_of_nondegenerate2 hInputsNondeg k) Δ Z hZCondition (le_trans hH hTwoTLeTPowTen))
      (fun k => by
        rw [← hPartDivEq]
        exact hRemainderLe k.1 (inputs2 k) (nondegenerate_apply_of_nondegenerate2 hInputsNondeg k))
    have e1 : coneSum Finset.univ (fun k : σ × Fin N => S k.1 (inputs2 k)) ⊞₂
        (2 * (⌈T ^ 3⌉₊ : ℝ≥0)) • partitionValue w.A.toEquivariantModel (fun ω (k : σ × Fin N) => (inputs2 k ω).val / Ω k.1) =
        coneSum Finset.univ (fun k : σ × Fin N => S k.1 (inputs2 k)) ⊞₂
        ((2 * ⌈T ^ 3⌉₊ : ℕ) : ℝ≥0) • partitionValue w.A.toEquivariantModel
          (fun ω (k : σ × Fin N) => digitQuotient (Ω k.1) (commonModulus / Ω k.1) (inputs2 k) ω) := by
      rw [hPartTensorDivEq]
      push_cast
      rfl
    have e2 : (⌈T ^ 3⌉₊ : ℝ≥0) • partitionValue w.A.toEquivariantModel (fun ω (k : σ × Fin N) => (inputs2 k ω).val / Ω k.1) =
        ((⌈T ^ 3⌉₊ : ℕ) : ℝ≥0) • partitionValue w.A.toEquivariantModel
          (fun ω (k : σ × Fin N) => digitQuotient (Ω k.1) (commonModulus / Ω k.1) (inputs2 k) ω) := by
      rw [hPartTensorDivEq]
    rw [hPsBoxSum, e2, e1]
    refine key.trans (le_of_eq ?_)
    refine Finset.sum_congr rfl fun P _ => ?_
    rw [Real.coe_toNNReal _ (hSupWeightNonneg2 P)]
    simp only [Real.coe_toNNReal _ (hs0 _ _)]
    ring
  · rw [hPsBoxSum]
    exact supportWeight_sieveCone_le w (σ := σ × Fin N) (q := fun _ => commonModulus) (Ω := fun k => Ω k.1)
      (v := fun k => commonModulus / Ω k.1) hqv hInputsNondeg Ps (fun P k => (s k.1 P).toNNReal) radius7
      (fun P k => by rw [Real.coe_toNNReal _ (hs0 _ _)]; exact hSLeSupWeight k.1 P) (fun k => hLogModulusLeZ)

end EntropyNormBounds
end ZeroEstimates
