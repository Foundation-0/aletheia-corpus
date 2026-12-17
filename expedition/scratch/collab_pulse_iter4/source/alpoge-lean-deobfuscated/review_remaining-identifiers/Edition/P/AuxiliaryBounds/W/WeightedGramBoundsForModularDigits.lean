/- Reading edition
Combines Gram inequalities and stabilizer invariance with scalar estimates to bound a
modular digit expression by weighted logarithms and explicit error terms.
-/

module
public import P.AuxiliaryBounds.L.LogWeightedPairingsAndEntropyScale
public import P.AuxiliaryBounds.D.DigitQuotientCoordinate
public import P.AuxiliaryBounds.P.PathApproximationReductionBounds
public import P.AuxiliaryBounds.I.IndependentShiftedResiduesAndDigits
public import P.ZeroEstimates.O.OrthogonalBoxSumsUnderReduction
public import P.AuxiliaryBounds.C.CoordinatePartitionSumEstimates
public import P.AuxiliaryBounds.S.ShiftedResidueMixBounds
public import P.AuxiliaryBounds.D.DigitComponentGramLowerBounds

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

open scoped NNReal BigOperators
noncomputable section
namespace ZeroEstimates
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates AuxiliaryTheory.MetricCone

theorem CoordinatePartitionSums.card_mul_gram_lower_le_norm_bound {Y : Type} [MetricSpace Y] [MetricCone Y] [CompleteCATZeroSpace Y] {κ : Type} (s : Finset κ) (a v' M : Y)
    (u : κ → Y) {γ e : ℝ} (hu : ∀ k ∈ s, γ - e ≤ pairing2 a (u k)) (hM : coneSum s u ⊞₂ v' = M) :
    s.card * (γ - e) ≤ (norm2 a ^ 2 + norm2 M ^ 2) / 2 - pairing2 a v' := by
  have h1 : ∑ k ∈ s, (γ - e) ≤ ∑ k ∈ s, pairing2 a (u k) := Finset.sum_le_sum hu
  have h2 := sum_inner_le_inner_finset_box_sum a s u
  have h3 := inner_box_left_of_compatible a (coneSum s u) v'
  rw [hM] at h3
  have h4 : pairing2 a M ≤ (norm2 a ^ 2 + norm2 M ^ 2) / 2 := by
    have := dist_sq_eq_norm_sq_sub_inner a M
    nlinarith [sq_nonneg (dist a M)]
  rw [Finset.sum_const, nsmul_eq_mul] at h1
  linarith

theorem CoordinatePartitionSums.fixed_by_stabilizer_box_sum {Y : Type} [MulAction ↥RenamingGroup Y] [MetricSpace Y] [MetricCone Y] [CompleteCATZeroSpace Y] [IsIsometricSMul ↥RenamingGroup Y]
    [SMulCommClass ↥RenamingGroup ℝ≥0 Y] {Γ : Type} {Z : SampleDomain → Γ} {x y : Y} (hx : PrimeCoordinates.Invariant2 Z x)
    (hy : PrimeCoordinates.Invariant2 Z y) : PrimeCoordinates.Invariant2 Z (x ⊞₂ y) := fun g hg => by rw [smul_box2, hx g hg, hy g hg]

theorem CoordinatePartitionSums.fixed_by_stabilizer_smul2 {Y : Type} [MulAction ↥RenamingGroup Y] [MetricSpace Y] [MetricCone Y] [CompleteCATZeroSpace Y] [IsIsometricSMul ↥RenamingGroup Y]
    [SMulCommClass ↥RenamingGroup ℝ≥0 Y] {Γ : Type} {Z : SampleDomain → Γ} {x : Y} (c : ℝ≥0) (hx : PrimeCoordinates.Invariant2 Z x) :
    PrimeCoordinates.Invariant2 Z (c • x) := fun g hg => by rw [smul_comm, hx g hg]

theorem CoordinatePartitionSums.fixed_by_stabilizer_finset_box_sum {Y : Type} [MulAction ↥RenamingGroup Y] [MetricSpace Y] [MetricCone Y] [CompleteCATZeroSpace Y] [IsIsometricSMul ↥RenamingGroup Y]
    [SMulCommClass ↥RenamingGroup ℝ≥0 Y] {Γ : Type} {Z : SampleDomain → Γ} {ι : Type} (s : Finset ι) (u : ι → Y)
    (hu : ∀ i, PrimeCoordinates.Invariant2 Z (u i)) : PrimeCoordinates.Invariant2 Z (coneSum s u) := fun g hg => by
  rw [smul_finset_box_sum]; congr 1; funext i; exact hu i g hg

theorem CoordinatePartitionSums.first_moment_finset_box_sum_eq_zero {K : Type} [Field K] (W : EquivariantModel K) {ι : Type} (s : Finset ι) (u : ι → W.M.F)
    (hu : ∀ i, (u i).mean2 = 0) : (coneSum s u).mean2 = 0 := by
  unfold coneSum
  induction s.toList with
  | nil => simp [Filtration2.first_moment_eq_zero2]
  | cons a l ih => simp only [List.map_cons, List.foldr_cons, Filtration2.degree_box, ih, hu, add_zero]

theorem CoordinatePartitionSums.determined_by_of_factorization {Γ Δ : Type} {Y : SampleDomain → Δ} {Z : SampleDomain → Γ} (f : Γ → Δ) (h : ∀ ω, Y ω = f (Z ω)) : determinedBy Y Z :=
  fun ω ω' e => by rw [h, h, e]

theorem CoordinatePartitionSums.weighted_gram_scalar_bound {σ : Type} [Fintype σ] (n : ℕ) (hn : 1 ≤ n) {T logP σ₀ errorRadius κ₁ κ₂ A B G F hStepAux5 : ℝ}
    (Lv normSq7 gramTerm : σ → ℝ) (s : σ → ℝ) (hT : 1 / 4 ≤ T) (hLogPNonneg4 : 0 ≤ logP) (hLP : logP ≤ T)
    (hLvLe : ∀ α, Lv α ≤ T) (hs0 : ∀ α, 0 ≤ s α) (hκ₁ : 0 ≤ κ₁) (hSigmaZeroNonneg : 0 ≤ σ₀)
    (hErrNonneg8 : 0 ≤ errorRadius) (hS2 : ∀ α, normSq7 α ≤ 4 * T) (hRemainderLe : ∀ α, gramTerm α ≤ κ₂) (hAbsLe7 : ∀ α, |gramTerm α| ≤ 2 * T)
    (hA : A ^ 2 = ∑ α, (normSq7 α + (n : ℝ) ^ 2 * Lv α + 2 * n * gramTerm α + n * logP))
    (hB : B ≤ √((Fintype.card σ : ℝ) * T))
    (hMainIneq3 : (n : ℝ) * (G - (√(Fintype.card σ : ℝ) * (σ₀ + n * errorRadius) * B + A * (√(Fintype.card σ : ℝ) * errorRadius))) ≤
      (A ^ 2 + ∑ α, ((n : ℝ) * logP + (n : ℝ) ^ 2 * Lv α)) / 2 - F)
    (hF : ∑ α, (1 - s α) * (((n : ℝ) - 2) * logP + (n : ℝ) ^ 2 * Lv α - 2 * n * κ₁) ≤ F) (hg : hStepAux5 ≤ G) :
    hStepAux5 ≤ ∑ α, s α * (logP + n * Lv α) +
      (Fintype.card σ : ℝ) * (κ₂ + 2 * κ₁ + 4 * T / n + 10 * n * T * (σ₀ + errorRadius)) := by
  set C : ℝ := (Fintype.card σ : ℝ) with hCEq
  have hCNonneg : 0 ≤ C := by positivity
  have hTNonneg13 : 0 ≤ T := by linarith
  have hnPos6 : (0 : ℝ) < n := by exact_mod_cast hn
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hsum : (A ^ 2 + ∑ α, ((n : ℝ) * logP + (n : ℝ) ^ 2 * Lv α)) / 2 -
      ∑ α, (1 - s α) * (((n : ℝ) - 2) * logP + (n : ℝ) ^ 2 * Lv α - 2 * n * κ₁) ≤
      n * ∑ α, s α * (logP + n * Lv α) + C * (n * κ₂ + 2 * n * κ₁ + 4 * T) := by
    rw [hA, ← Finset.sum_add_distrib, Finset.sum_div, ← Finset.sum_sub_distrib]
    have hCK : n * ∑ α, s α * (logP + n * Lv α) + C * (n * κ₂ + 2 * n * κ₁ + 4 * T) =
        ∑ α, ((n : ℝ) * (s α * (logP + n * Lv α)) + (n * κ₂ + 2 * n * κ₁ + 4 * T)) := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    rw [hCK]
    refine Finset.sum_le_sum fun α _ => ?_
    have auxiliaryBlockCompatibility : ((n : ℝ) * (s α * (logP + n * Lv α)) + (n * κ₂ + 2 * n * κ₁ + 4 * T)) -
        ((normSq7 α + (n : ℝ) ^ 2 * Lv α + 2 * n * gramTerm α + n * logP + (n * logP + (n : ℝ) ^ 2 * Lv α)) / 2 -
          (1 - s α) * (((n : ℝ) - 2) * logP + (n : ℝ) ^ 2 * Lv α - 2 * n * κ₁)) =
        2 * (T - logP) + 2 * (s α * logP) + n * (κ₂ - gramTerm α) + 2 * (n * s α * κ₁) + (2 * T - normSq7 α / 2) := by ring
    have p1 : 0 ≤ s α * logP := mul_nonneg (hs0 α) hLogPNonneg4
    have p2 : 0 ≤ (n : ℝ) * (κ₂ - gramTerm α) := mul_nonneg hnPos6.le (sub_nonneg.mpr (hRemainderLe α))
    have hProdNonneg20 : 0 ≤ (n : ℝ) * s α * κ₁ := mul_nonneg (mul_nonneg hnPos6.le (hs0 α)) hκ₁
    linarith [hS2 α]
  have key : G - (√C * (σ₀ + n * errorRadius) * B + A * (√C * errorRadius)) ≤ ∑ α, s α * (logP + n * Lv α) +
      C * (κ₂ + 2 * κ₁ + 4 * T / n) := by
    rw [← mul_le_mul_iff_of_pos_left hnPos6]
    have h : (n : ℝ) * (∑ α, s α * (logP + n * Lv α) + C * (κ₂ + 2 * κ₁ + 4 * T / n)) =
        n * ∑ α, s α * (logP + n * Lv α) + C * (n * κ₂ + 2 * n * κ₁ + 4 * T) := by
      field_simp
    rw [h]; linarith
  have hABound : A ≤ (n + 3) * (√C * √T) := by
    have hA2 : A ^ 2 ≤ ((n + 3) * (√C * √T)) ^ 2 := by
      rw [hA, mul_pow, mul_pow, Real.sq_sqrt hCNonneg, Real.sq_sqrt hTNonneg13]
      have hCK : ((n : ℝ) + 3) ^ 2 * (C * T) = ∑ _α : σ, ((n : ℝ) + 3) ^ 2 * T := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring
      rw [hCK]
      refine Finset.sum_le_sum fun α _ => ?_
      have auxiliaryBlockCompatibility : ((n : ℝ) + 3) ^ 2 * T - (normSq7 α + (n : ℝ) ^ 2 * Lv α + 2 * n * gramTerm α + n * logP) =
          (4 * T - normSq7 α) + (n : ℝ) ^ 2 * (T - Lv α) + 2 * n * (2 * T - gramTerm α) + n * (T - logP) + n * T + 5 * T := by
        ring
      have p1 : 0 ≤ (n : ℝ) ^ 2 * (T - Lv α) := mul_nonneg (sq_nonneg _) (sub_nonneg.mpr (hLvLe α))
      have p2 : 0 ≤ 2 * (n : ℝ) * (2 * T - gramTerm α) :=
        mul_nonneg (by positivity) (sub_nonneg.mpr (abs_le.mp (hAbsLe7 α)).2)
      have hProdNonneg20 : 0 ≤ (n : ℝ) * (T - logP) := mul_nonneg hnPos6.le (sub_nonneg.mpr hLP)
      have hNTNonneg : 0 ≤ (n : ℝ) * T := mul_nonneg hnPos6.le hTNonneg13
      linarith [hS2 α]
    have hb : 0 ≤ (n + 3) * (√C * √T) := by positivity
    nlinarith
  have hr : √T ≤ 2 * T := by
    have h12 : 1 / 2 ≤ √T := Real.le_sqrt_of_sq_le (by linarith)
    nlinarith [Real.sq_sqrt hTNonneg13]
  have hDeltaNonneg : 0 ≤ √C * (σ₀ + n * errorRadius) := by positivity
  have he : √C * (σ₀ + n * errorRadius) * B + A * (√C * errorRadius) ≤ C * (10 * n * T * (σ₀ + errorRadius)) := by
    have h1 : √C * (σ₀ + n * errorRadius) * B ≤ √C * (σ₀ + n * errorRadius) * (√C * √T) := by
      rw [← Real.sqrt_mul hCNonneg]; exact mul_le_mul_of_nonneg_left hB hDeltaNonneg
    have h2 : A * (√C * errorRadius) ≤ (n + 3) * (√C * √T) * (√C * errorRadius) :=
      mul_le_mul_of_nonneg_right hABound (by positivity)
    calc √C * (σ₀ + n * errorRadius) * B + A * (√C * errorRadius)
        ≤ √C * (σ₀ + n * errorRadius) * (√C * √T) + (n + 3) * (√C * √T) * (√C * errorRadius) := add_le_add h1 h2
      _ = (√C * √C) * √T * (σ₀ + (2 * n + 3) * errorRadius) := by ring
      _ = C * √T * (σ₀ + (2 * n + 3) * errorRadius) := by rw [Real.mul_self_sqrt hCNonneg]
      _ ≤ C * (2 * T) * (σ₀ + (2 * n + 3) * errorRadius) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hr hCNonneg) (by positivity)
      _ ≤ C * (10 * n * T * (σ₀ + errorRadius)) := by
        rw [mul_assoc]
        refine mul_le_mul_of_nonneg_left ?_ hCNonneg
        have hTSigmaMulPredNonneg : 0 ≤ T * σ₀ * ((n : ℝ) - 1) := mul_nonneg (mul_nonneg hTNonneg13 hSigmaZeroNonneg) (sub_nonneg.mpr hn1)
        have hTComparisonMulPredNonneg : 0 ≤ T * errorRadius * ((n : ℝ) - 1) := mul_nonneg (mul_nonneg hTNonneg13 hErrNonneg8) (sub_nonneg.mpr hn1)
        have hTSigmaNonneg : 0 ≤ T * σ₀ := mul_nonneg hTNonneg13 hSigmaZeroNonneg
        nlinarith
  have hsplit : C * (κ₂ + 2 * κ₁ + 4 * T / n + 10 * n * T * (σ₀ + errorRadius)) =
      C * (κ₂ + 2 * κ₁ + 4 * T / n) + C * (10 * n * T * (σ₀ + errorRadius)) := by ring
  rw [hsplit]
  linarith

variable (w : Setup2)

theorem weighted_modular_digit_gram_bound {σ : Type} [Fintype σ] [DecidableEq σ] {q Ω v : σ → ℕ} [∀ α, NeZero (q α)] [∀ α, NeZero (v α)]
    (hq : ∀ α, q α = Ω α * v α) (S : ∀ α, (SampleDomain → ZMod (q α)) → w.A.M.F) (hS : ∀ α, Eqv (S α))
    (hS0 : ∀ α X, Uniform2 X → (S α X).mean2 = 0) {X : ∀ α, SampleDomain → ZMod (q α)} (hX : Uniform2 fun ω α => X α ω)
    (P : Nat.Primes) (weights8 : σ → ℝ≥0) (hsi : ∀ α, weights8 α ≤ 1) (n : ℕ) (hn : 1 ≤ n) {T τ σ₀ κ₁ κ₂ : ℝ}
    (hT : ∀ α, Real.log ((P : ℕ) * q α) ≤ T) (hτ : ∀ α, (P : ℝ) / Ω α ≤ τ) (hTauLe18 : τ ≤ 1 / 4)
    (hnorm : ∀ α, norm2 (S α (X α)) ≤ 2 * √T)
    (hshift : ∀ α (Δ : Type) [Fintype Δ] (Z : SampleDomain → Δ) (κ : Δ → ℤ), Indep (X α) Z → Loc Z →
      H Z ≤ n * Real.log P → (∀ c, 0 ≤ κ c ∧ κ c < P) →
      dist (S α (shift2 (X α) (κ ∘ Z)) ⊞₂ partitionValue w.A.toEquivariantModel Z) (S α (X α) ⊞₂ partitionValue w.A.toEquivariantModel Z) ≤ σ₀)
    (hpos : ∀ α (Δ : Type) (Z : SampleDomain → Δ), Loc Z → H Z ≤ T → -κ₁ ≤ pairing2 (S α (X α)) (partitionValue w.A.toEquivariantModel Z))
    (hRemainderLe : ∀ α, pairing2 (S α (X α)) (partitionValue w.A.toEquivariantModel (digitQuotient (Ω α) (v α) (X α))) ≤ κ₂) :
    pairing2 (w.A.restrictValue P (coneSum Finset.univ (fun α => S α (X α)) ⊞₂
          (n : ℝ≥0) • partitionValue w.A.toEquivariantModel (fun ω α => digitQuotient (Ω α) (v α) (X α) ω)))
             (coneSum Finset.univ fun α => weights8 α • partitionValue (w.A.res P)
               (pair2 (project2 (P : ℕ) (lift2 (X α))) (digitQuotient (Ω α) (v α) (X α)))) ≤
      ∑ α, (weights8 α : ℝ) * (Real.log P + n * Real.log (v α)) +
        Fintype.card σ * (κ₂ + 2 * κ₁ + 4 * T / n + 10 * n * T * (σ₀ + 2 * entropyScale (2 * τ) T)) := by
  classical
  rcases isEmpty_or_nonempty σ with hσ | ⟨⟨α₀⟩⟩
  · simp [coneSum, Finset.univ_eq_empty]
  have hPz : NeZero (P : ℕ) := ⟨P.2.ne_zero⟩
  obtain ⟨hXNondeg, hXI⟩ := nondegenerate_family_iff.mp hX
  obtain ⟨auxVar, hWNondeg, hWIndepX⟩ := exists_nondegenerate_indep (Fin n → σ → ZMod (P : ℕ)) hX.1
  have hXIndepW : Indep (fun ω α => X α ω) auxVar := hWIndepX.symm
  have hXWNondeg : Uniform2 (pair2 (fun ω α => X α ω) auxVar) := nondegenerate_pair_iff.mpr ⟨hX, hWNondeg, hXIndepW⟩
  have hK : ∃ a : algClosureZMod P, a ≠ 0 ∧ a ≠ 1 := by
    obtain ⟨a, ha⟩ := Infinite.exists_notMem_finset ({0, 1} : Finset (algClosureZMod P))
    exact ⟨a, fun h => ha (by simp [h]), fun h => ha (by simp [h])⟩
  have hP2 : (2 : ℝ) ≤ ((P : ℕ) : ℝ) := by exact_mod_cast P.2.two_le
  have hOneLeQ : ∀ α, (1 : ℝ) ≤ (q α : ℝ) := fun α => by
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne (q α))
  have hv1 : ∀ α, (1 : ℝ) ≤ (v α : ℝ) := fun α => by
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne (v α))
  have hVLeQ : ∀ α, (v α : ℝ) ≤ q α := by
    intro α
    have hOneLeOmega : 1 ≤ Ω α := by
      rcases Nat.eq_zero_or_pos (Ω α) with h | h
      · exact absurd (by rw [hq α, h, zero_mul]) (NeZero.ne (q α))
      · exact h
    have : v α ≤ q α := by rw [hq α]; exact Nat.le_mul_of_pos_left _ hOneLeOmega
    exact_mod_cast this
  have hLP : Real.log P ≤ T :=
    le_trans (Real.log_le_log (by linarith) (by nlinarith [hOneLeQ α₀])) (hT α₀)
  have hLvLe : ∀ α, Real.log (v α) ≤ T := fun α =>
    le_trans (Real.log_le_log (by linarith [hv1 α]) (by nlinarith [hVLeQ α, hv1 α])) (hT α)
  have hLogPNonneg4 : 0 ≤ Real.log P := Real.log_nonneg (by linarith)
  have hLogVNonneg : ∀ α, 0 ≤ Real.log (v α) := fun α => Real.log_nonneg (hv1 α)
  have hQuarterLeT : 1 / 4 ≤ T := by
    have h2 : Real.log 2 ≤ Real.log ((P : ℕ) * q α₀) :=
      Real.log_le_log (by norm_num) (by nlinarith [hOneLeQ α₀])
    linarith [Real.log_two_gt_d9, hT α₀]
  have hTNonneg13 : 0 ≤ T := by linarith
  have hLc : Loc (fun _ : SampleDomain => ()) := (hXNondeg α₀).1.comp (fun _ => ())
  have hκ₁ : 0 ≤ κ₁ := by
    have h := hpos α₀ Unit (fun _ => ()) hLc (by
      have := entropy_le_log_card (Γ := Unit) hLc
      simp at this; linarith)
    rw [partitionElement_const, inner_zero_right2] at h; linarith
  have hCoordIndepW : ∀ α, Indep (X α) auxVar := fun α => hXIndepW.mono (fun _ _ h => congrFun h α) (fun _ _ h => h)
  have hSigmaZeroNonneg : 0 ≤ σ₀ := by
    have h := hshift α₀ Unit (fun _ => ()) (fun _ => 0) ((hCoordIndepW α₀).mono (fun _ _ h => h) (fun _ _ _ => rfl))
      hLc (by
        have := entropy_le_log_card (Γ := Unit) hLc
        simp at this; nlinarith [hLogPNonneg4])
      (fun _ => ⟨le_refl _, by exact_mod_cast P.2.pos⟩)
    exact le_trans dist_nonneg h
  set jointX : SampleDomain → ∀ α, ZMod (q α) := fun ω α => X α ω with hXFamilyDef
  set y := coneSum Finset.univ (fun α => S α (X α)) ⊞₂
    (n : ℝ≥0) • partitionValue w.A.toEquivariantModel (fun ω α => digitQuotient (Ω α) (v α) (X α) ω) with hyDef2
  have hCoordLoc : Loc (fun ω α => digitQuotient (Ω α) (v α) (X α) ω) :=
    Loc.stack fun α => (hXNondeg α).1.comp (fun x : ZMod (q α) => (((x.val / Ω α : ℕ)) : ZMod (v α)))
  have hYFixed : PrimeCoordinates.Invariant2 jointX y := by
    refine CoordinatePartitionSums.fixed_by_stabilizer_box_sum (CoordinatePartitionSums.fixed_by_stabilizer_finset_box_sum _ _ fun α => ?_) (CoordinatePartitionSums.fixed_by_stabilizer_smul2 _ ?_)
    · exact ((hS α).perm_apply_eq_of_fixes_torsion (hXNondeg α)).mono (CoordinatePartitionSums.determined_by_of_factorization (fun x => x α) fun _ => rfl)
    · exact (partitionElement_fixedByStabilizer hCoordLoc).mono (CoordinatePartitionSums.determined_by_of_factorization (fun x α => (((x α).val / Ω α : ℕ) : ZMod (v α))) fun _ => rfl)
  have hy0 : y.mean2 = 0 := by
    have hV0 : (partitionValue w.A.toEquivariantModel (fun ω α => digitQuotient (Ω α) (v α) (X α) ω)).mean2 = 0 :=
      (w.A.toEquivariantModel.degree_norm_embed (partitionPath_isAdapted hCoordLoc)).1
    rw [Filtration2.degree_box, Filtration2.degree_smul, CoordinatePartitionSums.first_moment_finset_box_sum_eq_zero w.A.toEquivariantModel _ _ fun α => hS0 α _ (hXNondeg α), hV0]
    simp
  set omegaPoint := CoordinatePartitionSums.coordinatePartitionTerm w Ω v S X auxVar with hFixedAll
  have hreg : y ⊞₂ partitionValue w.A.toEquivariantModel auxVar = coneSum Finset.univ omegaPoint := CoordinatePartitionSums.splitPowerCoordinates w hq S hS hS0 hXWNondeg
  set ω := coneSum Finset.univ omegaPoint with hExpDef
  set v0 := coneSum Finset.univ fun α => weights8 α • partitionValue (w.A.res P) (pair2 (project2 (P : ℕ) (lift2 (X α))) (digitQuotient (Ω α) (v α) (X α)))
    with hv0
  set errorRadius := 2 * entropyScale (2 * τ) T with hErrNonneg8
  set C : ℝ := (Fintype.card σ : ℝ) with hCEq
  set δ := √C * (σ₀ + n * errorRadius) with hDeltaDef
  have hγ : pairing2 (w.A.restrictValue P y) v0 ≤ pairing2 (w.A.restrictValue P ω) v0 := by
    have hr := reduceFiltration_boxAdd_of_indep P hYFixed hy0 hXIndepW hWNondeg.1 1
    rw [one_smul, one_smul, hreg] at hr
    rw [hr, inner_comm (w.A.restrictValue P y ⊞₂ _), inner_comm (w.A.restrictValue P y)]
    have h1 := inner_box_left_of_compatible v0 (w.A.restrictValue P y) (partitionValue (w.A.res P) auxVar)
    have h2 : 0 ≤ pairing2 v0 (partitionValue (w.A.res P) auxVar) := by
      rw [inner_comm]
      refine le_trans ?_ (sum_inner_le_inner_finset_box_sum (partitionValue (w.A.res P) auxVar) Finset.univ _)
      refine Finset.sum_nonneg fun α _ => ?_
      rw [inner_smul_right2, (partitionElement_pair_of_indep (Z' := pair2 (project2 (P : ℕ) (lift2 (X α))) (digitQuotient (Ω α) (v α) (X α))) (hXIndepW.symm.mono (fun _ _ h => h) (CoordinatePartitionSums.determined_by_of_factorization
        (fun x => Prod.mk ((((x α).val : ℕ) : ℤ) : ZMod (P : ℕ)) (((x α).val / Ω α : ℕ) : ZMod (v α))) fun _ => rfl))).2]
      simp
    linarith
  choose g hg using fun k : Fin n => exists_renaming_shift_fixing_noise hX hXIndepW k
  set u : Fin n → (w.A.res P).M.F := fun k => coneSum Finset.univ fun α =>
    weights8 α • partitionValue (w.A.res P) (pair2 (shiftedResiduesAndDigits (P : ℕ) n Ω v X auxVar (.inl (k, α))) (shiftedResiduesAndDigits (P : ℕ) n Ω v X auxVar (.inr α)))
    with huEq
  have hActionDistLeDelta : ∀ k, dist (g k • ω) ω ≤ δ := fun k =>
    CoordinatePartitionSums.coordinate_sum_shift_dist_le w hq S hS hS0 P hXWNondeg hT hτ hTauLe18 hshift k (g k) (hg k)
  have hVZeroNormBound : norm2 v0 ≤ √(C * T) := CoordinatePartitionSums.norm_mixed_sum_le (w.A.res P) hK hq hX P weights8 hsi hT
  have hActionDistBound : ∀ k, dist (g k • v0) (u k) ≤ √C * errorRadius := fun k =>
    CoordinatePartitionSums.dist_mixed_rows_le (w.A.res P) hK hq P hXWNondeg weights8 hsi hT hτ hTauLe18 k (g k) (hg k)
  have hgn : ∀ k, norm2 (g k • v0) = norm2 v0 := fun k => by
    have h := inner_smul_smul2 (g k) v0 v0
    rw [inner_self, inner_self] at h
    exact (sq_eq_sq₀ (normOf_nonneg _) (normOf_nonneg _)).mp h
  have hDeltaNonneg : 0 ≤ δ := le_trans dist_nonneg (hActionDistLeDelta ⟨0, hn⟩)
  have hu : ∀ k ∈ (Finset.univ : Finset (Fin n)),
      pairing2 (w.A.restrictValue P ω) v0 - (δ * norm2 v0 + norm2 ω * (√C * errorRadius)) ≤ pairing2 (w.A.restrictValue P ω) (u k) := by
    intro k _
    have e1 : pairing2 (w.A.restrictValue P ω) v0 = pairing2 (w.A.restrictValue P (g k • ω)) (g k • v0) := by
      rw [reduce_smul_action, inner_smul_smul2]
    have e2 := inner_sub_le_norm_mul_dist (g k • v0) (w.A.restrictValue P (g k • ω)) (w.A.restrictValue P ω)
    have hReducedDistLeDelta : dist (w.A.restrictValue P (g k • ω)) (w.A.restrictValue P ω) ≤ δ := le_trans (w.reduceFiltration_dist_le P _ _) (hActionDistLeDelta k)
    have hReducedComparison := inner_sub_le_norm_mul_dist (w.A.restrictValue P ω) (g k • v0) (u k)
    rw [ArithmeticModel.norm_reduce] at hReducedComparison
    rw [inner_comm (g k • v0), inner_comm (g k • v0), hgn] at e2
    have h5 : norm2 v0 * dist (w.A.restrictValue P (g k • ω)) (w.A.restrictValue P ω) ≤ δ * norm2 v0 := by
      rw [mul_comm δ]; exact mul_le_mul_of_nonneg_left hReducedDistLeDelta (normOf_nonneg _)
    have hOmegaNormMulDistLe : norm2 ω * dist (g k • v0) (u k) ≤ norm2 ω * (√C * errorRadius) :=
      mul_le_mul_of_nonneg_left (hActionDistBound k) (normOf_nonneg _)
    linarith
  have hM := CoordinatePartitionSums.mix_rows_add_eq (w.A.res P) hK hq hXWNondeg weights8 hsi
  have hJointEstimate := CoordinatePartitionSums.norm_sq_mix_rows_eq (w.A.res P) hK hq (X := X) (P := (P : ℕ)) hXWNondeg
  have hv' := CoordinatePartitionSums.reduced_gram_mix_lower_bound w hq S hS hS0 P hn hXWNondeg weights8 hsi hκ₁ hT hpos
  have hOmegaEstimate := CoordinatePartitionSums.coordinate_sum_norm_sq w hq S hS hS0 hXWNondeg
  have hMainIneq3 := CoordinatePartitionSums.card_mul_gram_lower_le_norm_bound Finset.univ (w.A.restrictValue P ω) _ _ u hu hM
  rw [Finset.card_univ, Fintype.card_fin, ArithmeticModel.norm_reduce, hJointEstimate] at hMainIneq3
  have hCNonneg : 0 ≤ C := by positivity
  have hnPos6 : (0 : ℝ) < n := by exact_mod_cast hn
  have hComparisonNonneg : 0 ≤ errorRadius := by rw [hErrNonneg8, entropyScale]; positivity
  have hOmegaNormSqEqSum : norm2 ω ^ 2 = ∑ α, (norm2 (S α (X α)) ^ 2 + (n : ℝ) ^ 2 * Real.log (v α) +
      2 * n * pairing2 (S α (X α)) (partitionValue w.A.toEquivariantModel (digitQuotient (Ω α) (v α) (X α))) + n * Real.log P) := hOmegaEstimate
  have hS2 : ∀ α, norm2 (S α (X α)) ^ 2 ≤ 4 * T := fun α => by
    have h := pow_le_pow_left₀ (normOf_nonneg (S α (X α))) (hnorm α) 2
    rwa [mul_pow, Real.sq_sqrt hTNonneg13, show (2 : ℝ) ^ 2 = 4 by norm_num] at h
  have hPartitionNormLeSqrtT : ∀ α, norm2 (partitionValue w.A.toEquivariantModel (digitQuotient (Ω α) (v α) (X α))) ≤ √T := fun α => by
    have hL : Loc (digitQuotient (Ω α) (v α) (X α)) :=
      (hXNondeg α).1.comp (fun x : ZMod (q α) => (((x.val / Ω α : ℕ)) : ZMod (v α)))
    rw [← Real.sqrt_sq (normOf_nonneg _), normFromZero_partitionElement_sq hL]
    refine Real.sqrt_le_sqrt (le_trans (entropy_le_log_card hL) ?_)
    rw [ZMod.card]; exact hLvLe α
  have hAbsGramLeTwoT : ∀ α, |pairing2 (S α (X α)) (partitionValue w.A.toEquivariantModel (digitQuotient (Ω α) (v α) (X α)))| ≤ 2 * T := fun α => by
    refine le_trans (abs_inner_le_norm_mul_norm _ _) ?_
    calc norm2 (S α (X α)) * norm2 (partitionValue w.A.toEquivariantModel (digitQuotient (Ω α) (v α) (X α)))
        ≤ (2 * √T) * √T := mul_le_mul (hnorm α) (hPartitionNormLeSqrtT α) (normOf_nonneg _) (by positivity)
      _ = 2 * T := by rw [mul_assoc, Real.mul_self_sqrt hTNonneg13]
  exact CoordinatePartitionSums.weighted_gram_scalar_bound n hn (Lv := fun α => Real.log (v α)) (normSq7 := fun α => norm2 (S α (X α)) ^ 2)
    (gramTerm := fun α => pairing2 (S α (X α)) (partitionValue w.A.toEquivariantModel (digitQuotient (Ω α) (v α) (X α)))) (s := fun α => (weights8 α : ℝ))
    hQuarterLeT hLogPNonneg4 hLP hLvLe (fun α => (weights8 α).2) hκ₁ hSigmaZeroNonneg hComparisonNonneg hS2 hRemainderLe hAbsGramLeTwoT hOmegaNormSqEqSum hVZeroNormBound hMainIneq3 hv' hγ

end ZeroEstimates
