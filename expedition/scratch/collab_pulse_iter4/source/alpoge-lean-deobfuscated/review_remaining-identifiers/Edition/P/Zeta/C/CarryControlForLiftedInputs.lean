/- Reading edition
Controls the probability of carries when adding perturbations to residues, deduces that
partition elements of lifted and plain inputs are close, and assembles a lower bound for
local pairings at selected primes.
-/

module
public import P.Zeta.L.LiftedResiduePartitionSum
public import P.ZeroEstimates.F.FlatSubconeBoxSumCalculus
public import P.ZeroEstimates.C.CenteredBusemannDefectBounds
public import P.ZeroEstimates.C.CoordinateShearsAndInterpolationNorms
public import P.ZeroEstimates.C.CombinedApproximantErrorEstimates
public import P.ZeroEstimates.M.MixedRowsBoxSumSplitting
public import P.ZeroEstimates.M.ModularDecompositionAndConeMass
public import P.Auxiliary.U.UniformCoordinateCouplings
public import P.ZeroEstimates.C.ConeStabilizerProjectionAndScaleBounds
public import P.ZeroEstimates.C.CenteredPartitionsAndIndependentGramPairs
public import P.ZeroEstimates.W.WeightedConeSumIdentities

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory

open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone

private theorem reduce_quotient_of_no_carry {q degreeVec q' P Ω : ℕ} [NeZero q] [NeZero degreeVec] [NeZero q'] (x₁ : ZMod q) (e : ZMod degreeVec)
    (x' : ZMod q') (hP : P ∣ degreeVec) (hPos22 : Ω ∣ q) (hNotLe4 : ¬ Ω ≤ x₁.val % Ω + degreeVec * q') :
    (((x₁ + (e.val : ZMod q) + ((degreeVec * x'.val : ℕ) : ZMod q)).val : ZMod P),
        (x₁ + (e.val : ZMod q) + ((degreeVec * x'.val : ℕ) : ZMod q)).val / Ω) =
      ((((x₁.val + e.val : ℕ)) : ZMod P), x₁.val / Ω) := by
  have he : e.val < degreeVec := ZMod.val_lt e
  have hx' : x'.val < q' := ZMod.val_lt x'
  have hx₁ : x₁.val < q := ZMod.val_lt x₁
  have hs : e.val + degreeVec * x'.val < degreeVec * q' := by
    have : degreeVec * x'.val + degreeVec ≤ degreeVec * q' := by
      calc degreeVec * x'.val + degreeVec = degreeVec * (x'.val + 1) := by ring
        _ ≤ degreeVec * q' := Nat.mul_le_mul_left _ hx'
    omega
  have hAbsPos2 : 0 < Ω := by
    rcases Nat.eq_zero_or_pos Ω with h | h
    · subst h; simp at hNotLe4
    · exact h
  have hDivMod := Nat.div_add_mod' x₁.val Ω
  have hr := Nat.mod_lt x₁.val hAbsPos2
  have ha : x₁.val / Ω < q / Ω := Nat.div_lt_div_of_lt_of_dvd hPos22 hx₁
  have hq : q / Ω * Ω = q := Nat.div_mul_cancel hPos22
  have hle : (x₁.val / Ω + 1) * Ω ≤ q := by
    calc (x₁.val / Ω + 1) * Ω ≤ q / Ω * Ω := Nat.mul_le_mul_right _ ha
      _ = q := hq
  have hsum : x₁.val + (e.val + degreeVec * x'.val) < q := by
    have : (x₁.val / Ω + 1) * Ω = x₁.val / Ω * Ω + Ω := by ring
    omega
  have hcast : x₁ + (e.val : ZMod q) + ((degreeVec * x'.val : ℕ) : ZMod q) =
      ((x₁.val + (e.val + degreeVec * x'.val) : ℕ) : ZMod q) := by
    push_cast; rw [ZMod.natCast_zmod_val]; ring
  have hValAddEq : (x₁ + (e.val : ZMod q) + ((degreeVec * x'.val : ℕ) : ZMod q)).val = x₁.val + (e.val + degreeVec * x'.val) := by
    rw [hcast, ZMod.val_natCast, Nat.mod_eq_of_lt hsum]
  rw [hValAddEq]
  refine Prod.ext ?_ ?_
  · have h0 : ((degreeVec : ℕ) : ZMod P) = 0 := (ZMod.natCast_eq_zero_iff degreeVec P).2 hP
    simp only
    push_cast
    rw [h0]; ring
  · simp only
    have hx : x₁.val + (e.val + degreeVec * x'.val) = (x₁.val % Ω + (e.val + degreeVec * x'.val)) + Ω * (x₁.val / Ω) := by
      have := Nat.mod_add_div x₁.val Ω
      omega
    rw [hx, Nat.add_mul_div_left _ _ hAbsPos2, Nat.div_eq_of_lt (by omega), zero_add]

private theorem carry_proportion_le {q Ω L : ℕ} [NeZero q] (hPos22 : Ω ∣ q) (hAbsPos2 : 0 < Ω) :
    (((Finset.univ.filter fun x : ZMod q => Ω ≤ x.val % Ω + L).card : ℕ) : ℝ) / (Fintype.card (ZMod q) : ℝ) ≤
      (L : ℝ) / Ω := by
  classical
  set f : Fin (q / Ω) × Fin L → ZMod q := fun p => ((p.1.val * Ω + (Ω - L) + p.2.val : ℕ) : ZMod q)
  have hsub : (Finset.univ.filter fun x : ZMod q => Ω ≤ x.val % Ω + L) ⊆ Finset.univ.image f := by
    intro x hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
    simp only [Finset.mem_image, Finset.mem_univ, true_and]
    have hxq : x.val < q := ZMod.val_lt x
    have hr := Nat.mod_lt x.val hAbsPos2
    refine ⟨(⟨x.val / Ω, Nat.div_lt_div_of_lt_of_dvd hPos22 hxq⟩, ⟨x.val % Ω - (Ω - L), by omega⟩), ?_⟩
    simp only [f]
    have hDivMod := Nat.div_add_mod' x.val Ω
    have : x.val / Ω * Ω + (Ω - L) + (x.val % Ω - (Ω - L)) = x.val := by omega
    rw [this, ZMod.natCast_zmod_val]
  have hcard := (Finset.card_le_card hsub).trans Finset.card_image_le
  simp only [Finset.card_univ, Fintype.card_prod, Fintype.card_fin] at hcard
  have hQNonneg2 : (0 : ℝ) < q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
  rw [ZMod.card, div_le_div_iff₀ hQNonneg2 (by exact_mod_cast hAbsPos2)]
  have h1 : ((q / Ω : ℕ) : ℝ) * Ω = q := by exact_mod_cast Nat.div_mul_cancel hPos22
  calc ((Finset.univ.filter fun x : ZMod q => Ω ≤ x.val % Ω + L).card : ℝ) * Ω
      ≤ ((q / Ω * L : ℕ) : ℝ) * Ω := by gcongr
    _ = L * q := by rw [← h1]; push_cast; ring_nf

private theorem loc_comp {Γ Δ : Type} {V : SampleDomain → Γ} (hV : Loc V) (f : Γ → Δ) : Loc (fun ω => f (V ω)) := by
  obtain ⟨I, hI⟩ := hV
  exact ⟨I, fun ω ω' h => congrArg f (hI h)⟩

private theorem prob_mono8 {A B : SampleDomain → Prop} (h : ∀ ω, A ω → B ω) : prob A ≤ prob B :=
  measureReal_mono (fun ω hω => h ω hω)

private theorem partition_dist_le_of_rare_mismatch {K : Type} [Field K] (W : EquivariantModel K) {P q Ω : ℕ} [NeZero P] [NeZero q]
    {V : SampleDomain → ((ZMod P × ZMod q) × (ZMod P × ZMod q))} (hV : Loc V) {τ T : ℝ}
    (hpr : prob (fun ω => ((V ω).1.1, (V ω).1.2.val / Ω) ≠ ((V ω).2.1, (V ω).2.2.val / Ω)) ≤ τ)
    (hτ : τ ≤ 1 / 2) (hT : Real.log ((P : ℝ) * q) ≤ T) :
    dist (partitionValue W fun ω => ((V ω).1.1, (V ω).1.2.val / Ω)) (partitionValue W fun ω => ((V ω).2.1, (V ω).2.2.val / Ω)) ≤
      2 * entropyScale τ T := by
  let g : ZMod P × ZMod q → ZMod P × Fin q := fun p =>
    (p.1, ⟨p.2.val / Ω, lt_of_le_of_lt (Nat.div_le_self _ _) (ZMod.val_lt p.2)⟩)
  have e1 : partitionValue W (fun ω => ((V ω).1.1, (V ω).1.2.val / Ω)) = partitionValue W (fun ω => g (V ω).1) :=
    ConeBounds.partition_eq_of_mutual_determination (fun ω ω' h => by
        simp only [g, Prod.mk.injEq, Fin.mk.injEq] at h ⊢; exact h)
      (fun ω ω' h => by simp only [g, Prod.mk.injEq, Fin.mk.injEq] at h ⊢; exact h)
  have e2 : partitionValue W (fun ω => ((V ω).2.1, (V ω).2.2.val / Ω)) = partitionValue W (fun ω => g (V ω).2) :=
    ConeBounds.partition_eq_of_mutual_determination (fun ω ω' h => by
        simp only [g, Prod.mk.injEq, Fin.mk.injEq] at h ⊢; exact h)
      (fun ω ω' h => by simp only [g, Prod.mk.injEq, Fin.mk.injEq] at h ⊢; exact h)
  rw [e1, e2]
  refine partition_dist_le_of_disagreement W (loc_comp hV (fun v => g v.1)) (loc_comp hV (fun v => g v.2)) ?_ hτ ?_
  · refine le_trans (prob_mono8 fun ω h => ?_) hpr
    intro h'; apply h
    simp only [g, Prod.mk.injEq, Fin.mk.injEq] at h' ⊢; exact h'
  · simpa [Fintype.card_prod, ZMod.card] using hT

private theorem loc_pair2 {Γ Δ : Type} {Z : SampleDomain → Γ} {Z' : SampleDomain → Δ} (h : Loc Z) (h' : Loc Z') :
    Loc (fun ω => (Z ω, Z' ω)) := by
  obtain ⟨I, hI⟩ := h
  obtain ⟨I', hI'⟩ := h'
  refine ⟨I ∪ I', fun ω ω' hh => ?_⟩
  exact Prod.ext (hI fun i hi => hh i (by simp [hi])) (hI' fun i hi => hh i (by simp [hi]))

private theorem nondegenerate_liftedInputs {σ : Type} [Fintype σ] [DecidableEq σ] {N : ℕ} {q q' degreeVec : σ → ℕ}
    [∀ α, NeZero (q α)] [∀ α, NeZero (degreeVec α)] [∀ α, NeZero (q' α)] (ch : Finset σ)
    (X₁ : ∀ k : σ × Fin N, SampleDomain → ZMod (q k.1)) (E : ∀ k : σ × Fin N, SampleDomain → ZMod (degreeVec k.1))
    (X' : ∀ k : σ × Fin N, SampleDomain → ZMod (q' k.1)) (hU : Uniform2 (fun ω k => (X₁ k ω, E k ω, X' k ω))) :
    Uniform2 (fun ω k => liftedInputs ch X₁ E X' k ω) := by
  let h : ∀ k : σ × Fin N, ZMod (degreeVec k.1) × ZMod (q' k.1) → ZMod (q k.1) := fun k b =>
    if k.1 ∈ ch then (b.1.val : ZMod (q k.1)) + ((degreeVec k.1 * b.2.val : ℕ) : ZMod (q k.1)) else 0
  let sh : ∀ k : σ × Fin N, ZMod (q k.1) × ZMod (degreeVec k.1) × ZMod (q' k.1) ≃
      ZMod (q k.1) × ZMod (degreeVec k.1) × ZMod (q' k.1) := fun k =>
    { toFun := fun p => (p.1 + h k p.2, p.2)
      invFun := fun p => (p.1 - h k p.2, p.2)
      left_inv := fun p => by simp
      right_inv := fun p => by simp }
  have h1 := AuxiliaryTheory.GrowthScaleModels.UniformCoordinates.nondegenerate_comp_equiv hU (Equiv.piCongrRight sh)
  have h2 : (fun ω => (Equiv.piCongrRight sh) (fun k => (X₁ k ω, E k ω, X' k ω))) =
      fun ω k => (liftedInputs ch X₁ E X' k ω, (E k ω, X' k ω)) := by
    funext ω k
    simp only [Equiv.piCongrRight_apply, sh, h, Equiv.coe_fn_mk, liftedInputs]
    by_cases hk : k.1 ∈ ch <;> simp [hk, add_assoc]
  rw [h2] at h1
  exact nondeg_of_pair_nondeg h1

private theorem carry_ratio_small {T β Ω L Q : ℝ} {c' : ℕ} (hc : 40 ≤ c') (hT : 100 ≤ T) (hβ : 1 ≤ β) (hPos22 : 0 < Ω)
    (hL : 0 ≤ L) (h1 : L * (β * T) ^ (2 * c') ≤ Q) (h2 : Q ≤ 2 * T ^ c' * Ω) :
    L / Ω ≤ ((1 / (2 * T) ^ 3) / (2 * T)) ^ 4 := by
  have hOneLeT5 : (1 : ℝ) ≤ T := by linarith
  have hTPos4 : (0 : ℝ) < T := by linarith
  have hTPowPos : (0 : ℝ) < T ^ c' := by positivity
  have hA : T ^ (2 * c') ≤ (β * T) ^ (2 * c') :=
    pow_le_pow_left₀ hTPos4.le (by nlinarith) _
  have hLMulPowSqLe : L * (T ^ c' * T ^ c') ≤ 2 * T ^ c' * Ω := by
    calc L * (T ^ c' * T ^ c') = L * T ^ (2 * c') := by rw [two_mul, pow_add]
      _ ≤ L * (β * T) ^ (2 * c') := mul_le_mul_of_nonneg_left hA hL
      _ ≤ Q := h1
      _ ≤ 2 * T ^ c' * Ω := h2
  have hLTPowLeTwoOmega : L * T ^ c' ≤ 2 * Ω := by
    have : T ^ c' * (L * T ^ c') ≤ T ^ c' * (2 * Ω) := by nlinarith
    exact le_of_mul_le_mul_left this hTPowPos
  have hTwoPowLeTPow : (2 : ℝ) ^ 17 ≤ T ^ 24 :=
    le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) hT 24)
  have hDoublePowLeTPow : 2 * (2 * T) ^ 16 ≤ T ^ c' := by
    calc 2 * (2 * T) ^ 16 = 2 ^ 17 * T ^ 16 := by ring
      _ ≤ T ^ 24 * T ^ 16 := by gcongr
      _ = T ^ 40 := by ring
      _ ≤ T ^ c' := pow_le_pow_right₀ hOneLeT5 hc
  rw [div_le_iff₀ hPos22, show ((1 / (2 * T) ^ 3) / (2 * T)) ^ 4 * Ω = Ω / (2 * T) ^ 16 by field_simp,
    le_div_iff₀ (by positivity)]
  nlinarith [mul_le_mul_of_nonneg_left hDoublePowLeTPow hL]

private theorem aux_bound_inequality {T S z β M : ℝ} (hT : 100 ≤ T) (hS : 1 ≤ S) (hz : 0 ≤ z) (hzLeS : z ≤ S)
    (hSPowLeT5 : S ^ 4 ≤ T) (hβ : 0 < β) (hSizeNonneg3 : 0 ≤ M) (hM : M ≤ S * T) :
    2 * √T * M * (M * (2 * z * β * (2 * (2 * (1 / (2 * T) ^ 3) / (2 * T))))) ≤ M * β / (2 * S ^ 2) := by
  have hTPos4 : (0 : ℝ) < T := by linarith
  have hsq : √T ≤ T := by
    rw [Real.sqrt_le_left hTPos4.le]; nlinarith
  have hSqrtTNonneg : 0 ≤ √T := Real.sqrt_nonneg T
  have hSqrtProductLeTFourth : √T * M * z * (2 * S ^ 2) ≤ T ^ 4 := by
    calc √T * M * z * (2 * S ^ 2) ≤ T * (S * T) * S * (2 * S ^ 2) := by gcongr
      _ = 2 * S ^ 4 * T ^ 2 := by ring
      _ ≤ 2 * T * T ^ 2 := by gcongr
      _ ≤ T ^ 4 := by nlinarith [pow_pos hTPos4 2, pow_pos hTPos4 3]
  have hL : 2 * √T * M * (M * (2 * z * β * (2 * (2 * (1 / (2 * T) ^ 3) / (2 * T))))) =
      M * β * (√T * M * z / T ^ 4) := by
    field_simp
  have h1 : √T * M * z / T ^ 4 ≤ 1 / (2 * S ^ 2) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  rw [hL]
  calc M * β * (√T * M * z / T ^ 4) ≤ M * β * (1 / (2 * S ^ 2)) :=
        mul_le_mul_of_nonneg_left h1 (by positivity)
    _ = M * β / (2 * S ^ 2) := by ring

theorem exists_lifted_pairing_lower_bound (hH : BandApproximantExists) : ∃ c : ℕ, ∀ c' : ℕ, c ≤ c' → ∀ (w : Setup2), AdaptedPathDistanceIdentity w.A →
    ∀ (sc : InfiniteDepthScaling) (g : ExtendedGridPoint) (S z : ℝ), TowerSandwichBounds c' sc g S z →
    ∀ (σ : Type) [Fintype σ] [DecidableEq σ] (N : ℕ) (a : σ → ℕ → ℝ → ℝ≥0) (q Ω : σ → ℕ)
      [∀ α, NeZero (q α)], Frame c' sc g S z N a q Ω →
    ∀ (J : ∀ α, w.VanishingWeights sc (q α) (a α)) (ch : Finset σ) (q' degreeVec : σ → ℕ) [∀ α, NeZero (q' α)]
      [∀ α, NeZero (degreeVec α)] (m : ℕ) (Q : Fin m → Nat.Primes) (A : Fin m → Finset σ), Function.Injective Q →
      (∀ j, sc.T / 4 ≤ (Q j : ℝ) ∧ (Q j : ℝ) ≤ sc.T) → (∀ j, A j ⊆ ch) → (∀ α ∈ ch, degreeVec α = primeProductOf Q A α) →
      (∀ α ∈ ch, (degreeVec α : ℝ) * q' α * (g.β * sc.T) ^ (2 * c') ≤ q α) →
    ∀ (X₁ : ∀ k : σ × Fin N, SampleDomain → ZMod (q k.1)) (E : ∀ k : σ × Fin N, SampleDomain → ZMod (degreeVec k.1))
      (X' : ∀ k : σ × Fin N, SampleDomain → ZMod (q' k.1)), Uniform2 (fun ω k => (X₁ k ω, E k ω, X' k ω)) →
    ∀ j, w.localPairing2 (Q j) (w.stackedOutput N J (liftedInputs ch X₁ E X'))
        (w.residueQuotientPartitionSum N (heightScale5 sc g) Ω (Q j) (A j) (liftedInputs ch X₁ E X')) ≤
      w.localPairing2 (Q j) (w.stackedOutput N J (liftedInputs ch X₁ E X')) (w.liftedPartitionSum (heightScale5 sc g) Ω (Q j) (A j) X₁ E) +
        ((Fintype.card σ * N : ℕ) : ℝ) * g.β / (2 * S ^ 2) := by
  refine ⟨40, fun c' hc' w _ sc g S z hM σ _ _ N a q Ω _ hF J ch q' degreeVec _ _ m Q A _ hACondition hASubset hAEstimate hq'
    X₁ E X' hU j => ?_⟩
  have : NeZero ((Q j : ℕ)) := ⟨(Q j).2.ne_zero⟩
  set X := liftedInputs ch X₁ E X' with hLiftEq
  set W := w.A.toEquivariantModel with hW
  set t := heightScale5 sc g with ht
  set s := Finset.univ.filter fun k : σ × Fin N => k.1 ∈ A j with hs
  set doubleT : ℝ := 2 * sc.T with hDenomEq3
  set e0 : ℝ := 1 / doubleT ^ 3 with he0
  set τ₀ : ℝ := (e0 / doubleT) ^ 4 with hSmallTermBound
  have hXNondegenerate : Uniform2 (fun ω k => X k ω) := nondegenerate_liftedInputs ch X₁ E X' hU
  have hXOneNondeg : ∀ k, Uniform2 (X₁ k) := fun k => nondegenerate_component3 (nondeg_of_pair_nondeg hU) k
  have hT : 100 ≤ sc.T := sc.hundred_le_T
  have hOneLeT5 : (1 : ℝ) ≤ sc.T := by linarith
  have hc1 : 1 ≤ c' := by omega
  have hTPowLeBeta : sc.T ^ c' ≤ g.β := hM.width_params_exist.2.2.2.1
  have hOneLeBeta : 1 ≤ g.β := le_trans (one_le_pow₀ hOneLeT5) hTPowLeBeta
  have hS1 : 1 ≤ S := by linarith [hM.logBound2, hM.valLeOne]
  have hST : S ≤ sc.T := le_trans (le_self_pow₀ hS1 (by omega)) hM.hSPowLeT3
  have hSPowLeT5 : S ^ 4 ≤ sc.T := le_trans (pow_le_pow_right₀ hS1 (by omega)) hM.hSPowLeT3
  have hAbsPos2 : ∀ α, 0 < Ω α := by
    intro α
    rcases Nat.eq_zero_or_pos (Ω α) with h | h
    · have := hF.omegaDvdQ α
      rw [h, zero_dvd_iff] at this
      exact absurd this (NeZero.ne (q α))
    · exact h
  have hτ : ∀ α ∈ ch, (degreeVec α * q' α : ℝ) / Ω α ≤ τ₀ := by
    intro α hα
    exact carry_ratio_small (Q := (q α : ℝ)) hc' hT hOneLeBeta (by exact_mod_cast hAbsPos2 α) (by positivity) (hq' α hα)
      (hF.hQBound32 α)
  have hTauZeroLeHalf : τ₀ ≤ 1 / 2 := by
    have hu0 : 0 ≤ e0 / doubleT := by positivity
    have hu : e0 / doubleT ≤ 1 / 2 := by
      rw [he0, hDenomEq3, div_div, div_le_div_iff₀ (by positivity) (by norm_num)]
      nlinarith [pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1) (show (1:ℝ) ≤ 2 * sc.T by linarith) 3]
    calc τ₀ = (e0 / doubleT) ^ 4 := rfl
      _ ≤ e0 / doubleT := pow_le_of_le_one hu0 (by linarith) (by norm_num)
      _ ≤ 1 / 2 := hu
  have hLogQMulQLe : ∀ α, Real.log (((Q j : ℕ) : ℝ) * q α) ≤ doubleT := by
    intro α
    have hP0 : (0 : ℝ) < ((Q j : ℕ) : ℝ) := by exact_mod_cast (Q j).2.pos
    have hQNonneg2 : (0 : ℝ) < (q α : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne (q α))
    rw [Real.log_mul hP0.ne' hQNonneg2.ne']
    have h1 : Real.log ((Q j : ℕ) : ℝ) ≤ sc.T :=
      (Real.log_le_log hP0 (hACondition j).2).trans ((Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith))
    have h2 : Real.log (q α) ≤ sc.T := (hF.qCondition α).trans (hM.valLeOne.trans hST)
    rw [hDenomEq3]; linarith
  have hk : ∀ k ∈ s, dist (partitionValue W fun ω => (((X k ω).val : ZMod (Q j : ℕ)), (X k ω).val / Ω k.1))
      (partitionValue W fun ω => ((((X₁ k ω).val + (E k ω).val : ℕ) : ZMod (Q j : ℕ)), (X₁ k ω).val / Ω k.1)) ≤
      2 * entropyScale τ₀ doubleT := by
    intro k hk
    have hKMemA : k.1 ∈ A j := (Finset.mem_filter.1 hk).2
    have hkMemChoice : k.1 ∈ ch := hASubset j hKMemA
    have hdvd : (Q j : ℕ) ∣ degreeVec k.1 := by
      rw [hAEstimate _ hkMemChoice, primeProductOf]
      exact Finset.dvd_prod_of_mem _ (Finset.mem_filter.2 ⟨Finset.mem_univ _, hKMemA⟩)
    refine partition_dist_le_of_rare_mismatch (V := fun ω => ((((X k ω).val : ZMod (Q j : ℕ)), X k ω),
      ((((X₁ k ω).val + (E k ω).val : ℕ) : ZMod (Q j : ℕ)), X₁ k ω))) W ?_ ?_ hTauZeroLeHalf (hLogQMulQLe k.1)
    · exact loc_comp (loc_pair2 hXNondegenerate.1 hU.1) (fun p => ((((p.1 k).val : ZMod (Q j : ℕ)), p.1 k),
        ((((p.2 k).1.val + (p.2 k).2.1.val : ℕ) : ZMod (Q j : ℕ)), (p.2 k).1)))
    · refine le_trans (prob_mono8 (B := fun ω => X₁ k ω ∈
        (Finset.univ.filter fun x : ZMod (q k.1) => Ω k.1 ≤ x.val % Ω k.1 + degreeVec k.1 * q' k.1)) fun ω hOmegaMem => ?_) ?_
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        by_contra hNotLe4
        apply hOmegaMem
        have := reduce_quotient_of_no_carry (X₁ k ω) (E k ω) (X' k ω) hdvd (hF.omegaDvdQ k.1) hNotLe4
        simp only [X, liftedInputs, hkMemChoice, ↓reduceIte]
        exact this
      · refine (AuxiliaryTheory.GrowthScaleModels.UniformCoordinates.prob_mem_le_card_ratio (hXOneNondeg k) _).trans ?_
        refine (carry_proportion_le (hF.omegaDvdQ k.1) (hAbsPos2 k.1)).trans ?_
        have := hτ k.1 hkMemChoice
        push_cast at this ⊢
        exact this
  have hPairLoc : ∀ k, Loc (fun ω => (((X k ω).val : ZMod (Q j : ℕ)), (X k ω).val / Ω k.1)) := fun k =>
    loc_comp hXNondegenerate.1 (fun v => (((v k).val : ZMod (Q j : ℕ)), (v k).val / Ω k.1))
  have hPerturbedLoc : ∀ k, Loc (fun ω => ((((X₁ k ω).val + (E k ω).val : ℕ) : ZMod (Q j : ℕ)), (X₁ k ω).val / Ω k.1)) :=
    fun k => loc_comp hU.1 (fun v => ((((v k).1.val + (v k).2.1.val : ℕ) : ZMod (Q j : ℕ)), (v k).1.val / Ω k.1))
  have hx0 : (w.residueQuotientPartitionSum N t Ω (Q j) (A j) X).mean2 = 0 :=
    w.firstMoment_finsetBoxSum s (fun _ => t.toNNReal) _ (fun k _ => firstMoment_partitionElement W (hPairLoc k))
  have hFirstMomentZero : (w.liftedPartitionSum t Ω (Q j) (A j) X₁ E).mean2 = 0 :=
    w.firstMoment_finsetBoxSum s (fun _ => t.toNNReal) _ (fun k _ => firstMoment_partitionElement W (hPerturbedLoc k))
  have hy0 : (w.stackedOutput N J X).mean2 = 0 := by
    have : w.stackedOutput N J X = w.weightedVanishingSum (fun k : σ × Fin N => J k.1) (fun _ => 1) X := by
      simp only [Setup2.stackedOutput, Setup2.weightedVanishingSum, Setup2.combinedApproximant, one_smul]
    rw [this]
    exact w.weightedVanishingSum_moment_zero _ _ hXNondegenerate
  have hSizeLeSqrtTCard : norm2 (w.stackedOutput N J X) ≤ 2 * √sc.T * (Fintype.card (σ × Fin N) : ℝ) :=
    combinedApproximant_norm_le w sc (fun k : σ × Fin N => J k.1) X hXNondegenerate
  have hErrorNonneg : 0 ≤ entropyScale τ₀ doubleT := Real.sqrt_nonneg _
  have hdist : dist (w.residueQuotientPartitionSum N t Ω (Q j) (A j) X) (w.liftedPartitionSum t Ω (Q j) (A j) X₁ E) ≤
      (Fintype.card (σ × Fin N) : ℝ) * ((t.toNNReal : ℝ) * (2 * entropyScale τ₀ doubleT)) := by
    unfold Setup2.residueQuotientPartitionSum Setup2.liftedPartitionSum
    refine (dist_finset_box_sum_le_sum_dist _ _ _).trans ((Finset.sum_le_sum (g := fun _ => (t.toNNReal : ℝ) * (2 * entropyScale τ₀ doubleT)) fun k hKMem => ?_).trans ?_)
    · exact (MetricCone.dist_smul_smul _ _ _).le.trans (mul_le_mul_of_nonneg_left (hk k hKMem) (by positivity))
    · rw [Finset.sum_const, nsmul_eq_mul]
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      exact_mod_cast Finset.card_le_univ _
  have hErrorLe : entropyScale τ₀ doubleT ≤ 2 * e0 / doubleT :=
    errorBound_le_two_e_div_T (by rw [hDenomEq3]; linarith) (by positivity)
      (by rw [he0]; exact one_div_le_one_div_of_le (by positivity) (le_self_pow₀ (by rw [hDenomEq3]; linarith) (by norm_num))) (by positivity) le_rfl
  have hl := abs_pairing_image_sub_le (w.A.pl (Q j)) hy0 hy0 hx0 hFirstMomentZero
  rw [dist_self, zero_mul, add_zero] at hl
  have hlt := (abs_le.1 hl).2
  have hTNonneg : 0 ≤ t := by rw [ht, heightScale5]; have := g.betaPos; positivity
  have hToNNRealLeTwoZBeta : (t.toNNReal : ℝ) ≤ 2 * z * g.β := by
    rw [Real.coe_toNNReal _ hTNonneg, ht, heightScale5]
    have hn : (sc.n : ℝ) ≤ z := hM.scaled_linear_term_le_fourth_pow
    have := g.betaPos
    calc (sc.n : ℝ) * g.β * Real.exp (g.K * g.η) ≤ z * g.β * 2 :=
          mul_le_mul (mul_le_mul_of_nonneg_right hn this.le) hM.scaled_bound_le (Real.exp_pos _).le
            (mul_nonneg (by linarith [hM.logBound2]) this.le)
      _ = 2 * z * g.β := by ring
  have hSizeNonneg3 : (Fintype.card (σ × Fin N) : ℝ) = ((Fintype.card σ * N : ℕ) : ℝ) := by
    simp [Fintype.card_prod, Fintype.card_fin]
  have hCardMulNLeST : ((Fintype.card σ * N : ℕ) : ℝ) ≤ S * sc.T := by
    push_cast
    have hN : (N : ℝ) ≤ sc.T := hF.hNLeTwoTheta.trans (by
      calc sc.T ^ (1 / 10 : ℝ) ≤ sc.T ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hOneLeT5 (by norm_num)
        _ = sc.T := Real.rpow_one _)
    exact mul_le_mul hF.card_le hN (by positivity) (by linarith)
  have hSizeMulDistLe : norm2 (w.stackedOutput N J X) * dist (w.residueQuotientPartitionSum N t Ω (Q j) (A j) X) (w.liftedPartitionSum t Ω (Q j) (A j) X₁ E) ≤
      ((Fintype.card σ * N : ℕ) : ℝ) * g.β / (2 * S ^ 2) := by
    rw [hSizeNonneg3] at hSizeLeSqrtTCard hdist
    refine (mul_le_mul hSizeLeSqrtTCard hdist dist_nonneg (by positivity)).trans ?_
    refine le_trans ?_ (aux_bound_inequality hT hS1 (by linarith [hM.logBound2]) hM.valLeOne hSPowLeT5 g.betaPos (by positivity) hCardMulNLeST)
    have hf2 : 2 * entropyScale τ₀ doubleT ≤ 2 * (2 * (1 / (2 * sc.T) ^ 3) / (2 * sc.T)) := by
      have : 2 * e0 / doubleT = 2 * (1 / (2 * sc.T) ^ 3) / (2 * sc.T) := by rw [he0, hDenomEq3]
      linarith
    gcongr
    exact mul_nonneg (mul_nonneg (by norm_num) (by linarith [hM.logBound2])) g.betaPos.le
  unfold Setup2.localPairing2 at hlt ⊢
  linarith

end ZetaTheory
